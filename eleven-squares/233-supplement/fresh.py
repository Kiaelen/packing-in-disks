"""Build a separate complete checker and start at level four without checkpoint inputs."""
from pathlib import Path
import argparse,os,sys,subprocess,json,re,platform
from datetime import datetime,timezone
from hashlib import sha256
HERE=Path(__file__).resolve().parent
BASE=HERE/'candidate'
def digest(p):return sha256(p.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat()
def manifest():
    return {str(p.relative_to(BASE)).replace("\\","/"):digest(p)
            for p in sorted(BASE.rglob("*")) if p.is_file() and "__pycache__" not in p.parts}
def need(ok):
    if not ok:raise RuntimeError("replay check failed")
def validate_log(lines):
    # This checker is tied to the exact inputs of the archived run. Compare
    # every counter (including individual cuts and batches), ignoring clocks.
    if len(lines)!=2490:
        return False,[]
    body="\n".join(re.sub(r"^\d+\.\d+s ", "", x) for x in lines[:-1])
    if sha256(body.encode("utf8")).hexdigest()!="12366d9e6017ce1f4950a1e4a2224f7fc409b216eed361f1d27079a0e4c7ca30":
        return False,[]
    levels=[x for x in lines if x.startswith("LEVEL ")]
    if len(levels)!=10:
        return False,levels
    prev=0
    for i,s in enumerate(levels,4):
        m=re.fullmatch(rf"LEVEL {i} TESTED ([0-9]+) RETAINED ([0-9]+)",s)
        if not m:
            return False,levels
        tested,retained=map(int,m.groups())
        if (i==4 and tested!=5324000) or (i>=11 and tested!=64*prev):
            return False,levels
        if i<3+len(levels) and retained<=0:
            return False,levels
        if i==3+len(levels) and retained!=0:
            return False,levels
        parent_lines=[x for x in lines if x.startswith(f"level {i} parents ")]
        if not parent_lines or not re.fullmatch(rf"level {i} parents {prev}/{prev} cumulative {retained}",parent_lines[-1]):
            return False,levels
        prev=retained
    pat=r"PASS 233 at R <= 221386685/100000000, level "+str(3+len(levels))+r", [0-9]+\.[0-9]+s"
    return bool(re.fullmatch(pat,lines[-1])),levels
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--status",action="store_true")
    ap.add_argument("--precheck-only",action="store_true",help="compile and check inputs without searching")
    ap.add_argument("--cxx",default=os.environ.get("CXX") or "g++")
    ap.add_argument("--threads",type=int,default=10)
    ap.add_argument("--out-dir",type=Path,default=HERE/'root-run')
    ap.add_argument("--native",action="store_true",help="use -march=native instead of -msse4.1")
    args=ap.parse_args()
    out=args.out_dir.resolve()
    if args.status:
        for name in ("start.json","receipt.json"):
            if (out/name).exists():print((out/name).read_text(encoding="utf8")[:360])
        if (out/"233.txt").exists():print((out/"233.txt").read_text(encoding="utf8").splitlines()[-4:])
        return
    need(1<=args.threads<=64)
    need(not out.is_relative_to(BASE) and not out.is_relative_to(HERE/'archive'))
    archived=HERE/"archive"/"receipt.json"
    need(digest(archived)=="515c1f600e367944535d2c3b29075f35dc3a97b6861b0715e5dc8c916cb032c3")
    need(manifest()==json.loads(archived.read_bytes())["sourceSHA256"])
    out.mkdir(exist_ok=False)
    env=dict(os.environ,TMP=str(out),TEMP=str(out),TMPDIR=str(out))
    files=manifest()
    short_hash=digest(HERE/"short.py")
    exe=out/("verify-cycle.exe" if os.name=="nt" else "verify-cycle")
    flags=["-std=c++17","-pthread","-O3","-march=native" if args.native else "-msse4.1",
           "-fwrapv","-fno-strict-aliasing","-Wall","-Wextra","-Werror"]
    banner=subprocess.check_output([args.cxx,"--version"],stdin=subprocess.DEVNULL,env=env,
                                   encoding="utf8",errors="replace").splitlines()
    record=dict(start=now(),pid=os.getpid(),
                compiler=subprocess.check_output([args.cxx,"-dumpfullversion"],stdin=subprocess.DEVNULL,
                                                 env=env,encoding="utf8").strip(),
                compilerBanner=banner[0] if banner else args.cxx,
                python=platform.python_version(),system=platform.system(),machine=platform.machine(),
                threads=args.threads,compileFlags=flags,sourceSHA256=files,
                shortPySHA256=short_hash,runnerSHA256=digest(Path(__file__)))
    (out/"start.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    with (out/"precheck.txt").open("xb") as fp:
        for cmd,cwd in (
            ([sys.executable,"-I","-B","check_archive.py"],HERE),
            ([sys.executable,"-I","-B","side_extended.py","--header"],BASE),
            ([args.cxx,*flags,"cert233.cpp","-o",str(exe)],BASE),
        ):
            fp.write(("== "+" ".join(cmd)+"\n").encode("utf8"))
            fp.flush()
            subprocess.run(cmd,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=fp,stderr=subprocess.STDOUT,check=True)
    need(manifest()==files and digest(HERE/"short.py")==short_hash)
    record.update(binarySHA256=digest(exe),startedUTC=now(),precheckSHA256=digest(out/"precheck.txt"))
    if args.precheck_only:
        print("PASS compilation and prechecks only. No search was run.")
        return
    log=out/"233.txt"
    with log.open("xb") as fp:
        with subprocess.Popen([str(exe),str(record["threads"])],cwd=out,env=env,
                              stdin=subprocess.DEVNULL,stdout=fp,stderr=subprocess.STDOUT) as p:
            try:
                (out/"worker.json").write_text(json.dumps(dict(pid=p.pid,started=record["startedUTC"],
                                                               binarySHA256=record["binarySHA256"]))+"\n",encoding="utf8")
                code=p.wait()
            except BaseException:
                p.terminate()
                p.wait()
                raise
    lines=log.read_text(encoding="utf8").splitlines()
    good,levels=validate_log(lines)
    stable=(manifest()==files and digest(HERE/"short.py")==short_hash and
            digest(exe)==record["binarySHA256"] and digest(Path(__file__))==record["runnerSHA256"] and
            digest(out/"precheck.txt")==record["precheckSHA256"])
    record.update(finishedUTC=now(),logSHA256=digest(log),exitCode=code,levels=levels,
                  lastLine=lines[-1] if lines else None,unchanged=stable,passed=bool(stable and code==0 and good))
    tmp=out/"receipt.part"
    tmp.write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    tmp.rename(out/"receipt.json")
    print(record["lastLine"])
    need(record["passed"])
if __name__=="__main__":main()
