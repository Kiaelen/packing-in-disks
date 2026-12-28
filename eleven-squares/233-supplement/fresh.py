"""Build a separate complete checker and start at level four without checkpoint inputs."""
from pathlib import Path
import os,sys,subprocess,json,re,platform
from datetime import datetime,timezone
from hashlib import sha256
HERE=Path(__file__).resolve().parent
BASE=HERE/'candidate'
out=HERE/'root-run'
def digest(p):return sha256(p.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat()
def manifest():
    return {p.name:digest(p) for p in sorted(BASE.iterdir()) if p.suffix in (".py",".cpp",".hpp",".cert")}
def need(ok):
    if not ok:raise RuntimeError("replay check failed")
def main():
    if len(sys.argv)>1 and sys.argv[1]=="--status":
        for name in ("start.json","receipt.json"):
            if (out/name).exists():print((out/name).read_text()[:360])
        if (out/"233.txt").exists():print((out/"233.txt").read_text().splitlines()[-4:])
        return
    out.mkdir(exist_ok=False)
    files=manifest()
    exe=out/("verify-cycle.exe" if os.name=="nt" else "verify-cycle")
    flags=["-std=c++17","-O3","-march=native","-fwrapv","-fno-strict-aliasing","-Wall","-Wextra","-Werror"]
    record=dict(start=now(),pid=os.getpid(),compiler=subprocess.check_output(["g++","-dumpfullversion"],text=True).strip(),
                threads=10,compileFlags=flags,sourceSHA256=files,runnerSHA256=digest(Path(__file__)))
    (out/"start.json").write_text(json.dumps(record,indent=2))
    with (out/"precheck.txt").open("xb") as fp:
        subprocess.run([sys.executable,"-I","-B","side_extended.py","--header"],cwd=BASE,stdout=fp,stderr=subprocess.STDOUT,check=True)
        subprocess.run(["g++",*flags,"cert233.cpp","-o",str(exe)],cwd=BASE,stdout=fp,stderr=subprocess.STDOUT,check=True)
    need(manifest()==files)
    record.update(binarySHA256=digest(exe),startedUTC=now(),precheckSHA256=digest(out/"precheck.txt"))
    log=out/"233.txt"
    with log.open("xb") as fp:
        p=subprocess.Popen([str(exe),str(record["threads"])],cwd=out,stdout=fp,stderr=subprocess.STDOUT)
        (out/"worker.json").write_text(json.dumps(dict(pid=p.pid,started=record["startedUTC"],binarySHA256=record["binarySHA256"])))
        code=p.wait()
    lines=log.read_text(encoding="utf8",errors="replace").splitlines()
    levels=[x for x in lines if x.startswith("LEVEL ")]
    good=bool(levels) and len(levels)<=10 and all(re.fullmatch(f"LEVEL {i} TESTED [0-9]+ RETAINED [0-9]+",s) for i,s in enumerate(levels,4))
    good=good and levels[-1].endswith(" RETAINED 0") and bool(re.fullmatch(r"PASS 233 at R <= 221386685/100000000, level "+str(3+len(levels))+r", [0-9]+\.[0-9]+s",lines[-1]))
    stable=manifest()==files and digest(exe)==record["binarySHA256"] and digest(Path(__file__))==record['runnerSHA256']
    record.update(finishedUTC=now(),logSHA256=digest(log),exitCode=code,levels=levels,lastLine=lines[-1] if lines else None,unchanged=stable,passed=bool(stable and code==0 and good))
    tmp=out/"receipt.part"
    tmp.write_text(json.dumps(record,indent=2)+"\n")
    tmp.rename(out/"receipt.json")
    print(record['lastLine'])
    need(record['passed'])
if __name__=="__main__":main()
