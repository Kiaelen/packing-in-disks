"""Independent arithmetic checks and negative tests for the frozen 233 trace."""
from pathlib import Path
import re, shutil, sys, tempfile
BASE=Path(__file__).resolve().parents[1]/"233-supplement"
sys.path.insert(0,str(BASE))
import check_archive as a
from fresh import validate_log

def need(ok):
    if not ok:
        raise ValueError("trace regression")

def count(lines):
    rows=iter(lines)
    def take(pattern):
        line=next(rows)
        m=re.fullmatch(pattern,re.sub(r"^\d+\.\d+s ","",line))
        if not m:
            raise ValueError(line)
        return tuple(map(int,m.groups()))
    take("fine 16008, coarse 1868")
    take("fine costs")
    take(r"outer graph 1868 bound 42\.1240")
    take("potential")
    parents=parts=chunks=total=0
    for level in range(4,14):
        start=tests=retained=0
        while True:
            parts+=1
            take(r"\d+ centers, 1868 states")
            take("transitions")
            take("edges")
            n,k=take(r"tested (\d+), left (\d+)")
            need(0<=k<=n)
            tests+=n
            keep=0
            for j in (range(0,k,72000) if k>85000 else [0]):
                chunks+=1
                take(r"Cut jobs \d+")
                size,saved=take(r"cuts (\d+) => (\d+), iterations \d+")
                need(size==(min(k-j,72000) if k>85000 else k) and 0<=saved<=size)
                keep+=saved
                take(r"Extra \d+")
                take(r"Closed \d+ direct, \d+ reflected")
                take(r"round limit \d+")
                if k>85000:
                    take(f"batch {j} left {keep}")
            retained+=keep
            end,=take(rf"level {level} parents (\d+)/{parents} cumulative {retained}")
            if level==4:
                need(end==0 and n==5324000)
            else:
                need(start<end<=parents and n<=64*(end-start))
                if level>=9:
                    need(end-start<=60000)
                if level>=11:
                    need(n==64*(end-start))
            start=end
            if start==parents:
                break
        take(f"LEVEL {level} TESTED {tests} RETAINED {retained}")
        total+=tests
        need(retained>0 if level<13 else retained==0)
        parents=retained
    take(r"PASS 233 at R <= 221386685/100000000, level 13, \d+\.\d+s")
    need(next(rows,None) is None)
    print("PASS arithmetic for 10 levels,",parts,"parent groups,",chunks,"cut blocks,",total,"tested triples across levels")

def main():
    archive=BASE/"archive"
    lines=(archive/"233.txt").read_text(encoding="utf8").splitlines()
    count(lines)
    need(validate_log(lines)[0])
    changes=[[],lines[:-1],lines[0:1]+["LEVEL 4 TESTED 0 RETAINED 0",lines[-1]],lines+lines[-1:]]
    for prefix in ("level 9 parents ","LEVEL 8 ","batch 72000 left ","LEVEL 13 ","PASS 233 "):
        i=next(i for i,x in enumerate(lines) if x.startswith(prefix))
        changes.append(lines[:i]+[lines[i]+"1"]+lines[i+1:])
    for bad in changes:
        need(not validate_log(bad)[0])
    need(validate_log(["4.50s fine 16008, coarse 1868"]+lines[1:-1]+[lines[-1].replace("1410.47s","2988.19s")])[0])
    with tempfile.TemporaryDirectory() as temp:
        folder=Path(temp)/"archive"
        shutil.copytree(archive,folder)
        for name in ("precheck.txt","233.txt","fresh.py.txt","receipt.json"):
            p=folder/name
            data=p.read_bytes()
            p.write_bytes(data+b" ")
            try:
                a.audit(folder)
            except ValueError:
                pass
            else:
                raise RuntimeError("accepted modified file "+name)
            p.write_bytes(data)
    print("PASS",len(changes),"malformed traces and 4 modified files rejected, changes of elapsed time accepted")
if __name__=="__main__":
    main()
