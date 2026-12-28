"""Recompute the finite checks for Ten unit squares in a disk. Python 3.10+."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
SRC=ROOT/"checks"

def execute(command, marker):
    p=subprocess.run(command,cwd=SRC,capture_output=True,encoding="utf8",errors="replace")
    if p.stdout: print(p.stdout,end="",flush=True)
    if p.stderr: print(p.stderr,end="",file=sys.stderr,flush=True)
    if p.returncode or marker not in p.stdout:
        raise RuntimeError("Verification failed at "+marker)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--all",action="store_true",help="also run the alternate implementation and regression tests")
    ap.add_argument("--checked",action="store_true",help="enable undefined-behavior traps and C++ assertions")
    ap.add_argument("--cxx",default=os.environ.get("CXX") or "g++",help="C++ compiler executable")
    opts=ap.parse_args()
    cxx=shutil.which(opts.cxx)
    if not cxx: raise RuntimeError("A C++17 compiler with signed 128-bit integer support is required")
    for fn in ("measure.py","five.py","angles.hpp","geometry.hpp","three.cpp","alternative.cpp","regression.cpp"):
        if not (SRC/fn).is_file(): raise RuntimeError("missing certificate source: "+fn)
    print("Python",sys.version.split()[0],flush=True)
    ver=subprocess.check_output([cxx,"--version"],encoding="utf8",errors="replace").splitlines()
    print(ver[0] if ver else cxx,flush=True)
    flags=["-std=c++17","-Wall","-Wextra","-O2" if opts.checked else "-O3"]
    if opts.checked:
        flags+=["-D_GLIBCXX_ASSERTIONS","-fsanitize=undefined","-fsanitize-undefined-trap-on-error","-fno-sanitize-recover=all"]
    execute([sys.executable,"-I","-B","measure.py"],"PASS: normalized numerators 1000900 > 999999")
    tasks=[("three","PASS 3+7: every pattern excluded")]
    if opts.all:
        execute([sys.executable,"-I","-B","five.py"],"PASS 635000 > 628400")
        tasks.extend([("alternative","PASS all ordered patterns and both radial checks"),
                      ("regression","PASS 192 dyadic contact boxes")])
    with TemporaryDirectory(prefix="ten-squares-check-") as folder:
        for name,marker in tasks:
            exe=Path(folder)/(name+(".exe" if os.name=="nt" else ""))
            print("Checking",name+".cpp",flush=True)
            subprocess.run([cxx,*flags,name+".cpp","-o",str(exe)],cwd=SRC,check=True)
            execute([str(exe)],marker)
    print("PASS requested finite checks")

if __name__=="__main__":
    main()
