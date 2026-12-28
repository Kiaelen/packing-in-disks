"""Build and replay the three-inner (2,2,4) exclusion in a fresh directory."""
import argparse
from contextlib import nullcontext
from hashlib import sha256
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from coverage224 import COVERS, STAGES, check, digest
from audit224_angles import verify_angles

TESTS=('audit224_fast','testcuts','testslope','teststrong')
SOLVERS=('z214','target224','strong224')
SOURCES=(
    '../reduct.py','../outer_gap.cpp','../arc224.cpp','../chain.hpp',
    '../four.cpp','../sparse.cpp',
    '../angles.hpp','../brgeo.hpp','driver.hpp','stress.hpp','pressure.hpp',
    'flat224.hpp','tie224.hpp','deep224.hpp','slope224.hpp','skew224.hpp',
    'audit224_angles.py','coverage224.py','replay.py'
)+tuple(name+'.cpp' for name in TESTS+SOLVERS)


def fingerprints():
    return {name:sha256((HERE/name).read_bytes()).hexdigest() for name in SOURCES}


def execute(args,work,log):
    def emit(line):
        print(line,flush=True)
        if log is not None:
            print(line,file=log,flush=True)

    start=monotonic()
    compiler=shutil.which(args.cxx)
    check(compiler is not None,'C++ compiler not found')
    compiler=str(Path(compiler).absolute())
    info=subprocess.check_output([compiler,'--version'],cwd=work,text=True,errors='replace')
    emit('224 independent replay, target radius 221386685/100000000')
    emit('Compiler '+info.splitlines()[0])
    emit('Python '+platform.python_version()+' on '+platform.system()+' '+platform.machine())
    emit('Worker limit '+str(args.threads))
    before=fingerprints()
    for name,h in before.items():
        emit('source '+h+'  '+name)
    if args.keep:
        print('Private work directory:',work,flush=True)

    def command(cmd,expected=0,raw=None):
        subenv=dict(os.environ,TMP=str(work),TEMP=str(work),TMPDIR=str(work))
        with subprocess.Popen(cmd,cwd=work,env=subenv,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,text=True,encoding='utf8') as proc:
            for line in proc.stdout:
                line=line.rstrip('\r\n')
                emit(line)
                if raw is not None:
                    print(line,file=raw,flush=True)
            code=proc.wait()
        emit(f'exit {code}, expected {expected}')
        check(code==expected,'command failed or unexpected stage exit')

    def build(name,test):
        target=work/(name+('.exe' if os.name=='nt' else ''))
        check(not target.exists(),'preexisting executable')
        flags=['-std=c++17','-pthread']
        if test:
            flags+=['-O2','-ftrapv','-D_GLIBCXX_ASSERTIONS']
        else:
            flags+=['-O3',f'-DCERT224_THREADS={args.threads}']
            if args.native:
                flags.append('-march=native')
        emit('compile '+' '.join(flags+[name+'.cpp']))
        command([compiler]+flags+[str(HERE/(name+'.cpp')),'-o',str(target)])
        check(target.is_file() and not target.is_symlink(),'compiler produced no executable')
        return target

    emit('Beginning independent short checks')
    for name in TESTS:
        exe=build(name,True)
        command([str(exe)])
        if name=='audit224_fast':
            emit(verify_angles(exe))
            emit('exit 0, independent angle verification')
    check(fingerprints()==before,'source changed during the short checks')
    if args.quick:
        emit('SHORT CHECKS ONLY. No full 224 replay requested.')
        return

    built={}
    for stage,(name,extra) in enumerate((('z214',()),('target224',()),
                                         ('strong224',('same',)),('strong224',('split',))),1):
        indices=STAGES[stage-1]
        if name not in built:
            built[name]=build(name,False)
            probe=subprocess.run([str(built[name]),'--invalid'],cwd=work,stdin=subprocess.DEVNULL,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            check(probe.returncode==2 and b'PASS' not in probe.stdout,
                  'solver accepted an unrecognized argument')
            emit(f'Checked argument rejection in {name}')
        for idx in range(indices[0]):
            digest(work,idx)
        for idx in range(indices[0],len(COVERS)):
            p=work/COVERS[idx][0]
            check(not p.exists() and not p.is_symlink(),'preexisting or premature output')
        emit(f'Beginning stage {stage}: '+name+' '.join(('' ,)+extra))
        with (work/f'stage{stage}.log').open('x',encoding='utf8',newline='\n') as raw:
            command([str(built[name]),*extra],0 if stage==4 else 1,raw)
        command([sys.executable,'-I','-B',str(HERE/'coverage224.py'),str(stage)])
        for idx in indices:
            digest(work,idx)
        check(fingerprints()==before,'source changed during the replay')
        emit(f'Verified stage {stage}, elapsed {monotonic()-start:.1f} seconds')
    for idx in range(len(COVERS)):
        digest(work,idx)
    check((work/COVERS[-1][0]).read_bytes()==bytes(8),'terminal cover is not empty')
    emit('PASS 224 at R <= 221386685/100000000. All four stages checked, final cover empty.')


def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--work-dir',type=Path,help='parent for a fresh temporary directory')
    parser.add_argument('--threads',type=int,choices=(1,2,3),default=3,help='production worker count')
    parser.add_argument('--cxx',default='g++',help='C++ compiler executable')
    parser.add_argument('--native',action='store_true',help='also compile production stages with -march=native')
    parser.add_argument('--quick',action='store_true',help='run short checks only, with no exclusion claim')
    parser.add_argument('--keep',action='store_true',help='retain the new work directory after the run')
    parser.add_argument('--log',type=Path,help='new UTF-8 log file, created exclusively')
    args=parser.parse_args()
    if args.work_dir is not None:
        args.work_dir.mkdir(parents=True,exist_ok=True)
        args.work_dir=args.work_dir.resolve()
    if args.log:
        args.log.parent.mkdir(parents=True,exist_ok=True)
    with (args.log.open('x',encoding='utf8',newline='\n') if args.log else nullcontext()) as log:
        try:
            kwargs=dict(prefix='disk224-',dir=str(args.work_dir) if args.work_dir else None)
            ctx=nullcontext(tempfile.mkdtemp(**kwargs)) if args.keep else tempfile.TemporaryDirectory(**kwargs)
            with ctx as path:
                work=Path(path).resolve()
                check(not any(work.iterdir()),'temporary directory was not empty')
                execute(args,work,log)
        except Exception as e:
            if log is not None:
                print('FAILED:',e,file=log)
            raise


if __name__=='__main__':
    main()
