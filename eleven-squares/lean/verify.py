"""Rebuild and replay this proof against an existing Lean 4.24.0 mathlib cache.

No dependency resolution or network access. Python 3.10+.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WORK = HERE.parent.parent
MODULES = ('SquareGrid','GridBounds','IntegerGrid','GridCutoff','ElevenData','Eleven')
AXIOMS = {'propext','Classical.choice','Quot.sound'}


def run(args, env):
    proc = subprocess.run(args, cwd=HERE, env=env, capture_output=True, text=True,
                          encoding='utf-8', errors='replace')
    for text in (proc.stdout,proc.stderr):
        if text:
            print(text, end='', flush=True)
    proc.check_returncode()
    return proc.stdout


def main():
    exe = 'lean.exe' if os.name == 'nt' else 'lean'
    cached = WORK / 'elan' / 'toolchains' / 'leanprover--lean4---v4.24.0' / 'bin' / exe
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',type=Path,default=cached if cached.is_file() else shutil.which(exe))
    parser.add_argument('--mathlib',type=Path,default=WORK / 'mathlib')
    parser.add_argument('--out-dir',type=Path,help='separate build directory for read-only checkouts')
    options = parser.parse_args()
    if not options.lean or not options.lean.is_file():
        parser.error('Pass --lean pointing to an installed Lean 4.24.0 executable.')
    compiler = str(options.lean.resolve())
    mathlib = options.mathlib.resolve()
    lib = Path('.lake/build/lib/lean')
    if not (mathlib / lib / 'Mathlib' / 'Data' / 'Real' / 'Sqrt.olean').is_file():
        parser.error('Pass --mathlib pointing to the prebuilt mathlib checkout.')
    if (mathlib / 'lean-toolchain').read_text(encoding='utf-8').strip() != 'leanprover/lean4:v4.24.0':
        parser.error('Expected mathlib built for leanprover/lean4:v4.24.0.')
    out = Path(os.path.abspath(options.out_dir)) if options.out_dir else HERE / 'build'
    out.mkdir(parents=True,exist_ok=True)
    if out.resolve() != out:
        raise RuntimeError('Unexpected build directory link')
    paths = [out, mathlib / lib]
    paths.extend(sorted(p / lib for p in (mathlib / '.lake/packages').iterdir()
                        if (p / lib).is_dir()))
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='2')
    version = run([compiler,'--version'],env)
    if 'version 4.24.0,' not in version:
        raise RuntimeError('Expected Lean 4.24.0')
    args = [compiler, '-j2', '-M1650', '-DwarningAsError=true']
    for mod in MODULES:
        print('Building',mod,flush=True)
        dest = out / (mod+'.olean')
        if dest.is_symlink() or dest.resolve().parent != out:
            raise RuntimeError('Unexpected output path')
        data = run([*args,'-o',str(dest),mod+'.lean'],env)
        for line in data.splitlines():
            if 'depends on axioms:' in line:
                names = set(line.split('depends on axioms:')[1].strip(' []').split(', '))
                if not names <= AXIOMS:
                    raise RuntimeError('Unexpected axiom dependency in '+line)
    result = run([*args,'--run','Replay.lean'],env)
    if 'PASS kernel replay:' not in result or any('PASS '+m+' (' not in result for m in MODULES):
        raise RuntimeError('Missing replay result')
    print('PASS offline rebuild and replay',flush=True)


if __name__ == '__main__':
    if hasattr(sys.stdout,'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    main()

