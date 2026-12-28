"""Small checks for the eleven-square research snapshot. No production search."""
from pathlib import Path
from hashlib import sha256
import argparse
import sys
import tempfile
import os
import platform
import subprocess

ROOT = Path(__file__).resolve().parent
CODE = ROOT / "checks" / "eleven"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["audits", "terminal", "angles", "windows", "supplement"])
    parser.add_argument("--work-dir", type=Path, help="parent for temporary build directory")
    parser.add_argument("--cxx", default="g++")
    args = parser.parse_args()
    print("Python", platform.python_version(), flush=True)
    print(subprocess.check_output([args.cxx, "--version"], text=True).splitlines()[0], flush=True)
    print("Suite", args.suite, flush=True)
    parent = args.work_dir.resolve() if args.work_dir else None
    with tempfile.TemporaryDirectory(prefix="eleven-", dir=parent) as temp:
        env = dict(os.environ, TMP=temp, TMPDIR=temp, TEMP=temp)
        def run(cmd):
            label = " ".join(map(str, cmd)).replace(sys.executable, "python")
            print("==", label.replace(temp, "<temp>"), flush=True)
            status = subprocess.run(cmd, env=env, cwd=ROOT, stdin=subprocess.DEVNULL)
            print("exit", status.returncode, flush=True)
            status.check_returncode()

        def python(name, *extra):
            run([sys.executable, "-I", "-B", "checks/eleven/" + name + ".py", *extra])

        def cpp(name):
            out = Path(temp) / (name + (".exe" if os.name == "nt" else ""))
            flags = ["-O2", "-std=c++17", "-Wall", "-Wextra", "-D_GLIBCXX_ASSERTIONS"]
            if name == "audit_terminal":
                flags += ["-msse4.1", "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error"]
            else:
                flags += ["-ftrapv"]
            run([args.cxx, *flags, "checks/eleven/" + name + ".cpp", "-o", str(out)])
            run([str(out)])

        def snapshot():
            exts = {".py", ".cpp", ".hpp", ".cert", ".json", ".txt"}
            items = {"verify.py": sha256((ROOT / "verify.py").read_bytes()).hexdigest()}
            for base in (CODE, ROOT / "233-supplement"):
                if not base.exists():
                    continue
                for p in sorted(base.rglob("*")):
                    if p.is_file() and p.suffix in exts and "root-run" not in p.parts and "__pycache__" not in p.parts:
                        rel = str(p.relative_to(ROOT)).replace("\\", "/")
                        items[rel] = sha256(p.read_bytes()).hexdigest()
            return items
        before = snapshot()
        for rel, h in before.items():
            print("source", h, rel, flush=True)
        if args.suite == "audits":
            python("stability")
            python("audit_windows")
            cpp("audit_adapters")
        elif args.suite == "terminal":
            python("audit_terminal")
            cpp("audit_terminal")
        elif args.suite == "angles":
            python("reduct")
            for f in ("outer_gap", "arc224", "sparse", "four"):
                cpp(f)
        elif args.suite == "supplement":
            run([sys.executable, "-I", "-B", "233-supplement/check_archive.py"])
            run([sys.executable, "-I", "-B", "233-supplement/candidate/side_extended.py", "--header"])
        else:
            python("verify_all", "--cxx", args.cxx)
            python("expanded", "--cxx", args.cxx)
            for name in ("tilt_a", "side", "fringe", "side_extended", "fringe_ring"):
                python(name, "--header")
            for name in ("side_extended_audit", "fringe_ring_audit", "fringe_obstruction"):
                python(name)
        if snapshot() != before:
            raise RuntimeError("source or data file changed during verification")
        print("PASS", args.suite, flush=True)


if __name__ == "__main__":
    main()
