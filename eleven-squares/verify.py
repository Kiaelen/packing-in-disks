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
    parser.add_argument("suite", choices=["audits", "terminal", "angles", "windows"])
    parser.add_argument("--cxx", default="g++")
    args = parser.parse_args()
    print("Python", platform.python_version(), flush=True)
    print(subprocess.check_output([args.cxx, "--version"], text=True).splitlines()[0], flush=True)
    print("Suite", args.suite, flush=True)
    with tempfile.TemporaryDirectory(prefix="eleven-") as temp:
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

        for name in ("reduct.py","outer_gap.cpp","arc224.cpp","angles.hpp","brgeo.hpp",
                     "chain.hpp","sparse.cpp","four.cpp","cert233.cpp","audit_terminal.py",
                     "audit_terminal.cpp","verify_all.py","expanded.py","224/replay.py"):
            print("source", sha256((CODE / name).read_bytes()).hexdigest(), name, flush=True)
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
        else:
            python("verify_all", "--cxx", args.cxx)
            python("expanded", "--cxx", args.cxx)
            for name in ("tilt_a", "side", "fringe", "side_extended", "fringe_ring"):
                python(name, "--header")
            for name in ("side_extended_audit", "fringe_ring_audit", "fringe_obstruction"):
                python(name)
        print("PASS", args.suite, flush=True)


if __name__ == "__main__":
    main()
