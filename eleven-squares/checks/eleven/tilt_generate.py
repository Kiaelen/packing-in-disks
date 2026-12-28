"""Optional generator. The verifier tilt_a.py is independent of NumPy/SciPy.

Example: python -I -B tilt_generate.py fresh.cert
To replace a certificate deliberately, choose a different output file first.
"""
from pathlib import Path
import os
import sys
import warnings
from functools import lru_cache
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
import tilt_a as a

BOUNDS = [(-float(t), float(t)) for t in a.LIMIT]+[(None, None)]
OBJ = np.zeros(len(BOUNDS))
OBJ[-1] = -1
warnings.filterwarnings("ignore", category=OptimizeWarning, message="Unrecognized options detected.*")


@lru_cache(maxsize=None)
def float_row(row):
    v = np.zeros(len(BOUNDS)+1)
    for k, t in row.a.items():
        v[k] = -float(t)
    v[-2] = 1.
    v[-1] = float(row.c)
    return v


def solve(alt, box):
    A = np.stack([float_row(row) for row in a.rows(alt, box)])
    r = linprog(OBJ, A_ub=A[:, :-1], b_ub=A[:, -1], bounds=BOUNDS,
                method="highs", options={"threads": 1})
    if not r.success:
        raise ArithmeticError(r.message)
    if r.fun > 1.e-7:
        pairs = [(i, round(-float(t)*10**10)) for i, t in enumerate(r.ineqlin.marginals) if t < -5.e-11]
        pairs = [(i, w) for i, w in pairs if w > 0]
        a.verify_leaf(alt, box, pairs)
        return "F "+" ".join(f"{i} {w}" for i, w in pairs), None
    # A heuristic priority based on observed relative angles, transverse
    # uncertainty and contact weights. No split choice is trusted by replay.
    scores = []
    for k, (lo, hi), w in zip(a.BRANCHES, box, (.07, .085, .094, .147, .094, .036)):
        if k == 6 and lo*hi >= 0:
            continue
        i, j, q = (a.FLATS[k] if k == 6 else a.TILTS[k-9])[:3]
        d = r.x[a.coord(j, 2)]-r.x[a.coord(i, 2)]
        width = float(hi-lo)
        e = .07 if k == 6 else float(a.center(j, a.J(a.normal(i, q))).error())
        f = max(0., min(1., (d-float(lo))/width))
        scores.append((w*width*e*(.1+min(f, 1.-f)), k))
    _, k = max(scores)
    return f"S {k}", k


def generate(alt):
    out = []
    stack = [a.START]
    while stack:
        box = stack.pop()
        line, k = solve(alt, box)
        out.append(line)
        if k is not None:
            if (box[a.BRANCHES.index(k)][1]-box[a.BRANCHES.index(k)][0]) < a.F(1, 10**5):
                raise ArithmeticError("split budget reached")
            left, right = a.children(box, k)
            stack.extend((right, left))
    n, lower = a.verify_tree(iter(out), alt)
    print("checked", n, "leaves at axis", int(alt), "minimum", float(lower), flush=True)
    return out


def main():
    a.guards()
    if len(sys.argv) != 2:
        raise SystemExit("usage: python tilt_generate.py OUTPUT")
    lines = generate(False)+generate(True)
    with open(sys.argv[1], "x", encoding="ascii", newline="\n") as f:
        f.write("\n".join(lines)+"\n")


if __name__ == "__main__":
    main()
