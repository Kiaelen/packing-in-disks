"""Compare the algebraic construction in the paper and the Lean specification.
Usage from eleven-squares: python -I -B comparison/compare.py /path/to/eleven
Only the Python file distributed with this paper is executed. Lean is read as text.
"""

import argparse
import hashlib
import re
import sys
import runpy
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled")

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
sys.path.insert(0, str(HERE))
from algebra import Rat, variable, lean_expression

PINS = {
    "Challenge.lean": "8843b4021c3b1c42f7fe123af013fb29f3436dcf2241e5df204b85aee244c359",
    "Solution.lean": "d560744c98b395c105ab04a49da5452f8c0a36ebc06c2cf31c9ee7024bb408ea",
    "ElevenModel.lean": "05d095f1f5b36a81eb52a052fdae3b1cc6e9b01457183edf8ae915753c0c367e",
    "certify11.py": "becb5163886cd85e44581e702eba35dbd960adb9e922a60f9333972cbf6586ee",
    "local11.tex": "49316eceae67041d24c9e4fb11dd9145add7e06e6312d216bb126e6a6a946642",
}


def pinned(path):
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(raw).hexdigest() != PINS[path.name]:
        raise ValueError(f"Unexpected revision of {path.name}")
    return raw.decode("utf8")


def between(s, start, stop):
    return s[s.index(start) : s.index(stop, s.index(start))]


def frame(q):
    return (1 - q**2) / (1 + q**2), 2 * q / (1 + q**2)


def algebra(s, c):
    # Work over a rational function field in the 24 paper coordinates
    # and the free height. No numerical evaluation points are used.
    x = [variable(i) for i in range(27)]
    y = x[:24]
    t = y[:21] + list(frame(y[21])) + list(frame(y[22])) + [y[23], x[26]]
    g = c["equations"].__globals__
    old = g["I"]
    try:
        g["I"] = Rat
        residuals, jac = c["equations"](y)
        z, axes, radius = c["layout"](y, x[26])
    finally:
        g["I"] = old
    assert radius == t[25] and len(residuals) == len(jac) == 24
    chart = between(s, "def board (t", "def bottom")
    tiles = re.findall("⟨([^⟩]+)⟩", chart)
    assert len(tiles) == 11
    for i, tile in enumerate(tiles, 1):
        X, Y, a, b = [lean_expression(u.strip(), t) for u in tile.split(",")]
        assert (X, Y) == z[i] and ((a, b), (-b, a)) == axes[i], ("pose", i)
    floor = between(s, "def bottom", "def top").split(":=")[1].strip()
    ceil = between(s, "def top", "def Moving").split(":=")[1].strip()
    nx, ny = axes[8][1]
    assert lean_expression(floor, t) == z[6][1] + 1
    assert (
        lean_expression(ceil, t)
        == z[8][1] + (nx * (z[8][0] - z[7][0]) - (1 + nx + ny) / 2) / ny
    )
    print("PASS all centers and directions, free height and both slider endpoints")
    rows = re.findall(
        r"^  (\w+) : (.+?) = 0$", between(s, "structure Contacts", "def Enclosed"), re.M
    )
    expected = [
        (prefix + str(i + 1), factor)
        for prefix, n, factor in [("wall", 10, 8), ("parallel", 9, 1), ("tilted", 5, 2)]
        for i in range(n)
    ]
    assert [k for k, _ in rows] == [k for k, _ in expected] + ["unitA", "unitB"]
    for i, (key, expr) in enumerate(rows):
        polynomial = lean_expression(expr, x)
        target = polynomial.substitute(t)
        if i >= 24:
            j = 21 + 2 * (i - 24)
            assert polynomial == x[j] ** 2 + x[j + 1] ** 2 - 1, key
            assert target == 0, key
            continue
        factor = expected[i][1]
        assert target == factor * residuals[i], key
        assert len(jac[i]) == 24
        for j in range(24):
            assert target.derivative(j) == factor * jac[i][j], ("Jacobian", key, j)
    # Invert the half-angle chart on the unit circle, off the pole.
    q, a, b = x[:3]
    u, v = frame(q)
    assert v / (1 + u) == q
    u, v = frame(b / (1 + a))
    d = (1 + a) ** 2 + b**2
    assert (u - a) * d == (1 + a) * (1 - a * a - b * b)
    assert (v - b) * d == b * (1 - a * a - b * b)
    print("PASS 24 contact identities, 576 first partials, 2 unit identities and inverse chart")


def boxes(s, c, tex):
    scale = int(re.search(r"def scale : ℤ := (\d+)", s)[1])
    seed = [
        int(a)
        for a in re.findall(
            r"-?\d+", between(s, "def seed", "structure Contacts").split("![")[1].split("]")[0]
        )
    ]
    assert scale == 10**65 and len(seed) == 26
    assert "∀ i, |scale*t i-seed i| ≤ 1" in s
    table = between(tex, r"\begin{array}{r|rr}", "The following lists specify")
    assert list(map(F, re.findall(r"-?\d+\.\d{14}", table))) == c["SEED"]
    I = c["I"]
    t = [I(F(a - 1, scale), F(a + 1, scale)) for a in seed]
    assert t[21].lo > F("0.88") and t[23].lo > F("0.91") and t[24].hi < 0
    projected = t[:21] + [t[22] / (1 + t[21]), t[24] / (1 + t[23]), t[25]]
    refined = c["root"]()
    assert len(projected) == len(refined) == len(c["SEED"]) == 24
    largest = max((z - q).mag() for z, q in zip(projected, c["SEED"]))
    assert largest < F("4e-14") < F("1e-11")
    delta = max((z - (q.lo + q.hi) / 2).mag() for z, q in zip(projected, refined))
    assert delta < F("2e-65") < F("1e-60")
    assert all(q.lo < z.lo <= z.hi < q.hi for z, q in zip(projected, refined))
    assert all(q.hi - q.lo == F("2e-60") for q in refined)
    print("PASS projected box in both contraction boxes (offsets < 4e-14 and < 2e-65)")
    c["family"](refined)
    floor = t[11] + 1
    ceil = t[14] + (-t[24] * (t[13] - t[12]) - (1 - t[24] + t[23]) / 2) / t[23]
    assert F("-0.40") < floor.lo <= floor.hi < ceil.lo <= ceil.hi < F("-0.31")
    small = F("2.21386684613328644884004288687450535")
    a, b = map(
        F, re.findall(r"\d+\.\d{60}", between(s, "theorem minimum", "theorem exact_radius"))
    )
    assert small < a < t[25].lo <= t[25].hi < b < small + F("1e-35")
    assert b - a == F("1e-60")
    print("PASS strict 60-place enclosure implies the paper's 35-place bound")


def printed_bounds(s, paper):
    # Detect transcription errors in the displayed constants. This does
    # not interpret arbitrary LaTeX or certify the argument in the prose.
    formal = (paper / "formal.tex").read_text("utf8")
    main = (paper / "main.tex").read_text("utf8")
    theorem = between(main, r"\label{thm:global11}", r"\end{theorem}")
    result = between(formal, r"\label{thm:formal11}", r"\end{theorem}")
    d = re.search(r"d=(\d+\.\d{60})\.", result)[1]
    bounds = between(s, "theorem minimum", "theorem exact_radius")
    a, b = re.findall(r"\d+\.\d{60}", bounds)
    assert a == d and F(b) - F(d) == F("1e-60")
    assert r"d<R_{11}<d+10^{-60}" in result
    assert r"R_{11}=\Rs=" + d[:37] + r"\ldots" in theorem
    cap = re.search(r"\(hu : r ≤ (\d+\.\d+)\)", between(s, "theorem stability", "theorem capacity"))[1]
    assert F(cap) == F(221386685, 10**8)
    for name in ("formal.tex", "stability.tex"):
        assert r"R_{\rm s}=" + cap + "$" in (paper / name).read_text("utf8")
    close = between(s, "def CloseTo", "end ElevenRoot")
    assert "let D := (r^2-(t 25)^2)/(2*t 25)" in close
    x, y, angle, low, high = map(int, re.findall(r"(\d+)\*D", close))
    assert x == y == angle and low == high
    def coefficients(block):
        return tuple(map(int, re.findall(r"\\le\s*(\d+)\\Delta", block)))
    assert coefficients(result) == (x, low) == (201, 402)
    assert coefficients(theorem) == (384, 960)
    assert x <= 384 and low <= 960
    assert 0 < angle * (F(cap)**2 - F(d)**2) / (2 * F(d)) < F("1e-6")
    print("PASS printed radius, common search cap and componentwise stability constants")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path, help="eleven directory of the Lean repository")
    args = parser.parse_args()
    text = {k: pinned(args.lean / k) for k in PINS if k.endswith(".lean")}
    s = text["Challenge.lean"]
    assert text["ElevenModel.lean"] == s.split("namespace ElevenDisk\n")[0].rstrip() + "\n"
    py = PAPER / "checks" / "eleven" / "certify11.py"
    pinned(py)
    tex = pinned(PAPER / "papers" / "eleven" / "local11.tex")
    c = runpy.run_path(str(py))
    algebra(s, c)
    boxes(s, c, tex)
    printed_bounds(s, PAPER / "papers" / "eleven")
    print("PASS correspondence checks. Run Lean independently for the global proof.")


if __name__ == "__main__":
    main()
