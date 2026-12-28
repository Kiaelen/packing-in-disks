"""Exact exclusion of a closed neighborhood of the tilted competitor.

Run python -I -B tilt_a.py with tilt_a.cert next to this file.
The checker uses only the Python standard library. It needs no LP solver.
The optional --header check also compares the input window in tilt.hpp.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
HALF = F(1, 2)
T = F(1, 10)
R = F(1107, 500)
BETA = F(-1985325, 10**7)
GAMMA = F(-2432664, 10**7)
# Reference center in each site's reference axes, in 10^-5 units.
XY = ((0, 0), (148132, -49072), (48132, -53220), (100000, 113008),
      (-165804, 0), (0, 165804), (-61835, -141218), (-51868, -35500),
      (-3336, 65804), (38165, -153220), (-151868, -41218), (-113008, 100000))
# 1 and 2 denote the first and second reference axes of the source.
FLATS = ((2, 1, 1), (5, 3, 1), (7, 2, 1), (8, 5, 2), (9, 2, 2),
         (9, 6, -1), (10, 6, -2), (10, 7, 1), (11, 4, -2), (6, 7, 2))
# Last two entries give the corner of the target, in half-side units.
TILTS = ((1, 3, 2, 1, -1), (2, 8, 2, 1, -1), (10, 4, 2, 1, -1),
         (5, 11, -1, 1, 1), (11, 8, 1, -1, 1))
WALLS = ((1, 1, -1), (3, 1, 1), (4, -1, -1), (4, -1, 1),
         (5, -1, 1), (5, 1, 1), (6, -1, -1), (9, 1, -1),
         (10, -1, -1), (11, -1, 1))
BRANCHES = (6, 9, 10, 11, 12, 13)
START = ((-2*T, 2*T),) * len(BRANCHES)


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def J(x):
    return -x[1], x[0]


def mul(a, x):
    return a*x[0], a*x[1]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]


def parameter(i):
    return BETA if i in (3, 5, 8) else GAMMA if i in (4, 11) else F(0)


def axis(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


U = tuple(axis(parameter(i)) for i in range(12))
V = tuple(J(u) for u in U)


def normal(i, k):
    return mul(1 if k > 0 else -1, U[i] if abs(k) == 1 else V[i])


def corner(i, a, b):
    return mul(HALF, add(mul(a, U[i]), mul(b, V[i])))


def base(i):
    return add(mul(F(XY[i][0], 10**5), U[i]), mul(F(XY[i][1], 10**5), V[i]))


def coord(i, r):
    return 3*(i-1)+r


LIMIT = tuple(F(18, 100) if i == 7 and r == 1 else F(0) if i == 7 and r == 2 else T
              for i in range(1, 12) for r in range(3))


class Linear:
    """Affine function of the 33 centered variables, required nonnegative."""
    def __init__(self, c=0, terms=None):
        self.c = F(c)
        self.a = terms if terms is not None else {}

    def __add__(self, b):
        if not isinstance(b, Linear):
            return Linear(self.c+b, self.a)
        a = self.a.copy()
        for k, x in b.a.items():
            a[k] = a.get(k, 0)+x
        return Linear(self.c+b.c, a)

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return -self+b

    def __mul__(self, b):
        return Linear(self.c*b, {k: x*b for k, x in self.a.items()})

    __rmul__ = __mul__

    def error(self):
        return sum(LIMIT[k]*abs(x) for k, x in self.a.items())

    def low(self):
        return self.c-self.error()

    def high(self):
        return self.c+self.error()


def tau(i):
    return Linear(0, {coord(i, 2): F(1)})


def center(i, n):
    return Linear(dot(base(i), n), {coord(i, 0): dot(U[i], n), coord(i, 1): dot(V[i], n)})


def projection(j, n, c=(0, 0)):
    """Bounds on n dot R_phi(Y_j+c), for |tan(delta_i)|, |tan(delta_j)| <= T."""
    vals = []
    for s, t in product((-1, 1), repeat=2):
        z = add(base(j), add(mul(s*LIMIT[coord(j, 0)], U[j]), mul(t*LIMIT[coord(j, 1)], V[j])))
        p = add(z, c)
        # 1-2T^2 <= cos(phi) <= 1 and |sin(phi)| <= 2T.
        for co, si in product((1-2*T*T, 1), (-2*T, 2*T)):
            vals.append(co*dot(n, p)-si*dot(J(n), p))
    return min(vals), max(vals)


def guards():
    for k, (i, j, a) in enumerate(FLATS):
        n = normal(i, a)
        require(n == normal(j, a), "reference axes disagree")
        for r, s, sign in ((i, j, 1), (j, i, -1)):
            # Test the projection of z_j-z_i on each axis of site r.
            for trans, e in enumerate((n, J(n))):
                q = mul(sign, e)
                l, u = projection(s, q)
                l -= center(r, q).high()
                u -= center(r, q).low()
                require(l > -1, ("reverse axis", k, r))
                if trans and k != 6:
                    require(u < 1, ("transverse axis", k, r, u))
    for k, (i, j, a, b, d) in enumerate(TILTS, 9):
        n, c = normal(i, a), corner(j, b, d)
        l, _ = projection(j, n, c)
        require(l-center(i, n).high() > -HALF, ("opposite face", k))
        m = J(n)
        l, u = projection(j, m, c)
        h = center(i, m).high()
        if k == 11:
            # This tilted pair uses i=10, m=(-1,0), n=(0,1).
            # The corner in direction m-n forces m dot Y_10 < 1.56.
            require(i == 10 and m == (-1, 0), "special transverse bound")
            y = center(i, n).high()
            h = F(156, 100)
            require(y < 0 and (h+HALF)**2+(HALF-y)**2 > R*R, "left wall")
        require(l-h > -HALF and u-center(i, m).low() < HALF, ("transverse face", k))


def upper_sqrt(x):
    scale = 10**12
    b = F(isqrt(x.numerator*scale**2//x.denominator)+1, scale)
    require(b >= 0 and b*b >= x, "sqrt enclosure")
    return b


def wall_rows():
    for i, s, t in WALLS:
        c = corner(i, s, t)
        v = add(base(i), c)
        for a in (0, 10, -10, 22, -22, 36, -36, 52, -52):
            n = add(v, mul(F(a, 1000), J(v)))
            yield R*upper_sqrt(dot(n, n))-dot(n, c)-center(i, n)


def chord(l, u, fl, fu, d):
    return fl+((fu-fl)/(u-l))*(d-l)


def flat_rows(k, alt, l, u):
    i, j, a = FLATS[k]
    n = normal(i, 1 if alt else a)
    m = J(n)
    x, y = center(i, n), center(j, n)
    ti, tj = center(i, m), center(j, m)
    d = tau(j)-tau(i)
    # alpha(s)*|d| is a lower bound on x_j-x_i-1 when sign(d)=s.
    g = T/2 if 7 in (i, j) else T
    ell = 1-T*T/2 if 7 in (i, j) else 1/(1+T*T)
    def alpha(s):
        a1 = HALF+(s*ti).low()+g*min(0, (-x-HALF).low())
        a2 = HALF+(s*tj).low()+g*min(0, (y-HALF).low())
        a = min(a1, a2)
        return min(a, a*ell)
    p, q = alpha(1), alpha(-1)
    lhs = y-x-1
    if p+q >= 0:
        yield lhs-p*d
        yield lhs+q*d
    else:
        def f(t):
            return max(t, 0)*p+max(-t, 0)*q
        yield lhs-chord(l, u, f(l), f(u), d)


def tilt_rows(k, l, u):
    i, j, a, b, e = TILTS[k-9]
    n, c = normal(i, a), corner(j, b, e)
    m = J(n)
    X = center(j, n)+dot(n, c)
    Y = center(j, m)+dot(m, c)
    d = tau(j)-tau(i)
    # sin(phi)*Y >= d*Y - sigma*|d|.
    sigma = T*T*max(abs(Y.low()), abs(Y.high()))
    loss = sigma*chord(l, u, abs(l), abs(u), d)
    # (1-cos(phi))*X >= A*d^2.
    A = X.low()*(HALF*(1-T*T)**2 if X.low() >= 0 else HALF/(1-T*T))
    if A < 0:
        qs = (A*chord(l, u, l*l, u*u, d),)
    else:
        qs = tuple(A*v*(2*d-v) for v in (l+(u-l)*j/4 for j in range(5)))
    for q in qs:
        for v, z in ((l, Y.low()), (u, Y.high())):
            # (d-v)(Y-z) >= 0 for each matching pair of endpoints.
            yield X-center(i, n)-HALF+loss-q-v*(Y-z)-z*d


@lru_cache(maxsize=None)
def common():
    rows = list(wall_rows())
    for k in range(len(FLATS)):
        if k != 6:
            rows.extend(flat_rows(k, False, -2*T, 2*T))
    return tuple(rows)


@lru_cache(maxsize=None)
def section(k, alt, l, u):
    i, j = (FLATS[k] if k == 6 else TILTS[k-9])[:2]
    d = tau(j)-tau(i)
    rows = [d-l, u-d]
    rows.extend(flat_rows(6, alt, l, u) if k == 6 else tilt_rows(k, l, u))
    return tuple(rows)


def rows(alt, box):
    out = list(common())
    for k, (l, u) in zip(BRANCHES, box):
        out.extend(section(k, alt, l, u))
    return out


def children(box, k):
    a = BRANCHES.index(k)
    l, u = box[a]
    v = (l+u)/2
    return tuple(box[:a]+(p,)+box[a+1:] for p in ((l, v), (v, u)))


def verify_leaf(alt, box, pairs):
    data = rows(alt, box)
    total = Linear()
    weight = 0
    for idx, w in pairs:
        require(0 <= idx < len(data) and w > 0, "multiplier")
        total += w*data[idx]
        weight += w
    require(total.high() < 0, "nonnegative combination fails to give a contradiction")
    return -total.high()/weight


def verify_tree(lines, alt):
    stack = [START]
    bounds = []
    while stack:
        box = stack.pop()
        tok = next(lines).split()
        if tok[0] == "S":
            require(len(tok) == 2, "bad split")
            left, right = children(box, int(tok[1]))
            stack.extend((right, left))
        else:
            require(tok[0] == "F" and len(tok) % 2 == 1, "bad leaf")
            nums = list(map(int, tok[1:]))
            bounds.append(verify_leaf(alt, box, zip(nums[0::2], nums[1::2])))
    return len(bounds), min(bounds)


def atan_bounds(t):
    require(0 <= t < 1, "atan argument")
    a = sum((-1)**k*t**(2*k+1)/(2*k+1) for k in range(14))
    return a, a+t**29/29


def header():
    src = (ROOT/"tilt.hpp").read_text(encoding="utf8")
    text = src.split("window[12] = {", 1)[1].split("};", 1)[0]
    data = [list(map(int, re.findall(r"-?\d+", s))) for s in re.findall(r"\{([^{}]+)\}", text)]
    require(len(data) == 12, "window size")
    # Machin's identity and the alternating series imply the following
    # rational bounds for the angles used by the integer input adapter.
    p, q = atan_bounds(F(1, 5))
    r, s = atan_bounds(F(1, 239))
    pi0, pi1 = 16*p-4*s, 16*q-4*r
    upper = 180*atan_bounds(T)[0]/pi1
    for i in range(1, 12):
        x, y, angle, dx, dy, da = data[i]
        a, b = atan_bounds(-parameter(i))
        q = (0, 0, -1, 1, 2, 1, -1, -2, 1, -1, 2, 2)[i]
        u, v = XY[i]
        for _ in range(q % 4):
            u, v = v, -u
        require((x, y) == (10*u, 10*v), "input center")
        require(dx == 10**6*LIMIT[coord(i, 0)] and dy == 10**6*LIMIT[coord(i, 1)], "input length")
        pivot = 180+90*q
        require(0 <= da and da == (0 if i == 7 else 5700000), "input angular limit")
        if i == 7:
            require(angle == 0 and pivot == 0, "gauge")
        for z in (pivot-360*b/pi0, pivot-360*a/pi1):
            require(abs(F(angle, 10**6)-z)+F(da, 10**6) <= upper, "input angle")
    print("PASS tilt.hpp data, including rational angle enclosures")


def main():
    guards()
    print("PASS all flat and tilted projection tests")
    lines = iter((ROOT/"tilt_a.cert").read_text(encoding="ascii").splitlines())
    for alt in (False, True):
        count, bound = verify_tree(lines, alt)
        print("PASS axis", int(alt), "leaves", count, "minimum weighted contradiction >", 
              F((bound*10**12).__floor__()-1, 10**12))
    require(next(lines, None) is None, "trailing certificate")
    if "--header" in sys.argv:
        header()
    print("PASS excluded closed tilted window at R <=", R)


if __name__ == "__main__":
    main()
