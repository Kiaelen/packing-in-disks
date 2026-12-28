"""Rational window certificates for the shifted family of eleven-square boxes."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
HALF = F(1, 2)
R = F(1107, 500)
FLATS = ((2, 1, 1), (3, 1, -2), (7, 2, 1), (8, 5, 2), (9, 2, 2),
         (9, 6, -1), (10, 7, 1), (11, 4, -2), (6, 7, 2), (10, 6, -2))
TILTS = ((5, 3, 1, -1, 1), (2, 8, 2, 1, -1), (10, 4, 2, 1, -1),
         (5, 11, -1, 1, 1), (11, 8, 1, -1, 1), (8, 7, -2, 1, 1))
WALLS = ((1, 1, -1), (3, 1, 1), (4, -1, -1), (4, -1, 1),
         (5, -1, 1), (5, 1, 1), (6, -1, -1), (9, 1, -1),
         (10, -1, -1), (11, -1, 1))
BRANCHES = (9, 10, 11, 12, 13, 14)
Q = (0, 0, -1, 0, 2, 1, -1, -2, 1, -1, 2, 2)
# x low, x high, y low, y high, maximum absolute tangent, all in 10^-3.
WINDOWS = [
    (-218, -260, [
        (1450,1485,-545,-480,30), (555,572,452,472,20),
        (1465,1510,435,520,30), (1605,1660,-82,20,39),
        (1638,1660,-30,25,25), (1315,1385,-768,-660,40),
        (538,546,325,355,0), (644,658,-3,17,25),
        (1550,1592,230,325,38), (1530,1555,328,368,20),
        (975,1190,-1160,-940,95)]),
    (-257, -277, [
        (1442,1462,-560,-530,15), (563,573,446,456,10),
        (1485,1510,435,470,15), (1620,1650,-5,22,15),
        (1630,1645,65,88,15), (1295,1380,-795,-670,50),
        (545,553,308,325,0), (634,642,98,110,10),
        (1555,1602,205,300,45), (1542,1555,330,350,8),
        (1125,1175,-1000,-950,28)]),
    (-289, -293, [
        (1425,1445,-585,-560,12), (584,596,430,442,10),
        (1500,1525,410,440,12), (1620,1650,-25,25,15),
        (1610,1630,120,150,15), (1305,1335,-780,-745,18),
        (558,568,310,325,0), (615,627,128,146,12),
        (1580,1600,220,245,12), (1555,1570,295,315,8),
        (1125,1155,-1003,-970,15)])]


def configure(k):
    global U, V, D, XY, LIMIT, START
    beta, gamma, data = WINDOWS[k]
    U = tuple(axis(F(beta if i in (5, 8) else gamma if i in (4, 11) else 0, 1000))
              for i in range(12))
    V = tuple(J(u) for u in U)
    XY = [(0, 0)]
    LIMIT = []
    D = [F(0)]
    for i, (x, X, y, Y, t) in enumerate(data, 1):
        for _ in range((-Q[i]) % 4):
            x, X, y, Y = y, Y, -X, -x
        XY.append((50*(x+X), 50*(y+Y)))
        LIMIT.extend([F(X-x, 2000), F(Y-y, 2000), F(t, 1000)])
        D.append(F(t, 1000))
    START = tuple((-D[i]-D[j], D[i]+D[j]) for i,j,*_ in TILTS)
    common.cache_clear()
    section.cache_clear()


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


def axis(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def normal(i, k):
    return mul(1 if k > 0 else -1, U[i] if abs(k) == 1 else V[i])


def corner(i, a, b):
    return mul(HALF, add(mul(a, U[i]), mul(b, V[i])))


def base(i):
    return add(mul(F(XY[i][0], 10**5), U[i]), mul(F(XY[i][1], 10**5), V[i]))


def coord(i, r):
    return 3*(i-1)+r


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


def projection(i, j, n, c=(0, 0)):
    """Bounds on n dot R_phi(Y_j+c), with |phi| <= D[i]+D[j]."""
    T = (D[i]+D[j])/2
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
                l, u = projection(r, s, q)
                l -= center(r, q).high()
                u -= center(r, q).low()
                require(l > -1, ("reverse axis", k, r))
                if trans:
                    require(u < 1, ("transverse axis", k, r, u))
    for k, (i, j, a, b, d) in enumerate(TILTS, 9):
        n, c = normal(i, a), corner(j, b, d)
        l, _ = projection(i, j, n, c)
        require(l-center(i, n).high() > -HALF, ("opposite face", k))
        m = J(n)
        l, u = projection(i, j, m, c)
        h = center(i, m).high()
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


def flat_rows(k):
    i, j, a = FLATS[k]
    n = normal(i, a)
    T = max(D[i], D[j])
    u = D[i]+D[j]
    l = -u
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
    T = max(D[i], D[j])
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
        rows.extend(flat_rows(k))
    return tuple(rows)


@lru_cache(maxsize=None)
def section(k, alt, l, u):
    i, j = TILTS[k-9][:2]
    d = tau(j)-tau(i)
    rows = [d-l, u-d]
    rows.extend(tilt_rows(k, l, u))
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


def angle_data(k):
    p, q = atan_bounds(F(1, 5))
    r, s = atan_bounds(F(1, 239))
    pi0, pi1 = 16*p-4*s, 16*q-4*r
    beta, gamma, data = WINDOWS[k]
    for i, (x, X, y, Y, t) in enumerate(data, 1):
        v = beta if i in (5, 8) else gamma if i in (4, 11) else 0
        a, b = atan_bounds(F(-v, 1000))
        width = 180*atan_bounds(F(t, 1000))[0]/pi1
        pivot = 180+90*Q[i]
        lo = (1000*(pivot-360*a/pi1-width)).__ceil__()
        hi = (1000*(pivot-360*b/pi0+width)).__floor__()
        require(lo <= hi, "input angle range")
        if i == 7:
            require(lo == hi == 0, "gauge")
        yield (x, X, y, Y, lo, hi)


def header():
    src = (ROOT/"side.hpp").read_text(encoding="utf8")
    text = src.split("window[count][12] = {", 1)[1].split("};", 1)[0]
    rows = [tuple(map(int, re.findall(r"-?\d+", s))) for s in re.findall(r"\{([^{}]+)\}", text)]
    expected = []
    for k in range(len(WINDOWS)):
        expected.append((0,)*6)
        expected.extend(angle_data(k))
    require(rows == expected, "side.hpp data")
    print("PASS side.hpp data and angle enclosures")


def main():
    lines = iter((ROOT/"side.cert").read_text(encoding="ascii").splitlines())
    for k in range(len(WINDOWS)):
        configure(k)
        guards()
        n, lower = verify_tree(lines, k)
        print("PASS window", k, "leaves", n, "minimum weighted contradiction >",
              F((lower*10**12).__floor__()-1, 10**12))
    require(next(lines, None) is None, "trailing certificate")
    if "--header" in sys.argv:
        header()
    print("PASS excluded shifted windows at R <=", R)


if __name__ == "__main__":
    main()
