"""Three eight-site exclusion certificates for shifted eleven-square boxes."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
HALF = F(1, 2)
R = F(1107, 500)
OMIT = (6, 8, 9)
FLATS = ((2, 1, 1), (3, 1, -2), (7, 2, 1), (10, 7, 1), (11, 4, -2))
TILTS = ((5, 3, 1, -1, 1), (10, 4, 2, 1, -1), (5, 11, -1, 1, 1))
WALLS = ((1, 1, -1), (3, 1, 1), (4, -1, -1), (4, -1, 1),
         (5, -1, 1), (5, 1, 1), (10, -1, -1), (11, -1, 1))
BRANCHES = (9, 10, 11)
Q = (0, 0, -1, 0, 2, 1, -1, -2, 1, -1, 2, 2)
# x low, x high, y low, y high, maximum absolute tangent in 10^-3.
# The all-zero placeholders are never used in any inequality.
WINDOWS = [
    (-217, -262, [
        (1445,1480,-544,-504,17), (543,559,455,467,11),
        (1474,1504,452,494,17), (1615,1651,-34,34,25),
        (1648,1662,-14,14,14), (0,0,0,0,0),
        (360,700,250,450,0), (0,0,0,0,0),
        (0,0,0,0,0), (1532,1546,351,373,11),
        (1089,1166,-1042,-958,31)]),
    (-278, -281, [
        (1434,1456,-566,-544,14), (579,593,439,453,12),
        (1488,1517,428,457,14), (1618,1648,-28,28,21),
        (1614,1631,113,140,17), (0,0,0,0,0),
        (360,700,250,450,0), (0,0,0,0,0),
        (0,0,0,0,0), (1544,1566,306,337,14),
        (1112,1153,-1013,-972,22)])]


WINDOWS.append((-270, -280, [
    (1441, 1463, -562, -526, 13),
    (572, 590, 441, 457, 8),
    (1482, 1508, 435, 474, 14),
    (1623, 1643, -18, 18, 14),
    (1617, 1635, 60, 143, 32),
    (0, 0, 0, 0, 0),
    (543, 559, 314, 350, 0),
    (0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0),
    (1542, 1559, 318, 347, 11),
    (1116, 1156, -1013, -969, 14)]))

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
    require(all(i not in OMIT and j not in OMIT for i, j, *_ in FLATS+TILTS), "omitted pair")
    require(all(i not in OMIT for i, *_ in WALLS), "omitted wall")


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


def rows():
    out = list(wall_rows())
    for k in range(len(FLATS)):
        out.extend(flat_rows(k))
    for k, (l, u) in zip(BRANCHES, START):
        out.extend(tilt_rows(k, l, u))
    for row in out:
        require(all(i//3+1 not in OMIT or v == 0 for i, v in row.a.items()), "omitted coordinate")
    return out


def verify(pairs):
    data = rows()
    total = Linear()
    weight = 0
    for idx, w in pairs:
        require(0 <= idx < len(data) and w > 0, "multiplier")
        total += w*data[idx]
        weight += w
    require(total.high() < 0, "nonnegative combination fails to give a contradiction")
    return -total.high()/weight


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
        if i in OMIT:
            yield (0,)*6
            continue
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
    src = (ROOT/"side_extended.hpp").read_text(encoding="utf8")
    text = src.split("window[count][12] = {", 1)[1].split("};", 1)[0]
    rows = [tuple(map(int, re.findall(r"-?\d+", s))) for s in re.findall(r"\{([^{}]+)\}", text)]
    expected = []
    for k in range(len(WINDOWS)):
        expected.append((0,)*6)
        expected.extend(angle_data(k))
    require(rows == expected, "side_extended.hpp data")
    print("PASS side_extended.hpp data and angle enclosures")


def main():
    lines = iter((ROOT/"side_extended.cert").read_text(encoding="ascii").splitlines())
    for k in range(len(WINDOWS)):
        configure(k)
        guards()
        row = next(lines).split()
        require(row[0]=="F" and len(row)%2==1, "multiplier line")
        v = list(map(int, row[1:]))
        lower = verify(zip(v[::2], v[1::2]))
        print("PASS eight-site window", k, "weighted contradiction >",
              F((lower*10**12).__floor__()-1, 10**12))
    require(next(lines, None) is None, "trailing certificate")
    if "--header" in sys.argv:
        header()
    print("PASS excluded shifted windows at R <=", R)


if __name__ == "__main__":
    main()
