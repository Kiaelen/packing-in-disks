"""Secondary fixed-point numerical cross-check for twelve unit squares.

Uses a quadtree, inverse-sine bracketing, and a derived absolute error
budget for rounded rectangle values at scale D = 10^16. See replay.py for
the directed-interval covering proof. The Lean proof uses neither script.
Python 3.9 or newer is sufficient.
"""

from math import isqrt, asin, factorial
from functools import lru_cache
from collections import Counter


D = 10**16
H = D // 2
P = 15707963267948966  # pi/2 within 1/D, checked below


def require(ok):
    if not ok:
        raise ArithmeticError("fixed-point cross-check failed")


# Fixed point closed intervals with denominator D.
class I:
    def __init__(self, l, h=None):
        self.l = l
        self.h = l if h is None else h
        require(self.l <= self.h)

    def __add__(a, b):
        return I(a.l + b.l, a.h + b.h)

    def __neg__(a):
        return I(-a.h, -a.l)

    def __sub__(a, b):
        return a + -b

    def __mul__(a, b):
        z = a.l * b.l, a.h * b.l, a.l * b.h, a.h * b.h
        return I(min(z) // D, -(-max(z) // D))

    def __truediv__(a, b):
        require(b.l > 0)
        return a * I(D * D // b.h, -(-D * D // b.l))

    def root(a):
        return I(isqrt(a.l * D), isqrt(a.h * D) + 1)

    def mag(a):
        return max(-a.l, a.h)


one = I(D)
half = I(H)


def circle(t, x):
    return (t * t - x * x).root()


def cube(x):
    return x * x * x


# Use a higher scale for the Machin identity.
def machin():
    m = D**3

    def series(n):
        s = sum((-1) ** i * m // ((2 * i + 1) * n ** (2 * i + 1)) for i in range(40))
        require(n**81 > m)
        return s

    z = 8 * series(5) - 2 * series(239)
    require(abs(z - P * D**2) + 420 < D**2)


machin()

A = {
    20: 2955235135,
    44: 622377870,
    54: 11086314513,
    56: 542913401,
    123: 11727426578,
    128: 21615044889,
    136: 7723453843,
    140: 13129167069,
    144: 7285467437,
    149: 4865329067,
    154: 16952833841,
    160: 2769430190,
    166: 3204398918,
}
bonus = 14668361034
B = {
    57: 1371954033,
    58: 361436280,
    70: 163219433,
    124: 1244173606,
    125: 66099880,
    127: 2742821952,
    128: 269370551,
    132: 349325112,
}
disks = {
    18: 3738938098,
    95: 76935855,
    97: 191269751,
    98: -239953142,
    99: 32624977,
    105: -265679889,
    110: 300520443,
    112: -144343689,
    113: -8279523065,
    114: 13368422375,
}


def radius(n):
    return I(n * (D // 100))


def weight(n):
    return I(n * (D // 10**10))


def coefficients():
    # Solve outer tangential derivative, then inner first derivative.
    w = {n: weight(v) for n, v in B.items() if n not in (57, 127)}
    c = {n: weight(v) for n, v in disks.items()}
    require(all(sum(v for n, v in disks.items() if n >= k) >= 0 for k in disks))

    def outer(n):
        t = radius(n)
        return half / circle(t, one) - one / t

    g = I(0)
    for n, v in w.items():
        if n > 100:
            g = g + v * outer(n)
    for n, v in c.items():
        if n > 100:
            t = radius(n)
            g = g + v * (half * circle(t, one) - t + one)
    w[127] = g / (-outer(127))
    g = I(0)
    for n, v in w.items():
        t = radius(n)
        g = g + (v / circle(t, one) if n > 100 else -v / t)
    for n, v in c.items():
        t = radius(n)
        g = g + v * (circle(t, one) - one if n > 100 else -t)
    w[57] = g * radius(57)
    for n, v in w.items():
        require(v.l > 0 and v.h - v.l <= 100)
        if n in (57, 127):
            print("fixed-point arc weight", n, (v.l, v.h), "/ 10^16")
    return w, c


W, C = coefficients()


# Local second derivative tests. Coordinates in these tests are displacements.
def local_inner(u):
    g = m = I(0)
    for n, w in W.items():
        t = radius(n)
        z = u if n < 100 else one + u
        g = g + (w if n > 100 else -w) * z / cube(circle(t, z))
    for n, c in C.items():
        t = radius(n)
        z = u if n < 100 else one + u
        f = c if n < 100 else -c
        g = g + f * z / circle(t, z)
        m = m + f
    return g.l - m.mag()


def local_outer(v):
    p = one + v
    j = circle(I(5 * D).root(), p)
    u = j - one
    du = -p / j
    ddu = -I(5 * D) / cube(j)
    gx = xx = xy = yy = I(0)
    for n, w in W.items():
        if n < 100:
            continue
        t = radius(n)
        h = circle(t, u)
        gx = gx - w / h
        xx = xx - w * u / cube(h)
        yy = yy - w * v / cube(circle(t, v))
    for n, c in C.items():
        if n < 100:
            continue
        t = radius(n)
        h = circle(t, u)
        gx = gx - c * (h - v)
        xx = xx + c * u / h
        xy = xy + c
        yy = yy + c * v / circle(t, v)
    return (xx * du * du + I(2 * D) * xy * du + yy + gx * ddu).l


L = D // 200


def curvature(fn):
    def visit(a, b):
        z = fn(I(a, b))
        if z > 0:
            return z
        require(b - a > D // 10**7)
        m = (a + b) // 2
        return min(visit(a, m), visit(m, b))

    return visit(-L, L)


print("curvature", curvature(local_inner), curvature(local_outer))

# Inverse sine. Floating point only suggests a bracket.
Q = D**3
SINE_ERR = 60
ANGLE_ERR = 16


def sin_approx(z):
    # 26 terms. Each recurrence rounds by <1/Q and contracts by <1/2.
    require(0 <= z <= P)
    s = t = z * D**2
    for j in range(1, 26):
        t = t * z * z // (D * D * (2 * j) * (2 * j + 1))
        s += -t if j % 2 else t
    return s


# Every Taylor recurrence multiplier is at most (P/D)^2/6 < 1/2,
# so each term is in error by less than 2/Q. The first term is exact.
# The first omitted term is at most 2^53/53! < 1/Q.
require(P + 1 < 2 * D and P**2 < 3 * D**2)
require(2**53 * Q < factorial(53))
require(25 * 2 + 1 < SINE_ERR)


def midpoint(lo, hi):
    require(0 <= lo <= hi <= P + 1 and hi - lo <= 2 * ANGLE_ERR)
    return (lo + hi) // 2


@lru_cache(maxsize=400000)
def angle(a, r):
    if a == 0:
        return 0
    if a >= r:
        return P
    z = max(0, min(P, round(asin(a / r) * D)))
    lo, hi = 0, P + 1
    for k in (8, 64, 1024):
        l = max(0, z - k)
        h = min(P + 1, z + k)
        if l < P and (l == 0 or (sin_approx(l) + SINE_ERR) * r < a * Q):
            lo = l
        if h >= P or (sin_approx(h) - SINE_ERR) * r > a * Q:
            hi = max(h, P + 1) if h >= P else h
        if hi - lo <= 2 * ANGLE_ERR:
            return midpoint(lo, hi)
    while hi - lo > 2 * ANGLE_ERR:
        m = (lo + hi) // 2
        require(m < P)  # Below pi/2, where sine is increasing.
        v = sin_approx(m) * r - a * Q
        require(abs(v) > SINE_ERR * r)
        if v < 0:
            lo = m
        else:
            hi = m
    return midpoint(lo, hi)


def components(weights):
    # The discarded width is explicitly charged in rectangle_error().
    return [(n * (D // 100), w.l) for n, w in weights.items()]


WA = {n: weight(v) for n, v in A.items()}
arcsA = components(WA)
arcsB = components(W)
arc_upper = {n * (D // 100): w.h for n, w in W.items()}
discs = components(C)


@lru_cache(maxsize=300000)
def primitive(a, r):
    if a >= r:
        return r * r * P // (2 * D * D)
    return (a * isqrt(r * r - a * a) * D + r * r * angle(a, r)) // (2 * D * D)


def quadrant(x, y, arcs, ds):
    a, b = abs(x), abs(y)
    if not a or not b:
        return 0
    d = a * a + b * b
    s = 0
    for r, w in arcs:
        if d > r * r:
            s += w * (angle(a, r) + angle(b, r) - P)
    for r, c in ds:
        if d <= r * r:
            f = a * b // D
        else:
            f = primitive(a, r) + primitive(b, r) - r * r * P // (2 * D * D)
        s += c * f
    return -s if x * y < 0 else s


def rect(l, h, b, t, arcs, ds):
    return (
        quadrant(h, t, arcs, ds)
        + quadrant(l, b, arcs, ds)
        - quadrant(l, t, arcs, ds)
        - quadrant(h, b, arcs, ds)
    ) // D


def value(x, y):
    return rect(x - H, x + H, y - H, y + H, arcsB, discs)


def ceil_ratio(a, b):
    return -(-a // b)


def rectangle_error(arcs, areas):
    """Absolute error in units of 1/D, including all four corners."""
    require(D % 10**10 == 0 and all(0 < n <= 200 for n in (*arcs, *areas)))
    require(all(w.l == w.h for w in areas.values()))
    # Machin's identity above gives |P - D*pi/2| < 1. The signed angle
    # primitive is a sum of two angles minus pi/2. Its magnitude before
    # rounding is at most pi/2 < 2 radians. Thus dropping the interval
    # width in a weight w costs at most 2*(w.h-w.l) scaled units.
    angular = 2 * ANGLE_ERR + 1
    # The unsaturated primitive is (a*sqrt(r^2-a^2) + r^2*angle)/2.
    # Here a <= r <= 2 in real units. The square-root floor costs < 1
    # unit before multiplying by a. Charge a further unit for the final
    # division. The saturated quarter disk uses P and one division.
    primitive_err = 1 + ceil_ratio(2 + 4 * ANGLE_ERR, 2)
    quarter_err = 1 + ceil_ratio(4, 2)
    area = max(1, 2 * primitive_err + quarter_err)
    # Split w_lower*f_rounded - w_true*f_true at w_lower*f_true.
    # The integer products are summed exactly until rect's final floor.
    weighted = angular * sum(abs(w.l) for w in arcs.values())
    weighted += area * sum(abs(w.l) for w in areas.values())
    dropped = 2 * sum(w.h - w.l for w in arcs.values())
    return 1 + 4 * dropped + ceil_ratio(4 * weighted, D)


# cut and credit each involve P and one effective floor. The two
# consecutive positive divisions used in cut give the same floor as one
# division by the product. Opposite rounding of the two terms is allowed.
cut_err = 1 + ceil_ratio(sum(A.values()) + bonus, 3 * 10**10)
credit_err = 1 + ceil_ratio(4 * bonus, 3 * 10**10)
COUNT_ERR = rectangle_error(WA, {}) + cut_err + credit_err
SCORE_ERR = rectangle_error(W, C)
require(max(COUNT_ERR, SCORE_ERR) < 100000)  # Regression test only.
print("derived errors in units of 10^-16", "count", COUNT_ERR, "score", SCORE_ERR)
alpha = value(H, H)
beta = value(3 * H, H)
require(alpha > beta + 2 * SCORE_ERR)
print("scores", alpha, beta)
total = 4 * P * sum(list(A.values()) + [bonus]) // 10**10
cut = total // 12
credit = 4 * P * bonus // (3 * 10**10)


def small_count(x, X, y, Y):
    if X - x >= D or Y - y >= D:
        return False
    v = rect(X - H, x + H, Y - H, y + H, arcsA, [])
    if X * X + Y * Y <= D * D:
        v += credit
    return v > cut + COUNT_ERR


def explore(test, stop=32):
    counts = Counter()

    def go(x, X, y, Y, depth):
        counts["visited"] += 1
        counts["depth"] = max(depth, counts["depth"])
        if x < y:
            x = y
        if Y > X:
            Y = X
        if X < x or Y < y or (x + H) ** 2 + (y + H) ** 2 > 5 * D * D:
            counts["outside"] += 1
            return
        if test(x, X, y, Y):
            counts["passed"] += 1
            return
        if depth >= stop:
            print("unresolved", x, X, y, Y, counts)
            raise ArithmeticError("unresolved")
        u = (x + X) // 2
        v = (y + Y) // 2
        for a, b in ((x, u), (u, X)):
            for c, d in ((y, v), (v, Y)):
                go(a, b, c, d, depth + 1)

    go(0, 2 * D, 0, 2 * D, 0)
    print(test.__name__, counts, angle.cache_info(), flush=True)


if __name__ == "__main__":
    explore(small_count)


def span(a, b):
    return (0 if a <= 0 <= b else min(abs(a), abs(b)), max(abs(a), abs(b)))


def edge(x, X, y, Y):
    # Bounds on weighted line integral along z=x, from y-1/2 to y+1/2.
    a, b = span(x, X)
    lo = hi = 0
    for r, w in arcsB:
        if a > r:
            continue
        h = isqrt(r * r - a * a) + 1
        if b >= r:
            if y - H > h:
                continue
            return None
        l = isqrt(r * r - b * b)
        if l == 0:
            return None
        n = int(y - H <= h and Y + H >= l) + int(y - H <= -l and Y + H >= -h)
        m = int(Y - H <= l and y + H >= h) + int(Y - H <= -h and y + H >= -l)
        lo += m * w * D // h
        hi += n * (arc_upper[r] * D // l + 1)
    for r, w in discs:
        if a >= r:
            continue
        h = isqrt(r * r - a * a) + 1
        l = 0 if b >= r else isqrt(r * r - b * b)
        u = max(0, min(l, y + H) - max(-l, Y - H))
        v = max(0, min(h, Y + H) - max(-h, y - H))
        lo += min(w * u, w * v) // D
        hi += max(w * u, w * v) // D + 1
    return I(lo, hi)


def deriv(x, X, y, Y):
    l = edge(x - H, X - H, y, Y)
    h = edge(x + H, X + H, y, Y)
    if l is not None and h is not None:
        return h - l


def enclosed(x, X, y, Y, target):
    if X - x >= D or Y - y >= D:
        return False
    return rect(X - H, x + H, Y - H, y + H, arcsB, discs) > target + 2 * SCORE_ERR


def big_count(x, X, y, Y):
    inside = x * x + y * y <= D * D
    if not inside and x >= 82 * D // 100:
        return True  # Separate boundary calculation.
    if H - L <= x and X <= H + L and H - L <= y and Y <= H + L:
        return True
    target = alpha if inside else beta
    if enclosed(x, X, y, Y, target):
        return True
    gx = deriv(x, X, y, Y)
    if gx is None:
        return False
    gy = deriv(y, Y, x, X)
    if gy is None:
        return False
    u = (x + X) // 2
    v = (y + Y) // 2
    return (value(u, v) - target - 2 * SCORE_ERR) * D > gx.mag() * (X - u) + gy.mag() * (
        Y - v
    )


def boundary():
    count = Counter()

    def go(y, Y, depth):
        count["visited"] += 1
        count["depth"] = max(count["depth"], depth)
        if H - L <= y and Y <= H + L:
            count["local"] += 1
            return
        x = isqrt(5 * D * D - (Y + H) ** 2) - H
        X = isqrt(5 * D * D - (y + H) ** 2) + 1 - H
        if enclosed(x, X, y, Y, beta):
            return
        v = (y + Y) // 2
        u = isqrt(5 * D * D - (v + H) ** 2) - H
        gx = deriv(x, X, y, Y)
        gy = deriv(y, Y, x, X)
        if gx is not None and gy is not None:
            f = gy - gx * (I(y + H, Y + H) / I(x + H, X + H))
            if (value(u, v) - beta - 2 * SCORE_ERR) * D > f.mag() * (Y - v) + gx.mag():
                return
        if depth > 34:
            print("unresolved boundary", v, value(u, v) - beta)
            raise ArithmeticError("unresolved")
        go(y, v, depth + 1)
        go(v, Y, depth + 1)

    go(0, isqrt(5 * D * D // 2) + 1 - H, 0)
    print("boundary", count, flush=True)


if __name__ == "__main__":
    boundary()
    explore(big_count)
    print("Fixed-point numerical cross-check passed.")
