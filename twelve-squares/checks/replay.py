"""Directed-interval replay of the square estimates at scale 10^20.

The published tight weight bounds are separate Lean lemmas. This program
recomputes its own enclosures and uses only those in the covering proof.
It imports no data from the search, the Lean proof, or the quadtree check.
"""

from math import isqrt
from functools import lru_cache

S = 10**20


def check(cond):
    if not cond:
        raise ValueError("invalid enclosure or failed test")


class R:
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        self.a = a
        self.b = a if b is None else b
        check(self.a <= self.b)

    def __neg__(x):
        return R(-x.b, -x.a)

    def __add__(x, y):
        return R(x.a + y.a, x.b + y.b)

    def __sub__(x, y):
        return R(x.a - y.b, x.b - y.a)

    def __mul__(x, y):
        a, b, c, d = x.a * y.a, x.a * y.b, x.b * y.a, x.b * y.b
        return R(min(a, b, c, d) // S, -(-max(a, b, c, d) // S))

    def __truediv__(x, y):
        check(y.a > 0)
        a = x.a * S
        b = x.b * S
        return R(min(a // y.a, a // y.b), -min(-b // y.a, -b // y.b))

    def sqrt(x):
        return R(isqrt(S * x.a), isqrt(S * x.b) + 1)

    def norm(x):
        return max(abs(x.a), abs(x.b))

    def near(x):
        return max(x.a, -x.b, 0)

    def sq(x):
        return R(x.near() ** 2 // S, -(-x.norm() ** 2 // S))

    def __repr__(x):
        return "[%d,%d]/10^20" % (x.a, x.b)


Z = R(0)
U = R(S)
H = R(S // 2)
two = R(2 * S)


def pct(n):
    return R(n * (S // 100))


def val(n):
    return R(n * (S // 10**10))


def hull(u, v):
    return R(min(u.a, v.a), max(u.b, v.b))


def rt(r, x):
    return (r.sq() - x.sq()).sqrt()


# asin(x/r) = 4 atan(tan(theta/4)). The alternating series is
# enclosed between its partial sums with 26 and 27 terms.
@lru_cache(maxsize=350000)
def theta(x, r):
    if x < 0:
        return -theta(-x, r)
    if x == 0:
        return Z
    if x > r:
        return theta(r, r)
    t = R(x) / (R(r) + rt(R(r), R(x)))
    z = t / (U + (U + t.sq()).sqrt())
    check(z.b < S // 2)
    # Fixed-point alternating series using positive powers.
    a, b = z.a, z.b
    lo, hi = a, b
    l, h = a * a, b * b
    for j in range(1, 27):
        a = a * l // (S * S)
        b = -(-b * h // (S * S))
        d = 2 * j + 1
        if j % 2:
            lo += -b // d
            hi -= a // d
        else:
            if j < 26:
                lo += a // d
            hi -= -b // d
    return R(4 * lo, 4 * hi)


quarter = theta(S, S)
turn = R(4 * S) * quarter

# All angular weights, followed by the signed coefficients of disks.
first = [
    (pct(i), val(w))
    for i, w in zip(
        (20, 44, 54, 56, 123, 128, 136, 140, 144, 149, 154, 160, 166),
        (
            2955235135,
            622377870,
            11086314513,
            542913401,
            11727426578,
            21615044889,
            7723453843,
            13129167069,
            7285467437,
            4865329067,
            16952833841,
            2769430190,
            3204398918,
        ),
    )
]
extra = val(14668361034)
required = (sum((w for r, w in first), extra) * turn) / R(12 * S)
allowance = extra * turn / R(3 * S)
rings = [
    (pct(i), val(w))
    for i, w in zip(
        (58, 70, 124, 125, 128, 132),
        (361436280, 163219433, 1244173606, 66099880, 269370551, 349325112),
    )
]
layers = [
    (pct(i), val(w))
    for i, w in zip(
        (18, 95, 97, 98, 99, 105, 110, 112, 113, 114),
        (
            3738938098,
            76935855,
            191269751,
            -239953142,
            32624977,
            -265679889,
            300520443,
            -144343689,
            -8279523065,
            13368422375,
        ),
    )
]
for j in range(len(layers)):
    check(sum(w.a for _, w in layers[j:]) >= 0)


# Signed integral from the origin to (a,b). The part beyond the two
# perpendicular cuts has measure zero when the corner is outside.
@lru_cache(maxsize=300000)
def part(a, r):
    if a >= r:
        return R(r).sq() * quarter * H
    return (R(a) * rt(R(r), R(a)) + R(r).sq() * theta(a, r)) * H


def corner(a, b, case):
    if a == 0 or b == 0:
        return Z
    i, j = abs(a), abs(b)
    d = i * i + j * j
    ans = Z
    for r, w in (first if case == 1 else rings):
        k = r.a
        if d > k * k:
            ans = ans + w * (theta(i, k) + theta(j, k) - quarter)
    if case == 2:
        for r, w in layers:
            k = r.a
            area = R(i) * R(j) if d <= k * k else part(i, k) + part(j, k) - part(k, k)
            ans = ans + w * area
    return ans if a * b > 0 else -ans


def integral(x, y, case):
    if x.b - x.a >= S or y.b - y.a >= S:
        return Z  # the common rectangle has empty interior
    return (
        corner(x.b - H.a, y.b - H.a, case)
        + corner(x.a + H.a, y.a + H.a, case)
        - corner(x.b - H.a, y.a + H.a, case)
        - corner(x.a + H.a, y.b - H.a, case)
    )


# Return first-x, second-xx and mixed derivatives of one signed primitive.
# For the local tests the whole box must stay strictly on one branch.
def differential(a, b, r, area, local):
    d = a.sq() + b.sq()
    if d.b < r.sq().a:
        return (b, Z, U) if area else (Z, Z, Z)
    if a.near() > r.b:
        return (Z, Z, Z)
    if local:
        check(d.a > r.sq().b and a.norm() < r.a and b.near() > 0)
    if area:
        l = isqrt(max(0, r.a * r.a - a.norm() ** 2))
        h = isqrt(max(0, r.a * r.a - a.near() ** 2)) + 1

        # Integral from 0 to b on the line at a, clipped to [-height,height].
        def clip(t, m):
            return max(-m, min(m, t))

        dx = R(min(clip(b.a, l), clip(b.a, h)), max(clip(b.b, l), clip(b.b, h)))
        if not local:
            return dx, Z, Z
        dd = -a / R(l, h)
    else:
        if a.norm() >= r.a:
            return None
        h = rt(r, a)
        if h.a <= 0:
            return None
        dx = U / h
        if b.a <= 0:
            dx = hull(dx, -dx) if b.b >= 0 else -dx
        if d.a <= r.sq().b:
            dx = hull(dx, Z)
        if not local:
            return dx, Z, Z
        dd = a / (h * h * h)
    return dx, dd if b.a > 0 else -dd, Z


def diff(x, y, local=False, terms=None):
    if terms is None:
        terms = [(r, w, False) for r, w in rings] + [(r, w, True) for r, w in layers]
    g = j = k = Z
    for a, f in ((x + H, U), (x - H, -U)):
        for b, e in ((y + H, U), (y - H, -U)):
            for r, w, area in terms:
                z = differential(a, b, r, area, local)
                if z is None:
                    return None
                c = w if f.a == e.a else -w
                g = g + c * z[0]
                if local:
                    j = j + c * z[1]
                    k = k + c * z[2]
    return g, j, k


def slope(x, y, terms=None):
    return diff(y, x, True, terms)[0] - diff(x, y, True, terms)[0] * ((y + H) / (x + H))


T = U + H
r127 = [(pct(127), U, False)]
b127 = slope(T, H) / (-slope(T, H, r127))
rings.append((pct(127), b127))
r57 = [(pct(57), U, False)]
check(T.a - H.a > pct(57).b)  # the whole square misses this circle
b57 = diff(H, H, True)[0] / (-diff(H, H, True, r57)[0])
rings.append((pct(57), b57))
check(all(w.a > 0 for r, w in rings + first))
print("fixed-point weights at scale 10^20: b_0.57", b57, "b_1.27", b127)
alpha = integral(H, H, 2)
beta = integral(T, H, 2)
check(alpha.a > beta.b)
# Verify the strict score enclosures printed in Section 3.2.
check(89245369564079 * 10**6 < alpha.a <= alpha.b < 89245369564081 * 10**6)
check(33917131560308 * 10**6 < beta.a <= beta.b < 33917131560309 * 10**6)
print("reference scores", alpha, beta, flush=True)


def split(x):
    m = (x.a + x.b) // 2
    check(x.a < m < x.b)
    return (R(x.a, m), R(m, x.b))


def bound(y):
    return rt(R(5 * S).sqrt(), y + H) - H


def convex(x, y, inner):
    a, b, c = diff(x, y, True)
    d, e, f = diff(y, x, True)
    if inner:
        return b.a > c.norm() and e.a > f.norm()
    t = -(y + H) / (x + H)
    q = -(U + t.sq()) / (x + H)
    return (b * t.sq() + two * c * t + e + a * q).a > 0


delta = S // 160
hood = R(H.a - delta, H.a + delta)


def check_local(y):
    if convex(bound(y), y, False):
        return 1
    return sum(check_local(v) for v in split(y))


def inner_cells(x, y):
    if convex(x, y, True):
        return 1
    return sum(inner_cells(i, j) for i in split(x) for j in split(y))


print("inner convexity boxes", inner_cells(hood, hood))
print("outer convexity intervals", check_local(hood), flush=True)


def mid(x):
    return R((x.a + x.b) // 2)


def local(x):
    return hood.a <= x.a and x.b <= hood.b


@lru_cache(maxsize=None)
def test_curve(low, high):
    y = R(low, high)
    if local(y):
        return True
    x = bound(y)
    if integral(x, y, 2).a > beta.b:
        return True
    u = diff(x, y)
    v = diff(y, x)
    if u is None or v is None:
        return False
    z = mid(y)
    return (
        integral(bound(z), z, 2) + (v[0] - u[0] * ((y + H) / (x + H))) * (y - z)
    ).a > beta.b


def test(x, y, case):
    if x.b < y.a or (x.a + H.a) ** 2 + (y.a + H.a) ** 2 > 5 * S * S:
        return True
    if case == 1:
        s = integral(x, y, 1)
        if x.b * x.b + y.b * y.b <= S * S:
            s = s + allowance
        return s.a > required.b
    inner = x.a * x.a + y.a * y.a <= S * S
    if inner and local(x) and local(y):
        return True
    # For a square entirely to the right of all radial supports at
    # its far edge, moving farther out can only decrease the score.
    if not inner and x.a >= pct(90).a:
        return test_curve(y.a, y.b)
    threshold = alpha if inner else beta
    if integral(x, y, 2).a > threshold.b:
        return True
    a = diff(x, y)
    b = diff(y, x)
    if a is None or b is None:
        return False
    m, n = mid(x), mid(y)
    return (integral(m, n, 2) + a[0] * (x - m) + b[0] * (y - n)).a > threshold.b


def cover(case):
    # Non-dyadic initial box and longest-side bisection.
    q = [(R(0, pct(168).b), R(0, pct(109).b), 0)]
    count = depth = 0
    while q:
        x, y, d = q.pop()
        count += 1
        depth = max(depth, d)
        if test(x, y, case):
            continue
        check(d < 62)
        if case == 2 and x.a >= pct(90).a and x.a * x.a + y.a * y.a > S * S:
            q.extend((x, v, d + 1) for v in split(y))
        elif x.b - x.a > y.b - y.a:
            q.extend((u, y, d + 1) for u in split(x))
        else:
            q.extend((x, v, d + 1) for v in split(y))
    print("case", case, "nodes", count, "depth", depth, flush=True)


check(
    (pct(168).a + H.a) ** 2 + H.a**2 > 5 * S * S
    and 2 * (pct(109).a + H.a) ** 2 > 5 * S * S
)
if __name__ == "__main__":
    cover(1)
    cover(2)
    print("Directed-interval replay passed.")
