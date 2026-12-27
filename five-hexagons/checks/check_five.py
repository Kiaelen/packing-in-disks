"""Recheck rational estimates and all 17 polynomial certificates for five hexagons.

Run with Python 3.9 or later. Only the standard library is used. This checker
does not import the Lean project, source generators or precomputed coefficients.
It recovers each polynomial in the degree-six Bernstein basis by rational
interpolation. The geometric reductions and exact trigonometric identities
are justified in the manuscript and Lean.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, isqrt
from sys import argv


def require(condition, context):
    if not condition:
        raise AssertionError(context)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    @staticmethod
    def box(x):
        return x if isinstance(x, Interval) else Interval(Q(x), Q(x))

    def __add__(self, other):
        r = self.box(other)
        return Interval(self.lo + r.lo, self.hi + r.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.box(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        r = self.box(other)
        products = [a*b for a in (self.lo, self.hi) for b in (r.lo, r.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        require(self.lo > 0, "reciprocal requires a positive interval")
        return Interval(1/self.hi, 1/self.lo)

    def sqrt(self):
        require(self.lo >= 0, "sqrt requires a nonnegative interval")
        scale = 10**16

        def lower(x):
            return isqrt((x.numerator*scale**2)//x.denominator)

        return Interval(Q(lower(self.lo), scale), Q(1+lower(self.hi), scale))

    def inside(self, lower, upper):
        require(Q(lower) < self.lo <= self.hi < Q(upper), (lower, self, upper))


def check_constants():
    root5 = Interval.box(5).sqrt()
    h = Interval.box(3).sqrt() * Q(1, 2)
    c36 = (1+root5) * Q(1, 4)
    s36 = (1-c36*c36).sqrt()
    c72, s72 = (root5-1) * Q(1, 4), 2*c36*s36
    c48, s48 = h*s72-c72*Q(1, 2), h*c72+s72*Q(1, 2)
    c12, s12 = h*s72+c72*Q(1, 2), s72*Q(1, 2)-h*c72
    d = h+c36*(2*s36).reciprocal()
    radius = ((d+h)*(d+h)+Q(1, 4)).sqrt()
    q = h-d*Q(1, 2)
    c = h*(d-h)+Q(1, 4)
    m = Q("1.06")
    for interval, lo, hi in (
        (h, ".866", ".8661"), (d, "1.5542", "1.5543"),
        (radius, "2.471", "2.472"), (q, ".0889", ".089"),
        (c, ".8459", ".8461"), (c48, ".6691", ".6692"),
        (s48, ".7431", ".7432"), (c12, ".9781", ".9782"),
        (s12, ".2079", ".208"),
    ):
        interval.inside(lo, hi)
    require((q*c48+m*s48).lo >= Q(".847"), "J")
    require((m*c48-q*s48).hi <= Q(".6434"), "N")
    require((q*c12-m*s12).lo >= Q("-.1336"), "U")
    require((q*s12+m*c12).lo >= Q("1.0551"), "V")
    require((h*d+Q(1, 2)).lo >= Q("1.845"), "hD+1/2")
    require((d-h).hi <= Q(".6883"), "D-h")
    require((2*(d+h)).hi <= Q("4.842"), "2(D+h)")

    # The four successive lower bounds on D-x.
    a, b, c, e = map(Q, (".2065", ".215", ".018", ".01"))
    k = Q("4.842")
    require(k*a <= 1 and k*b <= 1+a*a and k*c <= 2*a*b
            and k*e <= b*b+2*a*c, "gap polynomial")

    def cosine(t):
        t = Q(t)
        return (1-t*t)/(1+t*t)

    require(cosine(".26752") > Q(".8661"), "f <= 30 degrees")
    require(cosine(".112") < Q(".9781"), "f <= 12 degrees")
    require(cosine(".103") > Q(".9782"), "f >= 12 degrees")
    print("Exact rational enclosures and auxiliary inequalities verified.")


def slacks(y, branch):
    """Lower bounds on w times the difference between envelope and support."""
    r = Q(".454")*y if branch == 1 else Q(".032")+Q(".32")*y
    p, k, w, j = 1-r*r, 2*r, 1+r*r, 2*r*r
    z = Q(".2065")*y+Q(".215")*y**2+Q(".018")*y**3+Q(".01")*y**4
    h0, h1 = Q(".866"), Q(".8661")
    q0, q1 = Q(".0889"), Q(".089")
    c0, c1 = Q(".8459"), Q(".8461")
    u0, u1 = Q(".6691"), Q(".6692")
    v0, v1 = Q(".7431"), Q(".7432")
    pos = q0*j+c0*k+z*(u0*p-v1*k)-y*(v1*p+u1*k)
    return {
        "0": Q(".847")*p-Q(".6434")*k-(Q(".6883")-z)*w,
        "-L": (z/2+h0*y)*w+q0*j-Q("1.06")*k,
        "f-L": -q1*j-c1*k+z*(p/2+h0*k)+y*(h0*p-k/2),
        "f-P": q0*j-c1*k+z*(u0*p+v0*k)+y*(v0*p-u1*k),
        "f+P,a": pos,
        "f+P,b": pos+Q(".9781")*k-Q(".208")*p,
        "f+L": -q1*j+Q("1.845")*k-y*(h1*p+k/2),
        "L,a": q0*j+c0*k+(z/2-h1*y)*w,
        "L,b": -Q(".1336")*p+Q("1.0551")*k+q0*w+(z/2-h1*y)*w,
    }


def basis(t):
    return [comb(6, i)*t**i*(1-t)**(6-i) for i in range(7)]


def coefficients(fn):
    # Evaluate at 7 distinct rational points, then apply exact elimination.
    grid = [Q(j, 6) for j in range(7)]
    mat = [basis(t)+[fn(t)] for t in grid]
    for j in range(7):
        row = next(i for i in range(j, 7) if mat[i][j] != 0)
        mat[j], mat[row] = mat[row], mat[j]
        mat[j] = [x/mat[j][j] for x in mat[j]]
        for i in range(7):
            if i != j:
                mat[i] = [x-mat[i][j]*z for x, z in zip(mat[i], mat[j])]
    result = [row[-1] for row in mat]
    for t in (Q(1, 13), Q(7, 13)):
        require(sum(v*a for v, a in zip(basis(t), result)) == fn(t),
                "interpolation cross-check")
    return result


def domains():
    for key in slacks(Q(0), 1):
        yield key, 1, Q(".225") if key.endswith(",b") else Q(0), Q(".25")
        if not key.endswith(",a"):
            if key == "L,b":
                yield key, 2, Q(".25"), Q(".5")
                yield key, 2, Q(".5"), Q(".736")
            else:
                yield key, 2, Q(".25"), Q(".736")


def verify():
    check_constants()
    count = 0
    for key, branch, a, b in domains():
        def fn(t):
            y = a+(b-a)*t
            return slacks(y, branch)[key]-y/10000

        beta = coefficients(fn)
        require(min(beta) >= 0, (key, branch, a, b, beta))
        skip = 1 if beta[0] == 0 else 0
        entry = str((10**5 * min(beta[skip:])) // 1) + "*" * skip
        print(f"{key:6} branch {branch} [{a}, {b}] min = {min(beta)} table = {entry}")
        if "--all" in argv:
            print("  " + ", ".join(map(str, beta)))
        count += 1
    require(count == 17, "incorrect domain count")
    print("All 17 Bernstein lower bounds verified exactly.")


if __name__ == "__main__":
    verify()

