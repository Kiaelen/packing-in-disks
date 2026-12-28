"""Exact algebra and coordinate checks for the common-orientation theorem.
No third-party imports, files, or floating-point operations.
"""
from fractions import Fraction as F


def check(test, name):
    if not test:
        raise ArithmeticError(name)


# Coefficients are in ascending order.
P = [-1024, 4800, -11776, 18129, -9294, 4335, -882, 176]
H = [128, -256, 628, -172, 68]
K = [64, -128, 344, -92, 37]
Q = [-104546703751953125, 132546186938709375, -76104082396454775,
     22572256632327929, -3486301356918576, 225095998407604,
     33966458208, 40144896]


def combine(*terms):
    ans = [0] * max(len(v) for _, v in terms)
    for c, v in terms:
        for i, x in enumerate(v):
            ans[i] += c*x
    return ans


def mul(a, b):
    ans = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            ans[i+j] += x*y
    return ans


def ev(p, x):
    y = 0
    for a in reversed(p):
        y = x*y+a
    return y


def identities():
    # Each difference is a polynomial of degree at most ten.
    for d in range(11):
        k, h, p = ev(K, d), ev(H, d), ev(P, d)
        f = 3*d*d*h*h + (16*d*d+64)*h*k + (16*d*d-128)*k*k
        g = ((7*d*d-32*d+16)*h*h + (-160*d*d+320*d-1600)*h*k
             + (400*d*d-1088*d+3136)*k*k)
        check(f == 432*d**3*p, "first polynomial identity")
        check(g == 144*d*(d-4)*(7*d-4)*p, "second polynomial identity")

    # The squared radius is q = N/D. Verify D^7 Q(N/D) = 0 modulo P.
    s = combine((16, K), (-1, [0]+H))
    t = combine((1, H), (1, [0]+K))
    num = combine((1, mul(s, s)), (16, mul(t, t)))
    den = combine((64, mul(K, K)))
    a, b = [Q[-1]], [1]
    for c in reversed(Q[:-1]):
        b = mul(b, den)
        a = combine((1, mul(a, num)), (c, b))
    for i in range(len(a)-1, 6, -1):
        factor = F(a[i], P[-1])
        for j, u in enumerate(P):
            a[i-7+j] -= factor*u
    check(not any(a), "Q vanishes at the squared radius")

    # An irreducible degree-seven reduction modulo 7.
    # All irreducible factors of X^(7^7)-X over F_7 have degree 1 or 7.
    q = [a % 7 for a in Q]
    check(q[-1] == 1 and all(ev(q, i) % 7 for i in range(7)), "no linear factor")
    a = [0, 1, 0, 0, 0, 0, 0]
    for _ in range(7):
        b = [0]*43
        for i, x in enumerate(a):
            b[7*i] = x
        for i in range(42, 6, -1):
            for j, u in enumerate(q):
                b[i-7+j] -= b[i]*u
        a = [x % 7 for x in b[:7]]
    check(a == [0, 1, 0, 0, 0, 0, 0], "degree seven over the rationals")
    print("PASS three polynomial identities and irreducibility of Q over Q")


class I:
    def __init__(self, l, r=None):
        self.l = F(l)
        self.r = F(l if r is None else r)
        check(self.l <= self.r, "ordered interval")

    def __neg__(self):
        return I(-self.r, -self.l)

    def __add__(self, y):
        y = iv(y)
        return I(self.l+y.l, self.r+y.r)

    __radd__ = __add__

    def __sub__(self, y):
        return self+(-iv(y))

    def __rsub__(self, y):
        return (-self)+y

    def __mul__(self, y):
        y = iv(y)
        t = [a*b for a in (self.l, self.r) for b in (y.l, y.r)]
        return I(min(t), max(t))

    __rmul__ = __mul__

    def inv(self):
        check(self.l > 0 or self.r < 0, "denominator bounded away from zero")
        return I(1/self.r, 1/self.l)

    def __truediv__(self, y):
        return self*iv(y).inv()

    def __rtruediv__(self, y):
        return y*self.inv()


def iv(x):
    return x if isinstance(x, I) else I(x)


def algebra():
    a, b = F(".411"), F(".412")
    J = I(a, b)
    check(ev(P, a) < 0 < ev(P, b), "root existence")
    check(ev([i*P[i] for i in range(1, 8)], J).l > 0, "root uniqueness")
    check(ev(K, J).l > 0, "nonzero denominator")
    for _ in range(190):
        m = (a+b)/2
        if ev(P, m) < 0:
            a = m
        else:
            b = m
    d = I(a, b)
    h = ev(H, d)/ev(K, d)
    t, u = (h+d)/2, (h-d)/2
    s, v, w = 2-d*h/8, 1+d*(h+2)/4, F(3, 2)+(1-d)*(5-h)/6
    q = s*s + t*t
    R0 = "2.2156494032952367916109689041895055712459640714607"
    low = F(R0)
    high = low+F(1, 10**49)
    check(low**2 < q.l <= q.r < high**2 < F("2.235")**2, "enclosing radius")

    # The six outer corners point to the listed coordinate quadrants.
    C = [(s, -t), (s-4, -u), (2-v, -1-t), (-v, -1-u), (3-w, 3-t), (-w, 2-u)]
    sign = [(1, -1), (-1, -1), (1, -1), (-1, -1), (1, 1), (-1, 1)]
    for pair, dirs in zip(C, sign):
        check(all((z*e).l > F(1, 2) for z, e in zip(pair, dirs)), "corner signs")
    # Proportional weights making the linear terms vanish.
    L = (3-w)*(2-u)/(w*(3-t))
    b = s/(4-s)
    num = b*u-L*t
    den = L*(1+t)-(2-v)*(1+u)/v
    check(num.l > 0 and den.l > 0, "positive stress quotient")
    c = num/den
    z = (t+c*(1+t))/(3-t)
    weight = [I(1), b, c, c*(2-v)/v, z, z*(3-w)/w]
    check(all(i.l > F("0.29") for i in weight), "six positive stresses")
    print("PASS unique root of P in (0.411,0.412), six corner signs and positive weights")
    print("PASS", R0, "< R_parallel <", R0[:-1]+"8")
    return (s, t, u, v, w), q


def packing(values, q):
    s, t, u, v, w = values
    half = F(1, 2)
    # L = sqrt(q-(2-t)^2)-1/2 and T = sqrt(q-(w-1)^2)-1/2.
    check(t.r < F(3, 2), "positive I,J height")
    check(w.l > F(3, 2), "negative K horizontal center")
    l2 = q-(2-t)*(2-t)
    m2 = q-(w-1)*(w-1)
    check(F("2.03")**2 < l2.l <= l2.r < F("2.05")**2, "1.53 < L < 1.55")
    check(F("2.06")**2 < m2.l <= m2.r < F("2.07")**2, "1.56 < T < 1.57")
    check((s-half).r < F("1.53") and (5*half-t).r < F("1.56"), "nonempty domain")
    # Coordinate triples are (letter, sign, constant).
    z = [
        (("s", 1, "-0.5"), ("t", -1, "0.5")),
        (("s", 1, "-3.5"), ("u", -1, "0.5")),
        (("v", -1, "1.5"), ("t", -1, "-0.5")),
        (("v", -1, "0.5"), ("u", -1, "-0.5")),
        (("w", -1, "2.5"), ("t", -1, "2.5")),
        (("w", -1, "0.5"), ("u", -1, "1.5")),
        (("s", 1, "-1.5"), ("t", -1, "0.5")),
        (("s", 1, "-2.5"), ("u", -1, "0.5")),
        (("X", 1, "0"), ("t", -1, "1.5")),
        (("Y", 1, "0"), ("t", -1, "1.5")),
        (("w", -1, "1.5"), ("Z", 1, "0"))]
    env = dict(zip("stuvw", values))
    env.update(X=I(s.l-3*half, ".55"), Y=I(s.l-half, "1.55"), Z=I(5*half-t.r, "1.57"))

    def co(x):
        name, factor, constant = x
        return factor*env[name]+F(constant)

    def apart(x, y):
        if x[:2] == y[:2]:
            return abs(F(x[2])-F(y[2])) >= 1
        d = co(y)-co(x)
        return d.l >= 1 or d.r <= -1

    def far(x):
        a = co(x)
        return max(-a.l, a.r)+half

    # Fix y_H independently of the horizontal chain containing H.
    check(q.r < F("2.22")**2, "wall gives |y_H| < 1.72")
    for y in (s+v-3, s+w-3):
        check(-1 < y.l and y.r < 1, "H overlaps D and F horizontally")
    check((-3*half-u).r < F("-1.72") and (5*half-u).l > F("1.72"),
          "H can be neither below D nor above F")
    # I and J have equal height, necessarily at vertical distance <1 from H.
    check((1-t+u).l > -1 and (1-t+u).r < 1, "I,J overlap H vertically")
    check(F("-0.31") < (3*half-w).l and (3*half-w).r < F("-0.30"), "horizontal K bound")
    check(z[8][1] == z[9][1], "I and J may exchange labels")
    # Two rows of components and ordering of the three free coordinates.
    check((s-5*half-1).r < F("-1.55"), "I,J must lie right of H")
    check(((3*half-w) - (s-3*half)).l > -1
          and ((3*half-w) - (s-3*half)).r < 1, "K,G overlap horizontally")
    check((half-t-1).r < F("-1.57"), "K lies at least one unit above G")
    check(apart(z[9][0], z[10][0]), "J,K are separated horizontally")
    check((env["X"] - (3*half-w)).l > -1
          and (env["X"] - (3*half-w)).r < 1, "I,K overlap horizontally")
    # At the domain boundary the following differences can vanish exactly.
    domain_pairs = {(8, 7), (9, 8), (10, 8)}
    pairs = 0
    for i, p in enumerate(z):
        for j, r in enumerate(z[:i]):
            if (i, j) not in domain_pairs:
                check(any(apart(x, y) for x, y in zip(p, r)), ("pair", i, j))
            pairs += 1
        if i in (6, 7):
            check(sum(far(x)**2 for x in p) < q.l, ("wall", i))
    check(pairs == 55, "pair count")
    print("PASS forced height of H, domain bounds, G and H walls, 52 pair checks plus three domain inequalities")


if __name__ == "__main__":
    identities()
    packing(*algebra())
