"""Independent algebra checks for the three rational packing checkers.

This audit calls each checker only to read its proposed inequalities and
input data. Geometric implications are proved directly on boundary data,
without reconstructing its chord, tangent, McCormick, or wall formulas.
"""
import sys
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tilt_a
import side
import fringe

R = F(1107, 500)
H = F(1, 2)
S = (-1, 1)
CORNERS = tuple(product((-H, H), repeat=2))
Z = F(0)
INF = 100


def check(b, message):
    if not b:
        raise ArithmeticError(message)


def prod(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def inner(x, y):
    return sum(v*w for v, w in zip(x, y))


def pair_sum(x, y):
    return tuple(t+v for t, v in zip(x, y))


def atan(x):
    # x is nonnegative. Use 40 terms with the alternating-series error.
    check(0 <= x <= H, "atan interval")
    v = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(40))
    return v, v+x**81/81


# pi/4 = atan(1/2) + atan(1/3), by the tangent addition law.
P, Q = [4*(x+y) for x, y in zip(atan(H), atan(F(1, 3)))]


def header_rows(file):
    txt = (HERE/(file+".hpp")).read_text(encoding="utf8")
    p = txt.index("window[")
    d = txt[p:txt.index("};", p)]
    return [tuple(map(int, re.findall("-?[0-9]+", r))) for r in re.findall(r"\{([^{}]+)\}", d)]


def quadratic(a, b, c, lo, hi):
    def evaluate(t):
        return (a*t+b)*t+c
    val = min(evaluate(lo), evaluate(hi))
    if a > 0 and lo <= -b/(2*a) <= hi:
        val = min(val, c-b*b/(4*a))
    return val


def vector(row, site):
    return tuple(row.a.get(site*3-3+q, Z) for q in range(3))


def only(row, *sites):
    check(all(isinstance(v, (int, F)) and (v == 0 or k//3+1 in sites)
              for k, v in row.a.items()), "unaccounted variable")
    check(isinstance(row.c, (int, F)), "nonrational constant")


class Audit:
    def __init__(self, name, module, k, alt):
        self.name, self.a, self.k, self.alt = name, module, k, alt
        self.window = name == "side"
        if name != "tilt":
            module.configure(k if self.window else alt)
        self.tilt = not self.window
        check(module.R == R, "radius")
        self.x, self.y, self.t, self.u = {}, {}, {}, {}
        self.err = []
        self.vertex = {}
        self.guard_margin = F(100)
        self.header()
        self.check_pairs()
        self.seen = set()
        self.checked = 0
        self.duals = 0
        self.minimum = INF
        self.flat = list(module.FLATS)
        if alt:
            j = self.flat.index((10, 6, -2))
            self.flat[j] = (10, 6, 1)
        self.regular = list(module.common())
        self.wall(self.regular[:90])
        self.opposite = {9+i: e for i, e in enumerate(module.TILTS)}
        self.check_common()

    def header(self):
        a = self.a
        data = header_rows(self.name)
        check(len(data) == (36 if self.window else 12), "header length")
        if self.name == "tilt":
            b, g = F(-1985325, 10**7), F(-2432664, 10**7)
        elif self.name == "fringe":
            b, g = F(-205, 1000), F(-255, 1000)
        else:
            p, q = ((-218, -260), (-257, -277), (-289, -293))[self.k]
            b, g = F(p, 1000), F(q, 1000)
        turns = (0, 0, -1, int(self.tilt), 2, 1, -1, -2, 1, -1, 2, 2)
        for i in range(1, 12):
            degrees = 180+90*turns[i]
            t = b if i in (5, 8) or (i == 3 and self.tilt) else g if i in (4, 11) else Z
            # Square of 1+it, normalized by its norm squared.
            x, y = prod((1, t), (1, t))
            self.u[i] = (x/(1+t*t), y/(1+t*t))
            check(self.u[i] == a.U[i], "axis mismatch")
            check(prod(self.u[i], (0, 1)) == a.V[i], "axis chirality")
            x, y = [F(c, 100000) for c in a.XY[i]]
            h, v, d = a.LIMIT[3*i-3:3*i]
            self.x[i], self.y[i], self.t[i] = x, y, d
            self.err.extend([h, v, d])
            self.vertex[i] = [(x+s*h, y+z*v) for s, z in product(S, repeat=2)]
            row = data[12*self.k+i]
            if self.name == "tilt":
                X, Y, A, dX, dY, dA = row
                written = [F(r, 10**6) for r in (X-dX, X+dX, Y-dY, Y+dY, A-dA, A+dA)]
            else:
                written = [F(r, 1000) for r in row]
            rot = ((1, 0), (0, -1), (-1, 0), (0, 1))[turns[i] % 4]
            xs, ys = zip(*(prod(rot, p) for p in self.vertex[i]))
            check(written[:4] == [min(xs), max(xs), min(ys), max(ys)], "header box")
            p, q = atan(-t)
            half = 180*atan(d)[0]/Q
            check(written[4] >= degrees-360*p/Q-half, "left angle rounding")
            check(written[5] <= degrees-360*q/P+half, "right angle rounding")
            check(written[4] <= written[5], "nonempty angles")
            if i == 7:
                check(d == written[4] == written[5] == 0, "gauge")

    def axis(self, i, code):
        return prod(self.u[i], {1:(1,0), 2:(0,1), -1:(-1,0), -2:(0,-1)}[code])

    def local(self, n, i):
        x, y = self.u[i]
        return prod(n, (x, -y))

    def projected(self, n, i, j, c=(0, 0)):
        # Rotate the measurement axis by -phi, not the target points.
        e = self.t[i]+self.t[j]
        lo, hi = INF, -INF
        for co, si in product((1-e*e/2, 1), (-e, e)):
            p = self.local(prod(n, (co, -si)), j)
            z = [inner(p, pair_sum(q, c)) for q in self.vertex[j]]
            lo, hi = min(lo, min(z)), max(hi, max(z))
        return lo, hi

    def mark(self, val):
        check(val > 0, "geometric margin")
        self.guard_margin = min(self.guard_margin, val)

    def check_pairs(self):
        for i, j, code in self.a.FLATS:
            check(self.u[i] == self.u[j], "mismatched reference frames")
            n = self.axis(i, code)
            # Independently exclude each forbidden directed normal using
            # max axis projection < 1 on both possible square normals.
            directions = [prod(n, (-1, 0)), prod(n, (0, -1))]
            if self.window or (i, j) != (10, 6):
                directions.append(prod(n, (0, 1)))
            for e in directions:
                p, q = self.local(e, i), self.local(e, j)
                a = self.projected(e, i, j)[1]-min(inner(p, v) for v in self.vertex[i])
                b = max(inner(q, v) for v in self.vertex[j])-self.projected(e, j, i)[0]
                self.mark(1-max(a, b))
        for i, j, code, r, s in self.a.TILTS:
            n = self.axis(i, code)
            c = (r*H, s*H)
            for e in (n, prod(n, (0, 1)), prod(n, (0, -1))):
                p = self.local(e, i)
                upper = max(inner(p, v) for v in self.vertex[i])
                if self.name == "tilt" and i == 10 and p == (-1, 0):
                    y = max(z[1] for z in self.vertex[i])
                    check(y < 0 and (F(156, 100)+H)**2+(H-y)**2 > R*R, "wall shortcut")
                    upper = F(156, 100)
                self.mark(self.projected(e, i, j, c)[0]-upper+H)

    def wall(self, rows):
        for r in rows:
            ids = {k//3+1 for k, val in r.a.items() if val}
            check(len(ids) == 1, "wall arity")
            i = ids.pop()
            only(r, i)
            x, y, t = vector(r, i)
            check(t == 0, "wall angle")
            # A row must be nonnegative over at least one entire corner disk.
            # Minimize its affine form exactly over that disk.
            best = r.c-x*self.x[i]-y*self.y[i]+H*(abs(x)+abs(y))
            check(best >= 0 and best*best >= R*R*(x*x+y*y), "invalid disk support")
            self.checked += 1

    def diff_bounds(self, rows, i, j, l, u):
        for r, sign, b in zip(rows, (1, -1), (-l, u)):
            only(r, i, j)
            check(r.c == b and vector(r, i) == (0,0,-sign) and
                  vector(r, j) == (0,0,sign), "invalid interval restriction")

    def flat_row(self, row, triple, l, u):
        i, j, code = triple
        n = self.local(self.axis(i, code), i)
        m = prod(n, (0, 1))
        only(row, i, j)
        a, b, t = vector(row, i)
        e, f, v = vector(row, j)
        check((e, f) == n and (a, b) == (-e, -f) and t+v == 0, "flat coefficients")
        X = lambda r: n[0]*self.x[r]+n[1]*self.y[r]
        # The proposed lower bound on X_j-X_i-1 is slope*d+intercept.
        slope, intercept = -v, X(j)-X(i)-1-row.c
        T = max(self.t[i], self.t[j])
        h0 = 1-T*T/2 if 7 in (i, j) else 1/(1+T*T)
        g1 = T/2 if 7 in (i, j) else T
        # Enclose both separating-axis formulas on all endpoints. Their
        # difference from the proposed bound is multiaffine on each sign
        # of d, over either target box and h=1/(h_i h_j), g=|tan(phi/2)|.
        for r in (i, j):
            for q in self.vertex[r]:
                P = inner(m, q)
                B = -H+(-1 if r == i else 1)*inner(n, q)
                for d in set((l, u, min(u, max(l, 0)))):
                    val = d*P+abs(d)*(H+min(0, B*g1))
                    check(min(val, h0*val) >= slope*d+intercept, "flat relaxation")
        self.checked += 1

    def tilt_row(self, row, edge, l, u):
        i, j, code, r, s = edge
        n = self.axis(i, code)
        p, q = self.local(n, i), self.local(n, j)
        m = prod(q, (0, 1))
        only(row, i, j)
        a, b, t = vector(row, i)
        x, y, v = vector(row, j)
        check((a,b) == (-p[0],-p[1]) and t+v == 0, "tilted coefficients")
        T = max(self.t[i], self.t[j])
        K = (1-T*T)**2/2, H/(1-T*T)
        # Compare the exact corner projection with the proposed row on
        # each target vertex. After bounding sin(phi)/d and (1-cos(phi))/d^2
        # independently this leaves an EXACT quadratic minimum in d.
        for w in self.vertex[j]:
            C = pair_sum(w, (H*r,H*s))
            X, P = inner(q, C), inner(m, C)
            base = X-inner(p, (self.x[i],self.y[i]))-H
            constant = row.c+x*(w[0]-self.x[j])+y*(w[1]-self.y[j])-base
            for h in (1-T*T, F(1)):
                lower = quadratic(min(k*X for k in K), h*P+v, constant, l, u)
                check(lower >= 0, "tilted relaxation")
        self.checked += 1

    def check_common(self):
        at = 90
        for k, triple in enumerate(self.flat):
            if k == 6 and self.name == "tilt":
                continue
            i, j = triple[:2]
            e = self.t[i]+self.t[j]
            # Group rows using the sign pattern of their center coefficients.
            start = at
            while at < len(self.regular):
                sites = {t//3+1 for t, v in self.regular[at].a.items() if v}
                if sites != {i,j}:
                    break
                self.flat_row(self.regular[at], triple, -e, e)
                at += 1
            check(at > start, "missing common row")
        check(at == len(self.regular), "unverified common row")

    def block(self, k, l, u):
        rows = self.a.section(k, self.alt if not self.window else self.k, l, u)
        key = k,l,u
        if key not in self.seen:
            self.seen.add(key)
            e = self.flat[6] if k == 6 else self.opposite[k]
            self.diff_bounds(rows[:2], e[0], e[1], l, u)
            for row in rows[2:]:
                if k == 6:
                    self.flat_row(row, e, l, u)
                else:
                    self.tilt_row(row, e, l, u)
        return rows

    def farkas(self, lines):
        keys = list(self.opposite)
        if self.name == "tilt":
            keys.insert(0, 6)
        base = []
        for k in keys:
            i,j = self.flat[6][:2] if k == 6 else self.opposite[k][:2]
            e = self.t[i]+self.t[j]
            base.append((-e,e))
        pending = [base]
        while pending:
            box = pending.pop()
            f = next(lines).split()
            if f[0] == "S":
                j = keys.index(int(f[1]))
                l, u = box[j]
                v = (l+u)/2
                pending.append(box[:j]+[(v,u)]+box[j+1:])
                pending.append(box[:j]+[(l,v)]+box[j+1:])
                continue
            check(f[0] == "F" and len(f)>1 and len(f)%2 == 1, "leaf syntax")
            rows = self.regular.copy()
            for edge, (l, u) in zip(keys, box):
                rows.extend(self.block(edge, l, u))
            values = [int(x) for x in f[1:]]
            weighted = [(rows[k], m) for k, m in zip(values[::2], values[1::2])]
            check(min(values[::2]) >= 0 and min(values[1::2]) > 0, "weight sign")
            # Sum rows using a common integer denominator in all variables.
            den = lcm(*(q.denominator for r,_ in weighted for q in [r.c,*r.a.values()]))
            coeff = [0]*34
            for r, w in weighted:
                for t, q in [(33, r.c),*r.a.items()]:
                    coeff[t] += q.numerator*(den//q.denominator)*w
            upper = coeff[33]+sum(abs(x)*e for x, e in zip(coeff[:33], self.err))
            check(upper < 0, "nonnegative upper bound")
            self.minimum = min(self.minimum, -upper/(den*sum(values[1::2])))
            self.duals += 1


def main():
    count = [0, 0]
    for name, a in (("tilt", tilt_a), ("side", side), ("fringe", fringe)):
        file = "tilt_a" if name == "tilt" else name
        lines = iter((HERE/(file+".cert")).read_text().splitlines())
        for k, alt in ([(i,False) for i in range(3)] if name == "side" else [(0,False),(0,True)]):
            b = Audit(name, a, k, alt)
            b.farkas(lines)
            print("PASS", name, k, int(alt), "rows", b.checked, "duals", b.duals,
                  "guard margin", float(b.guard_margin), "dual margin",float(b.minimum))
            count[0] += b.checked
            count[1] += b.duals
        check(next(lines,None) is None, "trailing proof data")
    print("PASS independently bounded inequalities and exact signed sums", count)


if __name__ == "__main__":
    main()
