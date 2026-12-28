"""Check the tilted eight-site certificate with the algebra of side_extended_audit."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import fringe_ring as module
from side_extended_audit import Audit, R, P, Q, Z, S, check, header_rows, atan, prod, vector


class RingAudit(Audit):
    def __init__(self):
        self.name, self.a, self.k = "fringe_ring", module, 0
        self.window, self.tilt = True, True
        module.configure()
        check(module.R == R, "radius")
        self.x, self.y, self.t, self.u = {}, {}, {}, {}
        self.err, self.vertex = [], {}
        self.guard_margin = F(100)
        self.checked = 0
        self.header()
        self.check_pairs()
        self.look = {frozenset(e[:2]):e for e in module.FLATS+module.TILTS}
        check(len(self.look)==8, "cycle edge count")
        check(all(not {6,8,9}.intersection(pair) for pair in self.look), "unused contacts")
        self.wall(module.common()[:72])
        self.seen = set()

    def header(self):
        a = self.a
        data = header_rows(self.name)
        check(len(data)==12, "header length")
        p0, q0 = (-202,-255)
        b, g = F(p0,1000), F(q0,1000)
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
            if i in (6,8,9):
                check(row == (0,)*6 and h==v==d==0,"ignored coordinates")
                continue
            written = [F(r,1000) for r in row]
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

    def leaf(self, box, line):
        self.data = module.rows(box)
        for r in self.data:
            key = frozenset(k//3+1 for k,v in r.a.items() if v)
            check(not key.intersection((6,8,9)), "omitted variable")
            if len(key)==1:
                check(r in module.common()[:72], "unverified unary inequality")
                continue
            e = self.look[key]
            i, j = e[:2]
            if len(e)==3:
                l, u = -self.t[i]-self.t[j], self.t[i]+self.t[j]
            else:
                l, u = box[module.TILTS.index(e)]
            if (r,l,u) in self.seen:
                continue
            self.seen.add((r,l,u))
            a,b,p = vector(r,i)
            c,d,q = vector(r,j)
            if a==b==c==d==0:
                check(p+q==0 and r.c+min(q*l,q*u)>=0,"invalid angle restriction")
            elif len(e)==3:
                self.flat_row(r,e,l,u)
            else:
                self.tilt_row(r,e,l,u)
        return self.verify(line)


def main():
    a=RingAudit()
    stack=[[(-a.t[i]-a.t[j],a.t[i]+a.t[j]) for i,j,*_ in module.TILTS]]
    answers=[]
    for line in (HERE/"fringe_ring.cert").read_text().splitlines():
        box=stack.pop()
        if line.startswith("S "):
            ind=int(line[2:])-9
            check(0<=ind<3,"invalid split")
            l,u=box[ind]
            mid=(l+u)/2
            for side in [(mid,u),(l,mid)]:
                stack.append(box[:ind]+[side]+box[ind+1:])
        else:
            answers.append(a.leaf(box,line))
    check(not stack,"incomplete tree")
    print("PASS inequalities",a.checked,"leaves",len(answers),"guard",float(a.guard_margin),"gap",float(min(answers)))


if __name__=="__main__":
    main()
