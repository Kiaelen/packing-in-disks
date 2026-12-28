"""Rational verifier for the large angular and positional neighborhood at R_*.

Run python -I -B verify.py. The earlier local certificate module certify11.py
must be in this directory by default.
A different path can be supplied as the first argument. No solver is needed.

The reference family and indexing are imported from certify11.py. Its
starting data derive from Yanis Gomes's coordinates for Kovacic's arrangement,
Packing Arena, under CC BY 4.0. See certify11.py for the attribution and URL.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
import sys

HERE = Path(__file__).resolve().parent
BASES = [HERE]
if __name__ == '__main__' and len(sys.argv) > 1:
    BASES.insert(0, Path(sys.argv[1]).resolve().parent)
sys.path.insert(0, str(next(d for d in BASES if (d / 'certify11.py').is_file())))
from certify11 import (check, I, box, outward, quantize, decimal, inverse, dot, add,
                       scale, rot, layout, root, corner, WALL, FLAT, TILT, INDEX,
                       VARS, DIM, H, SEED, GROUP)

# Each entry gives the quarter-turn from the original frame, local x and y
# centers in millionths, relative angle in millionths of a degree and the
# permitted errors in thousandths of a side or thousandths of a radian.
PARAM = {
    7:  ( 2,  523771,  375000,         0,  45, 125,   0),
    2:  (-1,  540184,  476229,  90000000,  45,  40,  40),
    8:  ( 1,  656666,   32953, 246777622,  40,  85, 130),
    6:  (-1, 1397530, -640433,  90000000, 120, 170, 100),
    9:  (-1, 1540184,  359567,  90000000,  55, 140,  70),
    1:  ( 0, 1476229, -497859, 180000000,  55, 100,  50),
    3:  ( 0, 1474062,  502141, 180000000,  75, 110,  60),
    5:  ( 1, 1656666,       0, 246777622,  40, 115, 130),
    11: ( 2, 1128253,-1000000, 331957908,  90, 110, 100),
    4:  ( 2, 1656666,       0, 331957908,  75,  95, 100),
    10: ( 2, 1523771,  397530, 360000000,  40, 100,  55),
}
L = {(i,k): F(PARAM[i][4+k],1000) for i in INDEX for k in range(3)}
MIX = [(F('.50783239086'), F('-.47371455273')), (F('.65257850419'), F(0))]


def arctan(x):
    # Alternating expansion on [-1,1] with an absolute remainder bound.
    x = box(x)
    check(x.mag() < 1, 'arctan range')
    s = I(0)
    for j in reversed(range(16)):
        s = I(F((-1)**j,2*j+1)) + s*x*x
    e = x.mag()**33/33
    return s*x+I(-e,e)


def setup(x):
    global Z, A, U, R, PI
    Z, A, R = layout(x, F(-3,8))
    Z = {i: tuple(map(outward,z)) for i,z in Z.items()}
    A = {i: tuple(tuple(map(outward,n)) for n in a) for i,a in A.items()}
    R = outward(R)
    PI = outward(16*arctan(F(1,5))-4*arctan(F(1,239)))
    check((PI*F('57.295')).hi < 180, 'angle conversion')
    U = {}
    for i in INDEX:
        turn, xc, yc, phi, *_ = PARAM[i]
        first = A[i][0]
        for _ in range(turn % 4):
            first = rot(first)
        U[i] = first, rot(first)
        for n, c in zip(U[i], (xc,yc)):
            check((dot(n,Z[i])*10**6-c).mag() < 1, ('center approximation',i))
        alpha = I((90*turn-180) % 360)
        if i in GROUP:
            alpha += 360*arctan(outward(x[21+GROUP[i]]))/PI
        if alpha.lo < 0 or i == 10:
            alpha += 360
        check((alpha*10**6-phi).mag() < 1, ('angle approximation',i))


def plus(*terms):
    """Sparse vector operations. Keys are (tile, component)."""
    v = {}
    for a, u in terms:
        for k, x in u.items():
            v[k] = v.get(k,I(0))+a*x
    return v


def direction(i,n):
    return {(i,k): dot(n,axis) for k,axis in enumerate(U[i])}


def delta(i,j):
    return {(i,2): I(-1), (j,2): I(1)}


def support(v):
    return sum(box(a).mag()*L[k] for k,a in v.items())


def error(i,n):
    return support(direction(i,n))


def face(i,k,s):
    n = scale(s,A[i][k])
    return n, rot(n)


def angle_lim(i,j):
    return L[i,2]+L[j,2]


def flat_linear(i,j,k,s):
    """Two inequalities valid for both signs and either parallel face."""
    n,t = face(i,k,s)
    h = angle_lim(i,j)
    w = delta(i,j)
    dr = plus((1,direction(j,n)),(-1,direction(i,n)))

    def cap(p,b):
        c = dot(t,Z[p])+b*H
        a = (1 if p == i else -1)*dot(n,Z[p])+H
        e = (error(p,t) + max(0,a.hi+error(p,n))*h/2
             + (c.mag()+error(p,t))*h*h/6)
        return c-b*e

    left = max(cap(p,-1).hi for p in (i,j))
    right = min(cap(p,1).lo for p in (i,j))
    check(left <= right, ('empty parallel strip',i,j))
    for c in (left,right):
        yield plus((1,dr),(-c,w))


def project(i,j,n,b,l,r):
    """Necessary affine rows when the indicated corner projects past the face."""
    t = rot(n)
    a = dot(n,add(Z[j],b))
    c = dot(t,add(Z[j],b))
    v0 = a-dot(n,Z[i])-H
    w = delta(i,j)
    f = plus((1,direction(j,n)),(-1,direction(i,n)),(-c,w))
    h = max(-l,r)
    check(-1 < l <= r < 1, 'angular projection bounds')
    y = direction(j,t)
    d = support(y)
    dn = error(j,n)
    q = (-(a.lo-dn)/2+(c.mag()+d)*h/6+max(0,a.hi+dn)*h*h/24)
    chords = [(l+r,-l*r)] if q >= 0 else [(2*v,-v*v) for v in (l,0,r)]
    for x,e in ((l,-d),(r,d)):
        for m,g in chords:
            v = plus((1,f),(-x,y),(-e+q*m,w))
            yield v, v0+x*e+q*g


def tilted_rows(t):
    i,j,k,s,u,v = t
    h = angle_lim(i,j)
    return list(project(i,j,face(i,k,s)[0],corner(A[j],u,v),-h,h))


def axis_rows(i,j,k,sg=0):
    h = angle_lim(i,j)
    l,r = (0,h) if sg > 0 else (-h,0) if sg < 0 else (-h,h)
    if sg:
        yield plus((sg,delta(i,j))), I(0)
    n = face(i,k%2,1 if k < 2 else -1)[0]
    for u,v in product((-1,1),repeat=2):
        yield from project(i,j,n,corner(A[j],u,v),l,r)


def simple_exclusion(rows):
    return any(support(v)+b.hi < 0 for v,b in rows)


def wall(i,s,t):
    p = add(Z[i],corner(A[i],s,t))
    return direction(i,scale(-1/R,p))


def linear_cases():
    """Prove all alternatives impossible or bypass them via a corner strip."""
    check(FLAT[6] == (10,6,1,-1) and TILT[0] == (5,3,0,1,-1,1),
          'contact order')
    deferred = {(10,6): {(10,6,0), (6,10,2)}, (5,3): {(3,5,1), (3,5,2)}}
    for row in FLAT+[TILT[0]]:
        i,j,k,s = row[:4]
        allowed = {(i,j,k+2*(s<0))}
        if len(row) == 4:
            allowed.add((j,i,k+2*(s>0)))
        for p,q in ((i,j),(j,i)):
            for a in range(4):
                key = p,q,a
                if key in allowed or key in deferred.get((i,j),set()):
                    continue
                check(simple_exclusion(axis_rows(p,q,a)), ('extra axis',key))
    for i,j,k,s,u,v in TILT[1:]:
        n,t = face(i,k,s)
        b = corner(A[j],u,v)
        h = angle_lim(i,j)
        for m in (scale(-1,n),t,scale(-1,t)):
            check(simple_exclusion(project(i,j,m,b,-h,h)), ('corner strip',i,j))

    base = [(wall(*t), I(0)) for t in WALL]
    for k,t in enumerate(FLAT):
        if k != 6:
            base.extend((v,I(0)) for v in flat_linear(*t))
    for t in TILT[1:]:
        base.extend(tilted_rows(t))
    for k in (1,2):
        yield '3-5-'+str(k), base+list(axis_rows(3,5,k))
    base.extend(tilted_rows(TILT[0]))
    yield '6-10', base+list(axis_rows(6,10,2))
    for sg in (-1,1):
        yield '10-6-'+str(sg), base+list(axis_rows(10,6,0,sg))


def verify_linear(witnesses):
    margin = F(1)
    for name,rows in linear_cases():
        w = {int(k): F(x,10**10) for k,x in witnesses[name].items()}
        check(all(0 <= k < len(rows) and x > 0 for k,x in w.items()), name)
        v = plus(*[(x,rows[k][0]) for k,x in w.items()])
        b = sum(x*rows[k][1] for k,x in w.items())
        upper = b.hi+support(v)
        check(upper < -F(1,10**7), ('Farkas contradiction',name))
        margin = min(margin,-upper)
    print('PASS alternative axes, four corner strips and five Farkas exclusions',
          'with margin >', decimal(margin,8))


def outer(h,u,v,w):
    for k,x in u.items():
        for l,y in v.items():
            h[k,l] = h.get((k,l),I(0))+w*x*y


def quadratic(f,w,y,b,bk=0):
    """Return f.v - (w.v)(y.v) + (b+bk)(w.v)^2 with bk non-positive."""
    h,k = {},{}
    outer(h,w,y,-1)
    outer(h,y,w,-1)
    outer(h,w,w,2*b)
    if bk:
        check(bk < 0, 'sign of semidefinite term')
        outer(k,w,w,-2*bk)
    return f,h,k


def curved(i,j,n,c,a,p):
    t = rot(n)
    h = angle_lim(i,j)
    e = error(p,n)/2 + h*(c.mag()+error(p,t))/6 + a.mag()*h*h/24
    w = delta(i,j)
    f = plus((1,direction(j,n)),(-1,direction(i,n)),(-c,w))
    return quadratic(f,w,direction(p,t),-a/2+e)


def short_edge(sg):
    i,j,k,s = FLAT[6]
    n,t = face(i,k,s)
    h = angle_lim(i,j)
    q = i if sg == 1 else j
    dt = dot(t,Z[j])-dot(t,Z[i])
    bb = dot(n,Z[i])+dot(n,Z[j])
    check((dt.lo-error(i,t)-error(j,t))*(1-h*h/6) >
          (bb.mag()+error(i,n)+error(j,n))*h/2, 'short-edge dominance')
    c = dot(t,Z[q])+sg*H
    a = -(dot(n,Z[i])+H) if q == i else dot(n,Z[j])-H
    yield curved(i,j,n,c,a,q)
    yield plus((sg,delta(i,j))), {}, {}


def mixed(a,b):
    """Additional necessary rows using a convex combination of transverse shifts."""
    i,j,k,s = FLAT[4]
    check((i,j) == (9,2) and 0 <= a <= 1, 'mixed pair')
    n,t = face(i,k,s)
    h = angle_lim(i,j)
    y = plus((a,direction(i,t)),(1-a,direction(j,t)))
    w = delta(i,j)
    left,right = [],[]
    for p in (i,j):
        z = dot(t,Z[p])
        c = (1 if p == i else -1)*dot(n,Z[p])+H
        dx = error(p,n)
        bp = (c.hi+dx)/2+(z.mag()+H+error(p,t))*h/6+max(0,-c.lo+dx)*h*h/24
        e = support(plus((1,y),(-1,direction(p,t))))+max(0,bp-b)*h
        left.append(z.hi-H+e)
        right.append(z.lo+H-e)
    c = max(left)
    check(c <= min(right),'mixed overlap')
    f = plus((1,direction(j,n)),(-1,direction(i,n)),(-c,w))
    return quadratic(f,w,y,max(0,b),min(0,b))


def main_rows(sg):
    rows = []
    for i,s,t in WALL:
        k = {((i,m),(i,m)): 1/R for m in (0,1)}
        rows.append((wall(i,s,t),{},k))
    for k,t in enumerate(FLAT):
        if k == 6:
            rows.extend(short_edge(sg))
        else:
            rows.extend((f,{},{}) for f in flat_linear(*t))
    for i,j,k,s,u,v in TILT:
        n,t = face(i,k,s)
        d = add(Z[j],corner(A[j],u,v))
        rows.append(curved(i,j,n,dot(t,d),dot(n,d),j))
    rows.extend(mixed(a,b) for a,b in MIX)
    idx = {k:j for j,k in enumerate(VARS)}
    out = []
    for f,h,k in rows:
        check(all(x in idx or x == (7,2) or
                  (x == (7,1) and box(y).mag() == 0) for x,y in f.items()),
              'free height missing from a row')
        check(all(u in idx or u == (7,2) for x in (h,k) for pair in x for u in pair),
              'free height missing from matrix')
        matrices = [{(idx[u],idx[v]):outward(x) for (u,v),x in m.items()
                     if u in idx and v in idx} for m in (h,k)]
        out.append(([outward(f.get(k,0)) for k in VARS],*matrices))
    check(len(out) == 35 and DIM == 31, 'matrix dimensions')
    return out



def equilibrate(rows,p0,basis):
    """Correct the rounded multipliers so that A^T p = 0 exactly."""
    check(len(basis) == len(set(basis)) == DIM and
          all(0 <= i < len(rows) for i in basis), 'basis')
    at = list(zip(*(f for f,h,k in rows)))
    b = [[col[k] for k in basis] for col in at]
    b0 = [[quantize(x,12) for x in row] for row in b]
    c = inverse(b0)
    u = max(sum(abs(x) for x in row) for row in c)
    e = max(sum((x-y).mag() for x,y in zip(row,r)) for row,r in zip(b,b0))
    check(u*e < H, 'equilibrium inverse')
    residual = max(dot(row,p0).mag() for row in at)
    check(2*u*residual < F(1,10**7), 'equilibrium correction')
    eps = F(1,10**7)
    return [I(w-eps,w+eps) if i in basis else I(w) for i,w in enumerate(p0)]


def positive_definite(m):
    """Sylvester's criterion using the integer Bareiss updates."""
    n = len(m)
    check(m == list(map(list,zip(*m))), 'matrix symmetry')
    old = 1
    for k in range(n):
        pivot = m[k][k]
        check(pivot > 0, ('positive definite',k))
        for i in range(k+1,n):
            for j in range(i,n):
                z = pivot*m[i][j]-m[i][k]*m[k][j]
                q,r = divmod(z,old)
                check(r == 0, 'Bareiss division')
                m[i][j] = m[j][i] = q
        old = pivot


def verify_main(sg,witness):
    rows = main_rows(sg)
    p0,t = [],[]
    for w,*tail in witness['coeff']:
        p0.append(F(w,10**12))
        d = {i:F(x,10**9) for i,x in zip(tail[::2],tail[1::2])}
        check(len(tail) == 2*len(d) and all(0 <= k < DIM for k in d), 'columns')
        t.append(d)
    check(len(p0) == len(rows), 'number of inequalities')
    p = equilibrate(rows,p0,witness['basis'])
    m = [[I(0) for _ in VARS] for _ in VARS]
    margin = F(1)
    for (f,h,k),w,d in zip(rows,p,t):
        r = sum(abs(a)*L[VARS[j]] for j,a in d.items())
        margin = min(margin,w.lo-r)
        for i,x in enumerate(f):
            if x.mag():
                for j,y in d.items():
                    m[i][j] -= x*y
                    m[j][i] -= x*y
        for (i,j),x in h.items():
            m[i][j] -= w*x
            m[i][i] -= r*x.mag()
        for (i,j),x in k.items():
            m[i][j] += (w-r)*x
    check(margin > F(1,10**5), 'positive weights')
    # Minorant by a point matrix in units of 10^-11. The row sum of all
    # rounding and enclosure errors is subtracted from each diagonal.
    q = 10**11
    point = [[round(x.mid()*q) for x in row] for row in m]
    for i in range(DIM):
        err = sum((q*x-y).mag() for x,y in zip(m[i],point[i]))
        point[i][i] -= 1+int(err)+q//10**5
    positive_definite(point)
    print('PASS sign',sg,'positive weights >',decimal(margin,8),
          'and eigenvalue lower bound 0.00001')


def verify():
    setup(root())
    data = json.loads((HERE/'witness.json').read_text(encoding='utf8'))
    verify_linear(data['linear'])
    for sg in (1,-1):
        verify_main(sg,data[str(sg)])
    print('PASS broad neighborhood at R_* for all eleven labeled squares')


if __name__ == '__main__':
    verify()

