"""Nineteen affine exclusions on eight squares. Run python -I -B offset.py."""
import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from variant import v,HERE
I = v.I
KLIST = tuple(range(50,231,10))


def profile(k):
    """Lower and upper bounds for the local x, y and angle changes in 0.001."""
    v.check(k in KLIST,'index')
    return {
        7: (-45,55,-125,125,0,0),
        2: (-55,65,-60,40,-15,15),
        1: (-60,55,-110,75,-20,20),
        3: (-75,75,-110,90,-10,10),
        5: (-60,10,k//2,k,-k-14,-k),
        11: (-65,65,-75,75,-(17*k//20),-(2*k//5)),
        4: (-65,-11,-50,50,-(7*k//10),-(2*k//5)),
        10: (-45,65,-150,-(k//2),-7,7),
    }


def setbox(q):
    global W
    W = {(i,k):I(F(t[2*k],1000),F(t[2*k+1],1000))
         for i,t in profile(q).items() for k in range(3)}


def support(row):
    return sum((W[k]*x).hi for k,x in row.items())


def proj(i,j,n,b):
    """Affine upper bounds for a projection on an asymmetric box."""
    t = v.rot(n)
    a = v.dot(n,v.add(v.Z[j],b))
    c = v.dot(t,v.add(v.Z[j],b))
    d0 = a-v.dot(n,v.Z[i])-v.H
    w = v.delta(i,j)
    N = v.direction(j,n)
    T = v.direction(j,t)
    f = v.plus((1,N),(-1,v.direction(i,n)),(-c,w))
    angle = W[j,2]-W[i,2]
    l,r,h = angle.lo,angle.hi,angle.mag()
    v.check(h < 1, 'angular bound')
    L,U = -support(v.plus((-1,T))), support(T)
    x = a+I(-support(v.plus((-1,N))),support(N))
    q = -x.lo/2 + (c+I(L,U)).mag()*h/6 + max(0,x.hi)*h*h/24
    chords = [(l+r,-l*r)] if q >= 0 else [(2*z,-z*z) for z in (l,0,r)]
    for e,y in ((l,L),(r,U)):
        for m,g in chords:
            z = v.plus((1,f),(-e,T),(-y+q*m,w))
            yield z,d0+e*y+q*g


def corner_outside(i,j,n,b):
    return any(support(row)+c.hi < 0 for row,c in proj(i,j,n,b))


def flat(i,j,k,s):
    n,t = v.face(i,k,s)
    for a,b in ((i,j),(j,i)):
        for z in range(4):
            if z == k+2*((s if a == i else -s)<0):
                continue
            m = v.face(a,z%2,1 if z < 2 else -1)[0]
            v.check(any(corner_outside(a,b,m,v.corner(v.A[b],u,w))
                    for u,w in product((-1,1),repeat=2)),('extra face',i,j,a,z))
    angle = W[j,2]-W[i,2]
    v.check(angle.mag() < 1, 'parallel-pair angle')

    def cap(p,b):
        h = max(0,(b*angle).hi)
        c = v.dot(t,v.Z[p])+b*v.H - b*support(v.direction(p,v.scale(-b,t)))
        m = n if p == i else v.scale(-1,n)
        a = v.dot(m,v.Z[p])+v.H+support(v.direction(p,m))
        return c - b*(max(0,a.hi)*h/2+max(0,(b*c).hi)*h*h/6)

    lo = max(cap(p,-1).hi for p in (i,j))
    hi = min(cap(p,1).lo for p in (i,j))
    v.check(lo <= hi,'crossed parallel inequalities')
    for c in (lo,hi):
        row = v.plus((1,v.direction(j,n)),(-1,v.direction(i,n)),(-c,v.delta(i,j)))
        yield row,I(0)


def rows(k):
    setbox(k)
    for i,s,t in v.WALL:
        if i in (1,3,10,11):
            cost = sum(abs(W[i,j]).lo**2 for j in (0,1))
            yield v.wall(i,s,t),-cost/(2*v.R)
    for f in v.FLAT:
        if f[0] in profile(k) and f[1] in profile(k):
            yield from flat(*f)
    for i,j,m,s,u,w in v.TILT:
        if i in profile(k) and j in profile(k):
            n,t = v.face(i,m,s)
            b = v.corner(v.A[j],u,w)
            for p in (v.scale(-1,n),t,v.scale(-1,t)):
                v.check(corner_outside(i,j,p,b),('tilted corner',i,j))
            yield from proj(i,j,n,b)


def verify(q,data):
    rs = list(rows(q))
    weights = {int(k):F(a,10**10) for k,a in data.items()}
    v.check(all(0 <= k < len(rs) and a > 0 for k,a in weights.items()),'weight sign')
    z = v.plus(*[(a,rs[k][0]) for k,a in weights.items()])
    c = sum(a*rs[k][1] for k,a in weights.items())
    margin = -(support(z)+c.hi)
    v.check(margin > F(1,10**5), ('offset contradiction',q))
    return margin


if __name__ == '__main__':
    v.setup(v.root())
    v.check((v.PI*F('57.296')).lo > 180,'angle lower conversion')
    data = json.loads((HERE/'offset.json').read_text(encoding='utf8'))
    margin = min(verify(q,data[str(q)]) for q in KLIST)
    print('PASS',len(KLIST),'eight-square exclusions, margin >',v.decimal(margin,8))

