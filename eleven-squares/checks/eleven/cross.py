"""The complementary expanded neighborhood using rank-two matrix bounds.

Run python -I -B cross.py. Only the standard library and the previous
certificate files are necessary. General stability constants are replayed
separately by stability.py.
"""
from pathlib import Path
import json
import math
import sys
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from variant import v, IDS, switch
from stability import bounded_sum
I, check = v.I, v.check

CROSS = [
    [45,125,0], [45,40,40], [40,85,130], [125,190,120], [70,180,95],
    [55,100,50], [75,110,60], [40,115,130], [90,110,100],
    [75,95,100], [40,100,55],
]
CROSS_MIX = [
    (F('.45025027287'), F('-.46085880083')),
    (F('.59165013221'), F(0)),
]


def signed_projection(idx,sign):
    i,j,k,s,u,w=v.TILT[idx]
    h=v.angle_lim(i,j)
    l,r=(0,h) if sign==1 else (-h,0)
    yield v.plus((sign,v.delta(i,j))),I(0)
    yield from v.project(i,j,v.face(i,k,s)[0],v.corner(v.A[j],u,w),l,r)


def cases():
    # Use the original four strip tests and elementary axis exclusions.
    # Add the two half-intervals of the last tilted corner to one test.
    check(v.TILT[4][:2]==(11,8),'tilted pair order')
    for name,rows in v.linear_cases():
        if name=='6-10':
            for sg in (-1,1):
                yield name+'/'+str(sg),rows+list(signed_projection(4,sg))
        else:
            yield name,rows


def affine(witnesses,systems):
    margin=F(1)
    seen=set()
    for name,rows in systems:
        check(name not in seen,'repeated affine case')
        seen.add(name)
        bounded_sum(witnesses[name])
        w={int(i):F(a,10**10) for i,a in witnesses[name].items()}
        check(all(0<=i<len(rows) and x>0 for i,x in w.items()),name)
        z=v.plus(*[(x,rows[i][0]) for i,x in w.items()])
        b=sum((x*rows[i][1] for i,x in w.items()),I(0))
        margin=min(margin,-b.hi-v.support(z))
    check(seen==set(witnesses),'affine cases')
    check(margin>F('1e-7'),'affine contradiction')
    print('PASS',len(seen),'affine contradictions, margin >',v.decimal(margin,8))


def signed_bound(row,h):
    """Every surviving H is w u^T + u w^T from v.quadratic.

    The vector w is the difference of two angle coordinates. Reconstruct
    u from row k with w[k]=1, then use the matrix arithmetic-geometric
    mean bound to enclose both signs of H.
    """
    pairs={22:(10,6),33:(9,2),34:(9,2)}
    pairs.update({28+t:r[:2] for t,r in enumerate(v.TILT)})
    if row not in pairs:
        check(not h,'unaccounted quadratic row')
        return {}
    i,j=pairs[row]
    k=v.VARS.index((j,2))
    w={v.VARS.index((i,2)):F(-1),k:F(1)}
    d=h.get((k,k),I(0))/2
    u={a:h.get((k,a),I(0))-d*w.get(a,0) for a in range(v.DIM)}
    u={a:x for a,x in u.items() if x.mag()!=0}
    # Absorb all enclosure errors by a diagonal bound on the residual.
    residual={}
    for a in range(v.DIM):
        for b in range(v.DIM):
            e=h.get((a,b),I(0))-w.get(a,0)*u.get(b,I(0))-w.get(b,0)*u.get(a,I(0))
            residual[a]=residual.get(a,0)+e.mag()
        check(residual[a]<F('1e-8'),('rank-two structure',row,a,residual[a]))
    t=F(math.isqrt(int(sum(x.mid()**2 for x in u.values())*10**14/2)),10**7)
    check(t>0,'positive scale')
    g={(a,a):I(x) for a,x in residual.items() if x>0}
    v.outer(g,w,w,t)
    v.outer(g,u,u,1/t)
    return g


def full_matrix(rows,p,ds,g,cap,slope):
    m=[[I(0) for _ in v.VARS] for _ in v.VARS]
    margin=F(1)
    for (f,h,k),w,d,z in zip(rows,p,ds,g):
        r=sum(abs(x)*min(cap,v.L[v.VARS[j]]) for j,x in d.items())
        margin=min(margin,w.lo-r)
        for i,x in enumerate(f):
            if x.mag():
                for j,y in d.items():
                    m[i][j]-=x*y
                    m[j][i]-=x*y
        for (i,j),x in h.items():
            m[i][j]-=w*x
        for (i,j),x in k.items():
            m[i][j]+=(w-r)*x
        for (i,j),x in z.items():
            m[i][j]-=r*x
    check(margin>F('1e-5'),'positive weights')
    q=10**11
    point=[[round(x.mid()*q) for x in row] for row in m]
    for i in range(v.DIM):
        err=sum((q*x-y).mag() for x,y in zip(m[i],point[i]))
        point[i][i]-=1+int(err)+slope*q//10**5
    v.positive_definite(point)
    return margin


def matrix(sg,witness):
    rows=v.main_rows(sg)
    p0=[]; ds=[]
    for w,*tail in witness['coeff']:
        p0.append(F(w,10**12))
        d={i:F(x,10**9) for i,x in zip(tail[::2],tail[1::2])}
        check(len(tail)==2*len(d) and all(0<=i<v.DIM for i in d),'columns')
        ds.append(d)
    check(len(p0)==len(rows),'row count')
    check(max(v.L.values())<=1,'full cap')
    p=v.equilibrate(rows,p0,witness['basis'])
    wall=sum(w.hi+sum(abs(x)*v.L[v.VARS[j]] for j,x in d.items())
             for w,d in zip(p[:10],ds[:10]))
    check(wall<F('1.26'),'wall multiplier sum')
    g=[signed_bound(t,h) for t,(f,h,k) in enumerate(rows)]
    margin=full_matrix(rows,p,ds,g,F(1),1)
    full_matrix(rows,p,ds,g,F('.032'),7)
    print('PASS sign',sg,'weights >',v.decimal(margin,8),
          'wall sum < 1.26 and matrix lower bounds 0.00001, 0.00007')


def replay():
    switch(CROSS,CROSS_MIX)
    data=json.loads((HERE/'cross.json').read_text(encoding='utf8'))
    affine(data['linear'],cases())
    for sg in (1,-1):
        matrix(sg,data[str(sg)])
    print('PASS complementary expanded window through search radius, assuming stability.py')


if __name__=='__main__':
    v.setup(v.root())
    replay()
