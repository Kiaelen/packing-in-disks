"""Uniform stability from R_* through the conservative search radius.

Run python -I -B stability.py beside verify_all.py. This independently checks
the supplementary constants while replaying the local and moving-frame proofs.
"""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from variant import v, switch, WIDE, WIDE_MIX
from verify_all import audit
from offset import KLIST, verify as verify_offset
import certify11 as c

I,check = c.I,c.check
R_SEARCH = F('2.21386685')
DELTA = F('3.867e-9')
EPS = F('1.5e-6')


def bounded_sum(weights):
    w = sum(F(a,10**10) for a in weights.values())
    check(0 < w < F('1.01'), 'affine multiplier total')


def stronger(sg,witness):
    # Reuse the previous equilibrium. Only the bounds on T_i v are tightened.
    rows = v.main_rows(sg)
    m = [[I(0) for _ in c.VARS] for _ in c.VARS]
    wall = F(0)
    eps = F('1e-7')
    for t,((f,h,k),(a,*tail)) in enumerate(zip(rows,witness['coeff'])):
        p0 = F(a,10**12)
        w = I(p0-eps,p0+eps)
        d = {i:F(x,10**9) for i,x in zip(tail[::2],tail[1::2])}
        if t < 10:
            wall += w.hi + sum(abs(x)*v.L[c.VARS[j]] for j,x in d.items())
        r = sum(abs(x)*min(v.L[c.VARS[j]],F('.032')) for j,x in d.items())
        check(w.lo > r,'narrowed positivity')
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
    check(wall < F('1.26'),'wall multiplier total')
    scale = 10**11
    point = [[round(x.mid()*scale) for x in row] for row in m]
    for i in range(c.DIM):
        err = sum((scale*x-y).mag() for x,y in zip(m[i],point[i]))
        point[i][i] -= 1+int(err)+7*scale//10**5
    v.positive_definite(point)
    print('PASS wall multiplier total < 1.26, narrowed matrix > 0.00007 I')


def wide_cases():
    for name in ('witness','wide'):
        if name=='wide':
            switch(WIDE,WIDE_MIX)
        data = json.loads((HERE/(name+'.json')).read_text(encoding='utf8'))
        v.verify_linear(data['linear'])
        for w in data['linear'].values():
            bounded_sum(w)
        for sg in (1,-1):
            v.verify_main(sg,data[str(sg)])
            stronger(sg,data[str(sg)])
    data = json.loads((HERE/'offset.json').read_text(encoding='utf8'))
    for k in KLIST:
        check(verify_offset(k,data[str(k)])>F('6.2e-5'),'directed margin')
        bounded_sum(data[str(k)])
    check(F('1.01')*DELTA<F('1e-7'),'robust affine exclusions')
    check(F('2.52')*DELTA<F('1e-5')*F('.032')**2,'first bound')
    check(F('2.52')*DELTA<F('7e-5')*F('.012')**2,'second bound')
    for i,z in v.Z.items():
        check(c.dot(z,z).hi < 3, ('reference norm',i))
    check(2*F('.012')<c.STEP,'return to fixed coordinates')
    print('PASS both neighborhoods enter the 1/32 box and all 19 exclusions persist')


def gershgorin(x):
    rows = c.local_rows(x)
    p0,_ = c.witness()
    p,left = c.equilibrate(rows,p0)
    worst = F(0)
    for row,s in product(left,(-1,1)):
        k = max(max(0,s*a/u.lo) for a,u in zip(row,p))
        w = [k*u-s*a for u,a in zip(p,row)]
        check(min(u.lo for u in w)>=0,'nonnegative dual')
        check(sum(u.hi for u in w[:10])<382,'linear wall sensitivity')
        g = [[I(0) for _ in c.VARS] for _ in c.VARS]
        for t,u in zip(rows,w):
            for (i,j),a in t.H.items():
                g[i][j] += u*a/2
            for (i,j),a in t.K.items():
                g[i][j] -= u*a/2
        for i,r in enumerate(g):
            bound = r[i].hi+sum(a.mag() for j,a in enumerate(r) if j!=i)
            worst = max(worst,bound)
    check(worst < 72, 'weighted Gershgorin estimate')
    print('PASS 62 fixed-frame sensitivity matrices, row bound < 72')
    a = 1-F('1e-6')
    b = (382+72*F('2.2')/F('.0014'))/a
    check(b<113525,'initial Lipschitz bound')
    b = F(113525)
    for bound in (1294,386,384):
        check(a>1605*b*DELTA and 382<bound*(a-1605*b*DELTA),'refinement')
        b=bound
    check(b*DELTA<EPS,'coordinate bound')
    print('PASS fixed-frame error <= 384 Delta')


def slider(x,endpoints):
    lo,hi = endpoints
    z0,a0,_ = c.layout(x)
    h=EPS
    drift=I(-h,h)
    for i in (6,8):
        z={7:(z0[7][0]+drift,c.SLIDER), i:c.add(z0[i],(drift,drift))}
        e=c.add(c.scale(I(1-h*h/2,1),a0[i][0]),c.scale(drift,a0[i][1]))
        a={7:a0[7],i:(e,c.rot(e))}
        gaps=c.gaps(z,a,i,7)
        if i==6:
            check(max(gaps[k].hi for k in (0,2))<0,'floor horizontal axes')
            for n in (a[6][1],a[7][1]):
                check(c.dot(n,c.sub(z[7],z[6])).lo>0 and n[1].lo>F('.99'),
                      'floor direction')
            check(lo.lo>c.SLIDER.lo and (z[7][0]-z[6][0]).mag()<F('.12'),
                  'floor displacement')
            check(1+F('.12')/F('.99') < F('2.5'),'floor coefficient')
        else:
            n=a[8][1]
            check(max(gaps[k].hi for k in (0,2,3))<0 and
                  c.dot(n,c.sub(z[8],z[7])).lo>0 and n[0].lo>0 and n[1].lo>0,
                  'roof direction')
            w=c.sub(c.sub(z0[8],(z0[7][0],hi)),(c.H,c.H))
            check(c.dot(w,w).hi<F('.51')**2,'roof vector')
            check(F('.51')+2*n[0].hi+n[1].hi < F('2.5')*n[1].lo,'roof coefficient')
    check(384*F('2.5')==960,'slider coefficient')
    print('PASS slider distance <= 960 Delta')


def run():
    x = c.root()
    ep = c.family(x)
    c.local(x,ep)
    v.setup(x)
    audit()
    r=x[-1].lo
    delta=lambda z:(z*z-r*r)/(2*r)
    check(0<delta(R_SEARCH)<DELTA,'search slack')
    wide_cases()
    gershgorin(x)
    slider(x,ep)
    for z,u,w in ((R_SEARCH,F('1.49e-6'),F('3.72e-6')),
                  (c.R0,F('2.75e-10'),F('6.86e-10'))):
        check(384*delta(z)<u and 960*delta(z)<w,'numerical corollary')
        print('PASS',c.decimal(z,12),'errors <',c.decimal(u,12),'and',c.decimal(w,12))


if __name__=='__main__':
    run()

