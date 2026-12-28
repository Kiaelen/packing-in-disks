"""Eight of the original fringe windows are compatible below R=2.21384.

This is a counterexample only to dropping sites 6, 8, 9 throughout that
entire window. It makes no assertion about placing the remaining squares.
"""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import fringe

R=F(221384,100000)
# Label, coordinates in the actual axes before quarter-turn adjustment in
# 1/100000, tangent of half the actual angle in 1/10000000.
POINTS = [
 (1,149190,-46590,0),
 (2,49163,-53220,0),
 (3,95028,117251,-2093275),
 (4,-165653,0,-2361847),
 (5,-4998,164432,-2093275),
 (7,-50864,-37000,0),
 (10,-150891,-42998,0),
 (11,-112782,100027,-2361847)]


def check(ok):
    if not ok:
        raise ArithmeticError("obstruction test")


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def scaled(a,x):
    return a*x[0],a*x[1]


def verify():
    fringe.configure(False)
    fringe.header()
    rows=list(fringe.angle_data())
    check([p[0] for p in POINTS]==[1,2,3,4,5,7,10,11])
    tiles=[]
    for i,a,b,t in POINTS:
        x,y,w=F(a,10**5),F(b,10**5),F(t,10**7)
        u=(1-w*w)/(1+w*w),2*w/(1+w*w)
        v=-u[1],u[0]
        z=add(scaled(x,u),scaled(y,v))
        tiles.append((z,u,v))
        # Check the smaller rounded C++ window, hence also the rational window.
        for _ in range(fringe.Q[i]%4):
            x,y=y,-x
        xl,xh,yl,yh,lo,hi=rows[i-1]
        check(xl<=1000*x<=xh and yl<=1000*y<=yh)
        p,q=fringe.atan_bounds(F(1,5))
        r,s=fringe.atan_bounds(F(1,239))
        a0,b0=fringe.atan_bounds(-w)
        pivot=180+90*fringe.Q[i]
        check(lo<=1000*(pivot-360*b0/(16*p-4*s)))
        check(1000*(pivot-360*a0/(16*q-4*r))<=hi)
        for j,k in product((-1,1),repeat=2):
            c=add(z,add(scaled(F(j,2),u),scaled(F(k,2),v)))
            check(dot(c,c)<R*R)
    for (z,u,v),(w,a,b) in combinations(tiles,2):
        d=add(z,scaled(-1,w))
        axes=(u,v,a,b)
        check(any(2*abs(dot(n,d))>sum(abs(dot(n,q)) for q in axes) for n in axes))
    print("PASS eight retained labels in original fringe, all 32 corners and 28 pairs below",R)


if __name__=="__main__":
    verify()
