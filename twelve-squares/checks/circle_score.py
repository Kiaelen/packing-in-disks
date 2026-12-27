"""Recover the optimal P05 n=12 instance by an integer construction.

Units are tenths of the radius. No input or third-party data is used.
The continuous upper bound and the necessity of equal sides are in DiskScore.lean.
"""
import json
from itertools import product, combinations
from fractions import Fraction

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def require(p):
    if not p:
        raise ValueError("integer geometry check failed")

def example():
    u,v=(1,2),(-2,1)
    require(dot(u,u)==dot(v,v)==5 and dot(u,v)==0)
    grid=(-3,-1,1,3)
    centers=[(p*u[0]+q*v[0],p*u[1]+q*v[1])
             for p,q in product(grid,repeat=2) if abs(p)+abs(q)<=4]
    require(len(centers)==12)
    # Extremal squared radius over a convex polygon occurs at a vertex.
    norms=[]
    for c in centers:
        for i,j in product((-1,1),repeat=2):
            w=tuple(x+i*a+j*b for x,a,b in zip(c,u,v))
            norms.append(dot(w,w))
    require(max(norms)==100)
    # Along one common axis the two open intervals must be disjoint.
    for a,b in combinations(centers,2):
        t=tuple(x-y for x,y in zip(a,b))
        require(any(abs(dot(t,d))>=2*dot(d,d) for d in (u,v)))
    require(Fraction(4*dot(u,u),100)==Fraction(1,5))
    def fixed(x):
        return f"{x//10}.{x%10}00000000"
    return {"squares":[dict(cx=fixed(x+10),cy=fixed(y+10),ux=fixed(1),uy=fixed(2))
                       for x,y in sorted(centers)]}

if __name__=="__main__":
    print(json.dumps(example(),indent=2))
