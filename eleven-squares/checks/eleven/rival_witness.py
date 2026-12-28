"""Rational existence check for a tilted near competitor, from local search.
The bound is an upper bound only. Coordinates use the main paper labels.
"""
from fractions import Fraction as F
from itertools import combinations, product
DATA = """
1.481318444207320 -0.490720844092303 0
0.481318444208109 -0.532202736361468 0
1.355857439988437 0.662362673372595 -0.198532465636799
-1.472766453497524 0.761620847290588 -0.243266415109508
0.633385828793527 1.532295576401348 -0.198532465636799
-0.618352334208024 -1.412181640127157 0
-0.518681555790964 -0.370 0
0.220546836032259 0.620880781103395 -0.198532465636799
0.381647665791807 -1.532202736360946 0
-1.518681555790096 -0.412181640128088 0
-0.544448074032193 1.407355677621609 -0.243266415109508
"""
R = F("2.215208923")


def sq(data=DATA):
    scale = F("1.0000000001")
    for line in data.strip().splitlines():
        x,y,t = map(F,line.split())
        z = scale*x,scale*y
        u = (1-t*t)/(1+t*t),2*t/(1+t*t)
        yield z,u,(-u[1],u[0])


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def check():
    q=list(sq())
    if len(q)!=11:
        raise ArithmeticError("number of squares")
    for z,u,v in q:
        for a,b in product((-1,1),repeat=2):
            h=tuple(z[i]+(a*u[i]+b*v[i])/2 for i in range(2))
            if dot(h,h)>=R*R:
                raise ArithmeticError("wall")
    for (z,u,v),(w,p,r) in combinations(q,2):
        d=z[0]-w[0],z[1]-w[1]
        axes=(u,v,p,r)
        if max(2*abs(dot(d,e))-sum(abs(dot(e,a)) for a in axes)
               for e in axes)<=0:
            raise ArithmeticError("pair")
    print("PASS 44 corners and 55 pairs, radius strictly below",R)


if __name__=="__main__":
    check()
