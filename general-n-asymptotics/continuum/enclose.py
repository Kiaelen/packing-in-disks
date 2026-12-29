"""Integer intervals and radial primitives. Requires only standard Python.
All endpoints are integers in units of 10^-36. Only printing uses floats.
"""
from functools import lru_cache
from math import isqrt, comb, factorial

S=10**36
def require(ok,*msg):
    if not ok: raise ArithmeticError(*msg)
class I:
    __slots__=("l","h")
    def __init__(self,l,h=None):
        self.l,self.h=l,l if h is None else h
        require(type(l) is int and type(self.h) is int and l<=self.h,"bad interval")
    def __neg__(x):
        return I(-x.h,-x.l)
    def __add__(x,y):
        if type(y) is int: return I(x.l+y*S,x.h+y*S)
        return I(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __sub__(x,y):
        if type(y) is int: return I(x.l-y*S,x.h-y*S)
        return I(x.l-y.h,x.h-y.l)
    def __rsub__(x,y):
        return -x+y
    def __mul__(x,y):
        if type(y) is int:
            if y>=0: return I(x.l*y,x.h*y)
            return I(x.h*y,x.l*y)
        a,b,c,d=x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h
        return I(min(a,b,c,d)//S,-(-max(a,b,c,d)//S))
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y) is int:
            require(y>0,"divisor")
            return I(x.l//y,-(-x.h//y))
        require(y.l>0,"divisor",y)
        return I((x.l*S)//(y.h if x.l>=0 else y.l),-((-x.h*S)//(y.l if x.h>=0 else y.h)))
    def sqrt(x):
        require(x.l>=0,"sqrt",x)
        return I(isqrt(x.l*S),isqrt(x.h*S)+1)
    def pos(x):
        return I(max(0,x.l),max(0,x.h))
    def lower(x):
        return I(x.l)
    def upper(x):
        return I(x.h)
    def mid(x):
        return I((x.l+x.h)//2)
    def __lt__(x,y):
        return x.h < (y*S if type(y) is int else y.l)
    def __gt__(x,y):
        return x.l > (y*S if type(y) is int else y.h)
    def __repr__(x):
        return "[%.14g,%.14g]"%(x.l/S,x.h/S)
def hull(a,b):
    return I(min(a.l,b.l),max(a.h,b.h))

one=I(S)
unit=I(-1,1)
def rat(p,q=1):
    return I(p*S)/q
def ataninv(n):
    t=I(0)
    for k in range(30):
        t+=rat((-1)**k,(2*k+1)*n**(2*k+1))
    require(61*n**61>S)
    return t+unit
a=4*ataninv(5)-ataninv(239)
require(rat(785,1000)<a<rat(786,1000))
# Maclaurin polynomials through degree 35 and Lagrange remainders.
require(factorial(36)>S)
sc=[[rat((-1)**j,factorial(2*j+k)) for j in range(18)] for k in range(2)]
@lru_cache(4096)
def trig(lo,hi):
    x=I(lo,hi)
    require(-1<x<1,"trig domain",x)
    z=x*x
    c,s=sc[0][-1],sc[1][-1]
    for k in reversed(range(17)):
        c,s=c*z+sc[0][k],s*z+sc[1][k]
    return c+unit,s*x+unit
def cos(x):
    return trig(x.l,x.h)[0]
def sin(x):
    return trig(x.l,x.h)[1]

def small_log(x):
    y=(x-1)/(x+1)
    require(-rat(17,50)<y<rat(17,50))
    z=y*y
    s=I(0)
    for j in reversed(range(40)):
        s=s*z+rat(2,2*j+1)
    require(2*17**81*50**2*S < 81*(50**2-17**2)*50**81)
    return s*y+unit
log2=small_log(2*one)
def log(x):
    require(x.l>=S,"log range")
    k=(x.l//S).bit_length()-1
    return small_log(x/(1<<k))+k*log2
def distance(r,t):
    return (1+r*r-2*r*cos(t)).sqrt()
def b(r,t):
    return (r-cos(t))/distance(r,t)

N=36
coeffs=[rat(comb(2*j,j),4**j) for j in range(N)]
# z=sin(t/2) <= 2/5 and 1-r >= 1/25.
# Each integral tail is bounded by 20 (4/25)^N/(1-4/25).
tail=20*rat(4**N*25,25**N*21)
error=I(-tail.h,tail.h)
@lru_cache(4096)
def moments(rl,rh,tl,th):
    """Integral from 0 to t of d, b=d_r, and 1/d respectively."""
    r,t=I(rl,rh),I(tl,th)
    z=sin(t/2)
    require(rat(86,100)<r<rat(96,100) and t.l>=0 and z.h<=2*S//5 and t<rat(79,100))
    D,k=1-r,2*r.sqrt()
    P=D*D
    G=(P+4*r*z*z).sqrt()
    # U_j = integral of y^(2j) dy / sqrt(D^2+4r y^2) from 0 to z.
    U=log((k*z+G)/D)/k
    X=z*G
    zz=z*z
    V,W=I(0),I(0)
    for j in range(N):
        V+=coeffs[j]*U
        U=(X-(2*j+1)*P*U)/(8*(j+1)*r)
        W+=coeffs[j]*U
        X=X*zz
    return 2*(P*V+4*r*W)+error,2*(2*W-D*V)+error,2*V+error
def ints(r,t):
    return moments(r.l,r.h,t.l,t.h)
# Root of I'(u) on (0,1), I(r)=integral from 0 to pi/4 of d(r,t) dt.
u=I(958362992681404371689823*S//10**24,958362992681404371689824*S//10**24)
require(ints(u.lower(),a)[1]<0<ints(u.upper(),a)[1],"median bracket")
mass,_,Vstar=ints(u,a)
m=mass/a
require(rat(38416904490174117,10**17)<m<rat(38416904490174118,10**17),"mean")
Bstar=Vstar-sin(a)/(u*distance(u,a)) # I''(u) by integration by parts.
if __name__=="__main__":
    print("u, m, I''(u), 2*pi*m, 2*pi*m/8",u,m,Bstar,8*a*m,a*m)
