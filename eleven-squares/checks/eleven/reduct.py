"""Radial reduction for eleven unit squares in a disk of radius 2.214. Standard Python integer arithmetic only."""
from bisect import bisect_left, bisect_right
from math import factorial
from fractions import Fraction as F
from functools import lru_cache

# One unit is 0.00001 radians. We use 157079 < 100000*pi/2 < 157080.
# Machin's formula: positive arctan(1/5) and arctan(1/239).
def atan_recip(d):
    v=sum(F((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(10))
    return v,v+F(1,21*d**21)
p,q=atan_recip(5)
r,s=atan_recip(239)
pi_low,pi_high=16*p-4*s,16*q-4*r
if not F(3141592653,10**9)<pi_low<pi_high<F(3141592654,10**9):
    raise ArithmeticError('pi enclosure')
H = 157079
if not H<50000*pi_low<50000*pi_high<H+1:
    raise ArithmeticError('quarter turn')
N = 100000 * 2**22
D = factorial(19)*100000**19
def sine_bounds(t):
    # D times sin(t/100000) is between the degree 19 and 17 partial sums.
    a=sum((-1)**(j//2)*t**j*(D//(factorial(j)*100000**j)) for j in range(1,18,2))
    return a-t**19,a

lo,hi=[],[]
for t in range(H+1):
    x,y=sine_bounds(t)
    lo.append(x)
    hi.append(y)
if not (lo[-1]<=hi[-1] and all(a<=b<c for a,b,c in zip(lo,hi,lo[1:]))): raise ArithmeticError('sine table')
@lru_cache(None)
def asin_bounds(x,r):
    # Clamp the coordinate to [0,r] for the first quadrant.
    if x<=0:return 0,0
    if x>=r:return H,H+1
    return (bisect_right(hi,x*D//r)-1,bisect_left(lo,-(-x*D//r)))

def arc(a,b,c,d,r):
    # All boxes with center in [a,b] x [c,d] contain the same smaller rectangle.
    total=0
    for l,u in ((b-N//2,a+N//2),(-a-N//2,-b+N//2)):
        # In this quadrant x=r cos(theta), y=r sin(theta).
        xmax=H-asin_bounds(l,r)[1]
        xmin=H+1-asin_bounds(u,r)[0]
        if xmax<=xmin:continue
        for j,k in ((d-N//2,c+N//2),(-c-N//2,-d+N//2)):
            total+=max(0,min(xmax,asin_bounds(k,r)[0])-max(xmin,asin_bounds(j,r)[1]))
    return total



TURN=4*(H+1)
def check(label,w,goal,kind):
    count=depth=dropped=0
    stack=[(0,2*N,0,2*N,0)]
    while stack:
        a,b,c,d,h=stack.pop()
        if b<c or 250000*((2*a+N)**2+(2*c+N)**2)>4901796*N*N or (
            kind in ('I','B') and a*a+c*c>N*N) or (kind=='O' and b*b+d*d<N*N) or (
            kind=='B' and b*100<84*N):
            dropped+=1
            continue
        v=sum(weight*arc(a,b,c,d,t*N//100) for t,weight in w)
        if v*1000000>=goal*TURN*sum(weight for _,weight in w):
            count+=1
            depth=max(h,depth)
            continue
        if h>=20:raise ArithmeticError((label,kind,h,(a/N,c/N),v/TURN/sum(weight for _,weight in w)))
        x=(a+b)//2
        y=(c+d)//2
        if not a<x<b or not c<y<d:raise ArithmeticError((a,b,c,d,h,v))
        stack.extend((i,j,k,l,h+1) for i,j in ((a,x),(x,b)) for k,l in ((c,y),(y,d)))
    print(label,kind,goal,'per million proved',count,'discarded',dropped,'maximum depth',depth)
def main():
    w1=[(123,1504),(127,2571),(131,978),(135,1084),(139,1086),(143,888),(147,647),(150,343),(158,379),(163,520)]
    w2=[(50,38),(53,141),(60,126),(70,138),(94,56),(110,67),(125,299),(130,134)]
    w3=[(123,46),(134,954)]
    if not (9*111130>1000000 and 5*144000+6*48000>1000000 and 8*110400+117000>1000000): raise ArithmeticError()
    check(1,w1,111130,'O')
    check(2,w2,144000,'I')
    check(2,w2,48000,'A')
    check(3,w3,110400,'O')
    check(3,w3,117000,'B')
    print('PASS at least 3 and at most 4 inner, x < .84 for each inner in case of 3.')
if __name__=='__main__': main()
