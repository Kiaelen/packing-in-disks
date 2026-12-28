"""Exhaustive proof for the 5+5 branch. Standard Python integer arithmetic only."""
from bisect import bisect_left, bisect_right
from math import factorial
from functools import lru_cache

# One angular unit is 0.001 radians. We use 1570 < 1000*pi/2 < 1571.
H = 1570
N = 100 * 2**17
D = factorial(15)*1000**15
def sine_bounds(t):
    # D times sin(t/1000) is between the degree 15 and 13 partial sums.
    a=sum((-1)**(j//2)*t**j*(D//(factorial(j)*1000**j)) for j in range(1,14,2))
    return a-t**15,a

lo,hi=map(list,zip(*(sine_bounds(t) for t in range(H+1))))
if not (lo[-1]<=hi[-1] and all(a<=b<c for a,b,c in zip(lo,hi,lo[1:]))): raise ArithmeticError('sine table')
WEIGHTS=((20,1),(55,22),(60,17),(80,6),(120,54))
BUDGET=4*(H+1)*sum(w for _,w in WEIGHTS)
INNER,OUTER=90000,37000
if not (INNER>OUTER and 5*(INNER+OUTER)>BUDGET):raise ArithmeticError('no contradiction')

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

def check(inner):
    # x>=y>=0, d<=1 for inner, d>=1 for outer. Both include d=1.
    count=depth=dropped=0
    stack=[(0,2*N,0,2*N,0)]
    while stack:
        a,b,c,d,h=stack.pop()
        if b<c or (2*a+N)**2+(2*c+N)**2>18*N*N or (
                a*a+c*c>N*N if inner else b*b+d*d<N*N):
            dropped+=1
            continue
        v=sum(w*arc(a,b,c,d,t*N//100) for t,w in WEIGHTS)
        if v>=(INNER if inner else OUTER):
            count+=1
            depth=max(h,depth)
            continue
        x=(a+b)//2
        y=(c+d)//2
        if not a<x<b or not c<y<d:raise ArithmeticError((a,b,c,d,h,v))
        stack.extend((i,j,k,l,h+1) for i,j in ((a,x),(x,b)) for k,l in ((c,y),(y,d)))
    print('inner' if inner else 'outer', 'proved',count,'discarded',dropped,'maximum depth',depth)

if __name__=='__main__':
    check(True)
    check(False)
    print('PASS',5*(INNER+OUTER),'>',BUDGET,'in units of 0.001 weighted radians')
