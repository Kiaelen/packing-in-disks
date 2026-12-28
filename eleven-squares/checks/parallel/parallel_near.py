"""Exact near-parallel exclusion. Requires parallel_cover.py and parallel_root.py."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from math import isqrt
from functools import lru_cache
from fractions import Fraction as F
import parallel_cover as pc
import parallel_root as pr
from parallel_root import check

E, W, N = 100, 1, 1_000_000
A,B,C,D,EE,FF,G,H,I,J,K=range(11)
# Ordered third dimension is the coordinate of the prescribed gap.
ED = [(B,H,0),(H,G,0),(G,A,0),(D,C,0),(FF,K,0),(K,EE,0),
      (D,B,1),(B,FF,1),(A,J,1),(J,EE,1),(C,G,1),(G,I,1),(I,EE,1)]
M = N*E//(E+W)
R = 2214*N//1000
T = 2*E*E
cos_min = T-W*W
sin_max = 2*W*E
span = N*(cos_min-sin_max)//(2*T)


@lru_cache(maxsize=200000)
def gate(x):
    def limit(j):
        b = N*(cos_min+j)
        c = T*(x*x+N*N//2-R*R)+N*(cos_min-j)*x
        v = b*b-4*T*c
        if v < 0:
            return -N
        return (isqrt(v)+1-b+2*T-1)//(2*T)
    return max(limit(sin_max),limit(-sin_max))


def place(lo,hi,iso):
    swap,sx,sy,lab=iso
    l,u=[],[]
    for a,t in enumerate((sx,sy)):
        for i in lab:
            idx=i+(a^swap)*11
            x,y=lo[idx],hi[idx]
            if t:x,y=-y,-x
            l.append(x)
            u.append(y)
    # If necessary exchange the two squares in the middle horizontal pair.
    if l[I]>u[J]:
        for a,b in [(A,I),(G,J)]:
            if not max(u[a]-l[b],u[b]-l[a])<pc.D or l[b+11]<=u[a+11]:
                raise ArithmeticError("cannot uncross")
        for o in (0,11):
            for h in [l,u]:
                h[I+o],h[J+o]=h[J+o],h[I+o]
    elif u[I]>=l[J]:
        raise ArithmeticError("ambiguous slider order")
    return ([x*N*E//(pc.D*(E+W)) for x in l],
            [-((-y)*N*E//(pc.D*(E+W))) for y in u])


def revise(l,u):
    for _ in range(160):
        change=False
        for a,b,t in ED:
            i,j=a+11*(1-t),b+11*(1-t)
            gap=max(M,N-(W*max(u[i]-l[j],u[j]-l[i])+E-1)//E)
            i,j=a+11*t,b+11*t
            if l[i]+gap>l[j]:
                l[j]=l[i]+gap
                change=True
            if u[j]-gap<u[i]:
                u[i]=u[j]-gap
                change=True
            if l[i]>u[i] or l[j]>u[j]:
                return False
        for j in range(22):
            i=(j+11)%22
            m=gate(max(0,l[i],-u[i]))
            if l[j]<-m:
                l[j]=-m
                change=True
            if u[j]>m:
                u[j]=m
                change=True
            if l[j]>u[j]:
                return False
        if not change:break
    return True


def ranges(l,u):
    for a,b,t in ED:
        if t==0:
            yield max(u[a+11],u[b+11])-span,min(l[a+11],l[b+11])+span
        else:
            yield -min(l[a],l[b])-span,-max(u[a],u[b])+span


# In the order of ED, measured in 1/10000 units along the left normal
# to each directed edge. Only the two vertical paths use negative x.
CUT = [-5470, -5470, -6400, -14360, 10940, 10940, 11540, 15470,
       -10744, -10744, -4070, -2820, -3960]


def compute():
    pp=[t*(N//10_000) for t in CUT]
    count=0
    margin=N
    def visit(pts,lo,hi,edges,iso):
        nonlocal count,margin
        l,u=place(lo,hi,iso)
        if not revise(l,u):
            return
        count+=1
        for i,(a,b) in enumerate(ranges(l,u)):
            margin=min(margin,pp[i]-a,b-pp[i])
            check(a<=pp[i]<=b, ("transversal",i,a,pp[i],b))
    nodes,leaves=pc.solve(visit)
    check(nodes==29114 and leaves==544 and count>0, "cover size")
    print("PASS",nodes,"nodes,",leaves,"leaves,",count,"boxes after refinement")
    check(F(margin,N)>=F(1,15625), "common transverse margin")
    print("PASS thirteen common transversals, minimum margin",F(margin,N))


def stress():
    eta, beta, radius = F(W,E), F(E+W,E), F(R,N)
    check(eta == F(1,100) and radius == F(2214,1000), "fixed parameters")
    check(2*radius**2 < 4**2, "sum of absolute center coordinates below four")
    error=beta*(1-beta*(F(cos_min,T)-eta))
    check(error>0 and beta**2*radius**2-(beta**2-1)/2+4*error < F(pc.R,pc.D)**2,
          "expanded centers carry unit squares in the auxiliary disk")
    print("PASS expanded-center radius strictly less than 2.235")
    (s,t,u,v,w),q=pr.algebra()
    lamB=s/(4-s)
    b=(3-w)*(2-u)/(w*(3-t))
    lamC=(lamB*u-b*t)/(b*(1+t)-(2-v)*(1+u)/v)
    lamD=lamC*(2-v)/v
    lamE=(t+lamC*(1+t))/(3-t)
    lamF=lamE*(3-w)/w
    total=1+lamB+lamC+lamD+lamE+lamF
    weights=([s]*3+[lamC*(2-v)]+[lamF*w]*2+[lamD*(1+u),lamF*(2-u)]+
             [t]*2+[lamC*(1+t)]*3)
    check(len(weights)==len(ED)==len(CUT)==13 and all(x.l>0 for x in weights),
          "thirteen positive edge weights")
    mu=[pr.I(0)]*11
    for (i,j,_),p,r in zip(ED,CUT,weights):
        mu[i]+=r*F(p,10000)
        mu[j]-=r*F(p,10000)
    err=sum(max(-x.l,x.r) for x in mu)
    check(err<F("0.4"),"moment error below 0.4")
    lower,upper=F("2.21564"),F("2.21565")
    check(radius < lower and lower**2<q.l<q.r<upper**2, "radius interval")
    gain=(lower*(lower-radius)-eta**2*upper*radius/2)*total.l
    check(gain>F(".017") and gain>eta*err, "strict contradiction")
    print("PASS available margin > 0.017, angular error < 0.004")


if __name__=='__main__':
    stress()
    compute()
