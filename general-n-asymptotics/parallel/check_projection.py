"""Finite rational consistency checks for the projection inequality in unified.tex. No external packages."""
from fractions import Fraction as F
from itertools import product
import random
def checks():
    q = F(703,1000)
    assert 2 - q*q > F(12271,10000)**2
    assert 37 < F(60828,10000)**2
    assert 2 > F(14142,10000)**2
    assert 13**2 > 2*9**2
    for i in range(1,201):
        z=F(i,200)
        overlap=z/(2*(1+z))
        assert z/4 <= overlap <= min(z/2 - z*z/4,(1+z)/8)
    print("rational constant checks passed")
    points=list(map(lambda x:F(x,80),range(1,80)))
    rng=random.Random(910265)
    for k in range(2500):
        p,q,l,r,a,b=rng.choices(points,k=6)
        if a>b:a,b=b,a
        if a==b:continue
        s=a+1-b
        m=(a*l+(1-b)*r)/s
        bottom=min(l*(p-a)/p,r*(b-p)/(1-p)) if a<=p<=b else 0
        top=min((1-l)*(q-a)/q,(1-r)*(b-q)/(1-q)) if a<=q<=b else 0
        assert bottom<=(b-a)*m and top<=(b-a)*(1-m)
        assert bottom+top<=b-a
    print("projection cap inequalities passed on 2500 seeded rational draws")
    for A,B,u,v in product([F(1,5),F(1,2),F(1),F(2),F(17)], [F(1,5),F(1,2),F(1),F(2),F(17)], [F(x,10) for x in range(11)], [F(x,10) for x in range(11)]):
        assert B*u+A*v-A*u-B*v<=abs(A-B)
    print("projection objective consistency passed")
if __name__=="__main__":checks()
