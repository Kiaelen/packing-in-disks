"""Check the stationary weights and the reference scores using rational intervals.

This does not import or execute the released checkers. All rational operations
are exact. Square roots use a 10^-30 mesh. Arctangents are enclosed by
alternating sums. The two score checks use disk segments and avoid the
four-corner primitives of the main interval code.
"""
from fractions import Fraction as Q
from math import isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("a reference value failed its enclosure")


def data(entries):
    return {Q(k, 100): Q(v, 10**10) for k, v in entries}


b = data([(58, 361436280), (70, 163219433), (124, 1244173606),
          (125, 66099880), (128, 269370551), (132, 349325112)])
c = data([(18, 3738938098), (95, 76935855), (97, 191269751),
          (98, -239953142), (99, 32624977), (105, -265679889),
          (110, 300520443), (112, -144343689), (113, -8279523065),
          (114, 13368422375)])
for r in c:
    require(sum(w for t, w in c.items() if t >= r) > 0)
require(sum(w if r > 1 else -w for r, w in c.items()) == Q(".1179580636"))


def h(r, high):
    scale = 10**30
    p = (r*r-1)*scale**2
    n = isqrt(p.numerator // p.denominator)
    require(n*n <= p < (n+1)**2)
    return Q(n + high, scale)


def tangent(high):
    return sum(w*(1/(2*h(r, not high)) - 1/r) for r,w in b.items() if r>1) + sum(
        w*(h(r, high == (w > 0))/2-r+1) for r,w in c.items() if r>1)


r0 = Q("1.27")
require(tangent(False) > 0)
require(1/r0 > 1/(2*h(r0, False)))
b127 = tuple(tangent(t) / (1/r0 - 1/(2*h(r0, not t))) for t in (False, True))
require(Q(".274282195192168739") < b127[0] < b127[1] < Q(".274282195192168741"))


def central(high):
    ans = b127[high]/h(r0, not high)
    ans += sum(w*(1/h(r, not high) if r>1 else -1/r) for r,w in b.items())
    ans += sum(w*(h(r, high == (w > 0))-1 if r>1 else -r) for r,w in c.items())
    return Q(".57")*ans


b57 = tuple(map(central, (False, True)))
require(Q(".137195403321634918") < b57[0] < b57[1] < Q(".137195403321634924"))
for name, (lo, hi) in [("b127", b127), ("b57", b57)]:
    scale = 10**26
    print(name, (lo*scale//1, -(-hi*scale//1)), "/ 10^26")


def atan_bounds(x):
    require(0 < x < Q(53,100))
    s, power = Q(0), x
    for n in range(64):
        s += power/(2*n+1)
        power *= -x*x
    require(0 < power/129 < Q(1,10**36))
    return s, s + power/129


f,g = atan_bounds(Q(1,5)),atan_bounds(Q(1,239))
pi = (16*f[0]-4*g[1],16*f[1]-4*g[0])
require(pi[0] < pi[1] and pi[1]-pi[0] < Q(1,10**45))


def cap(r):
    require(0 < r and r*r < 2)
    if r<1:
        return ((0,0),(0,0))
    require(r>1)
    lo,hi = h(r,False),h(r,True)
    # phi = arctan(h). The area in T is the sector less a triangle.
    xlo,xhi = (1-hi)/(1+hi),(1-lo)/(1+lo)
    phi = (pi[0]/4-atan_bounds(xhi)[1],pi[1]/4-atan_bounds(xlo)[0])
    return phi,((r*r*phi[0]-hi)/2,(r*r*phi[1]-lo)/2)


angles = {r:(v,v) for r,v in b.items()}
angles[Q(".57")]=b57
angles[Q("1.27")]=b127
disks = {r:(v,v) for r,v in c.items()}


def accumulate(bounds, values, coeff):
    products = tuple(x*y for x in values for y in coeff)
    bounds[0]+=min(products)
    bounds[1]+=max(products)


P,T = [0,0],[0,0]
for kind,prices in enumerate((angles,disks)):
    for r,coeff in prices.items():
        segment = cap(r)[kind]
        quadrant = tuple(t/2 if kind==0 else t*r*r/4 for t in pi)
        central_mass = (quadrant[0]-2*segment[1],quadrant[1]-2*segment[0])
        require(min(central_mass) > 0 and min(segment) >= 0)
        accumulate(P,central_mass,coeff)
        accumulate(T,segment,coeff)

require(Q(".89245369564079") < P[0] < P[1] < Q(".89245369564081"))
require(Q(".33917131560308") < T[0] < T[1] < Q(".33917131560309"))
for name,(lo,hi) in (("alpha",P),("beta",T)):
    print(name,lo*10**23//1,-(-hi*10**23//1)," / 10^23")
