"""Enclose the two unknown arc weights from the displayed derivative equations.

This does not import or execute the released checkers. All rational operations
are exact. Only the square roots are rounded, to adjacent multiples of 10^-30.
"""
from fractions import Fraction as Q
from math import isqrt


def data(entries):
    return {Q(k, 100): Q(v, 10**10) for k, v in entries}


b = data([(58, 361436280), (70, 163219433), (124, 1244173606),
          (125, 66099880), (128, 269370551), (132, 349325112)])
c = data([(18, 3738938098), (95, 76935855), (97, 191269751),
          (98, -239953142), (99, 32624977), (105, -265679889),
          (110, 300520443), (112, -144343689), (113, -8279523065),
          (114, 13368422375)])
for r in c:
    assert sum(w for t, w in c.items() if t >= r) > 0
assert sum(w if r > 1 else -w for r, w in c.items()) == Q(".1179580636")


def h(r, high):
    scale = 10**30
    p = (r*r-1)*scale**2
    n = isqrt(p.numerator // p.denominator)
    assert n*n <= p < (n+1)**2
    return Q(n + high, scale)


def tangent(high):
    return sum(w*(1/(2*h(r, not high)) - 1/r) for r,w in b.items() if r>1) + sum(
        w*(h(r, high == (w > 0))/2-r+1) for r,w in c.items() if r>1)


r0 = Q("1.27")
assert tangent(False) > 0
assert 1/r0 > 1/(2*h(r0, False))
b127 = tuple(tangent(t) / (1/r0 - 1/(2*h(r0, not t))) for t in (False, True))
assert Q(".274282195192168739") < b127[0] < b127[1] < Q(".274282195192168741")


def central(high):
    ans = b127[high]/h(r0, not high)
    ans += sum(w*(1/h(r, not high) if r>1 else -1/r) for r,w in b.items())
    ans += sum(w*(h(r, high == (w > 0))-1 if r>1 else -r) for r,w in c.items())
    return Q(".57")*ans


b57 = tuple(map(central, (False, True)))
assert Q(".137195403321634918") < b57[0] < b57[1] < Q(".137195403321634924")
for name, (lo, hi) in [("b127", b127), ("b57", b57)]:
    scale = 10**26
    print(name, (lo*scale//1, -(-hi*scale//1)), "/ 10^26")
