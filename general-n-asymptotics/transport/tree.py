"""Bounds in units of pi/2 for the ordered tree recurrence, using integers.

The boundary jumps are given as nonnegative integer numerators summing
to 4*den. Terminals must be in cyclic order, with integer coordinates.
The step field need not be the normal field of the test polygon.
"""
from math import isqrt
from fractions import Fraction
from itertools import product


def bounds(pts, jumps, den, grid=8, precision=10**7):
    """Enclose F_g/q. grid is the number of mesh steps per coordinate unit."""
    n = len(pts)
    if not (n >= 2 and len(jumps) == n and sum(jumps) == 4*den
            and all(type(x) is int and x >= 0 for x in jumps)
            and all(type(x) is int and x > 0 for x in (den, grid, precision))
            and all(len(p)==2 and all(type(a) is int for a in p) for p in pts)):
        raise ValueError("Invalid input")
    pts = [(grid*x,grid*y) for x,y in pts]
    axes = [range(min(xs),max(xs)+1) for xs in zip(*pts)]
    vertices = list(product(*axes))
    ids = {p:i for i,p in enumerate(vertices)}
    def dist(a, b):
        return isqrt(precision**2 * sum((x-y)**2 for x,y in zip(a,b)))
    table = [[dist(x,y) for x in vertices] for y in vertices]
    costs = {}
    for size in range(1,n):
        for i in range(n-size):
            j = i+size-1
            r = sum(jumps[i:j+1]) % den
            w = min(r,den-r)
            if size == 1:
                costs[i,j] = [w*d for d in table[ids[pts[i]]]]
                continue
            splits = [(costs[i,k],costs[k+1,j]) for k in range(i,j)]
            best = [min(a[t]+b[t] for a,b in splits) for t in range(len(vertices))]
            costs[i,j] = [min(u+w*d for u,d in zip(best,row)) for row in table]
    value = Fraction(costs[0,n-2][ids[pts[-1]]],den*precision*grid)
    # The covering radius is <= 1/grid. Each of 2n-3 edge lengths
    # was rounded down by less than 1/(grid*precision), weight <= 1/2.
    return (max(Fraction(0),value-Fraction(3*(n-2),2*grid)),
            value+Fraction(2*n-3,2*precision*grid))


if __name__ == "__main__":
    square = [(0,0),(1,0),(1,1),(0,1)]
    examples = [(square,[1]*4,1,0),
                (square,[3,1,3,1],2,1),
                (square[:2],[7,9],4,Fraction(1,4))]
    for pts,jumps,den,answer in examples:
        lo,hi = bounds(pts,jumps,den)
        if not lo<=answer<=hi or hi-answer>Fraction(1,10**6):
            raise ArithmeticError((lo,hi,answer))
        print("PASS F_g/q", lo, "<=", answer, "<=", hi)
