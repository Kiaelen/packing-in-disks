"""Independent rational check of the sine table dumped by audit224_fast --angles."""
from fractions import Fraction
from math import factorial
from subprocess import check_output

Q = 90*1024
D, S = 10**17, 10**9

def atan(d,n):
    return sum(Fraction((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n))

# Even and odd numbers of terms give respectively lower and upper bounds.
L = 16*atan(5,14) - 4*atan(239,15)
H = 16*atan(5,15) - 4*atan(239,14)
if not (3141592653 < L*S < H*S < 3141592654):
    raise ValueError('Machin interval')
P = (L*D)//1
if not (P < L*D < H*D < P+1):
    raise ValueError('unexpected decimal crossover')

den = factorial(23) * D**23
coeff = [(-1)**(n//2) * (factorial(23)//factorial(n)) * D**(23-n)
         for n in range(21,0,-2)]

def enclosure(x, lower):
    # With common denominator 23! * D^23 these are exact partial sums
    # at x/D of degrees 23 (lower) and 21 (upper).
    a = -1 if lower else 0
    b = x*x
    for c in coeff:
        a = a*b+c
    return a*x

def verify_angles(exe):
    rows = check_output([str(exe.resolve()),'--angles']).splitlines()
    if len(rows)!=Q+1:
        raise ValueError('table size')
    width = 0
    for j, row in enumerate(rows):
        i,l,h = map(int,row.split())
        if i!=j or not 0 <= l <= h <= S:
            raise ValueError((j,i,l,h))
        width = max(width,h-l)
        if i==Q:
            if h!=S:
                raise ValueError('last endpoint')
            continue
        x,y = P*i//(2*Q), ((P+1)*i+2*Q-1)//(2*Q)
        if 2*y>P:
            raise ValueError('monotonicity')
        if not (l*den <= enclosure(x,True)*S <= enclosure(y,False)*S <= h*den):
            raise ValueError(('Taylor enclosure',i,l,h))
    return f'PASS Machin bounds and all {Q+1:,} sine intervals, maximum width {width}/{S}'
