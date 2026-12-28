"""Small construction tests. Python 3, standard library only.
Only the construction counts use integer geometry. Printed ratios are illustrative.
"""
from math import isqrt, pi, sqrt
from fractions import Fraction as F

def rows(r2, t, m=64):
    # Row centers j + t/m. Columns within each row are centered independently.
    assert m % 2 == 0 and 0 <= t <= m//2
    r2 = F(r2)
    assert r2 >= 0
    limit = isqrt(r2.numerator//r2.denominator)+1
    result = []
    for j in range(-limit, limit+1):
        far = abs(m*j+t)+m//2
        width2 = (4*r2.numerator*m*m)//r2.denominator - 4*far*far
        if width2 >= m*m:
            k = isqrt(width2)//m
            assert F(k*k,4)+F(far*far,m*m) <= r2 < F((k+1)**2,4)+F(far*far,m*m)
            result.append(k)
    return result

def best(r2):
    return max((sum(a), -i, a) for i in range(33) for a in [rows(r2,i)])

print("Radius squared, best count sampled, shift, row lengths")
for r2 in (F(9,2), F(2214,1000)**2, F(221565,100000)**2, F(4999999,1000000), F(5)):
    count, neg_i, a = best(r2)
    print(r2,count,F(-neg_i,64),a)
assert rows(F(9,2),0)==[3,4,3] and rows(F(5),32)==[2,4,4,2]

print("R    N_rows    row waste/R   chord integral/R   averaged row waste/R")
for R in (5,10,20,40,80,160,320):
    count = best(R*R)[0]
    # Integral of floor(2 sqrt(R^2-y^2)) via superlevel lengths
    span = [sqrt(4*R*R-k*k) for k in range(1,2*R+1)]
    I = pi*R*R-sum(span)
    loss = sum(min(1,x) for x in span)
    print(f"{R:3d} {count:8d} {(pi*R*R-count)/R:11.6f} {I/R:15.6f} {(I+loss)/R:21.6f}")

# Elementary bounds in the chord argument, only sanity checks.
assert F(1,4)-F(3,36)==F(1,6)
assert 4*18*18*21 >= 25*100  # 2*a - 6 >= 4 at R = 18, h = 2R/5
assert F(1,2) < F(3,4)**2    # 1/4 + sqrt(2)/2 < 1
assert pi/6 > F(1,3)         # angle gap > 1/3 mod pi/2
assert F(2,5)+F(3,36)<F(1,2)
assert 4*(11+3)*(3+3)+1 == 337
assert 3*4*337*2*10 == 80880 < 81000
assert F(3,28*18**3)>F(1,81000)

def lattice_count(R,u):
    def column(j):
        return isqrt(max(0,4*((64*R)**2-(64*j+u-32)**2)))//64
    return sum(column(j) for j in range(-R-1,R+2))-column(0)

for R in range(1,41):
    for u in range(33):
        if sum(rows(R*R,u)) != lattice_count(R,u):
            raise ArithmeticError((R,u))
print("PASS 1320 row-to-lattice comparisons")
