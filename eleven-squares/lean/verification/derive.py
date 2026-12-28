"""Optional provenance for the rational Lean constants, using certify11.py.

The contact model starts from the Packing Arena coordinates credited to
Yanis Gomes for Kovacic's arrangement. New constants are rotated, expanded,
and rounded from the solution of that model.
https://raw.githubusercontent.com/Darkstorme697/PackingArena-Verify/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json
https://creativecommons.org/licenses/by/4.0/
"""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import sys
sys.stdout.reconfigure(encoding='utf-8')
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'checks'/'eleven'))
from certify11 import root, layout, INDEX, GROUP
x = root()
z, a, r = layout(x, F('-0.35'))
D = 10**28
target = F('2.213866846133286448840043')
factor = 1+F(1,10**26)
def axis(i):
    if i not in GROUP:
        return 1,0,1
    t = x[21+GROUP[i]].mid().limit_denominator(10**15)
    v,u = t.numerator,t.denominator
    p,q,w = u*u-v*v,2*u*v,u*u+v*v
    g = gcd(p,q,w)
    return p//g,q//g,w//g
def data(i):
    u,v,w=axis(i)
    c,d=(b.mid() for b in z[i])
    A = round((u*c+v*d)/w*factor*D)
    B = round((u*d-v*c)/w*factor*D)
    return (u,v,w,A,B)

table=[data(i) for i in INDEX]
def bound(p):
    u,v,d,a,b=p
    if u*u+v*v != d*d:
        raise ArithmeticError('nonunit axis')
    return F((2*abs(a)+D)**2+(2*abs(b)+D)**2,4*D*D)
def proj(p,e,s):
    u,v,d,a,b=p
    A,B=e[0]*u+e[1]*v,e[1]*u-e[0]*v
    return F(2*(A*a+B*b)+s*D*(abs(A)+abs(B)),2*D*d)
def best(p,q):
    out=[]
    for u,v,d in (p[:3],q[:3]):
        for e in [(u,v),(-u,-v),(v,-u),(-v,u)]:
            out.append((proj(q,e,-1)-proj(p,e,1))/d)
    return max(out)
mins=min(best(p,q) for i,p in enumerate(table) for q in table[i+1:])
slack=target**2-max(map(bound,table))
print('minimum gap',mins)
print('minimum squared radius slack',slack)
if min(mins,slack) <= 0:
    raise ArithmeticError('strict witness check')
source=(Path(__file__).resolve().parents[1]/'ElevenData.lean').read_text(encoding='utf-8').splitlines()
for k,(u,v,d,a,b) in enumerate(table):
    line='  | %s => ⟨%d,%d,%d,%d,%d⟩'%((str(k) if k<10 else '_'),u,v,d,a,b)
    if line not in source:
        raise ArithmeticError('witness table mismatch for square '+str(k+1))
if f'def D : ℤ := {D}' not in source or f'def B : ℤ := {int(target*D)}' not in source:
    raise ArithmeticError('witness denominators or thresholds differ')
print('PASS eleven regenerated entries match the Lean data')
print('D and threshold',D,int(target*D))

