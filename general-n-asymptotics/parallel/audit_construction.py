"""Independent check of the band integration, given confirmed packet scores.

This checks all 29,639 rational slope pairs without using C++ intermediate
formulas. It does not regenerate or attest individual packet scores.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys

S = Path(__file__).resolve().parent.parent / 'construction'
P = 10**8
N = 10**9
def direction(q, k):
    t = F(k, q)
    return (1-t*t)/(1+t*t),2*t/(1+t*t)

def check(path,H,Q,cap):
    lines=path.read_text(encoding='utf-8-sig').splitlines()
    run=positive=lost=0
    for i,line in enumerate(lines[:-1],1):
        p,score,gain,cumulative=map(int,line.split())
        assert p==i
        L=direction(2*Q,2*p-1)
        M=direction(2*Q,2*p)
        R=direction(2*Q,2*p+1)
        assert L[1]<M[1]<R[1] and M[0]>=F(1,10)
        s=M[1]/M[0]
        val=F(score,H*P)
        bottom=(M[1]-L[1])*val + (H+1)*(L[0]-M[0])
        top=(R[1]-M[1])*(val+2*H*s) - (H-1)*(M[0]-R[0])
        floors=max(0,int(2*N*bottom))+max(0,int(2*N*top))
        assert 0<=gain<=floors
        assert cumulative==run+gain
        lost+=floors-gain
        run+=gain
        positive+=gain>0
    p=len(lines)-1
    assert p+1>=Q or direction(2*Q,2*(p+1))[0]<F(1,10)
    assert lines[-1].startswith(f'H={H} Q={Q} cap={cap} positive={positive} witnesses=')
    assert lines[-1].endswith(f'gain_ticks={run} waste_ticks={3*N-run}')
    print(f'PASS {p} pairs, {positive} positive, G={run}, W={3*N-run}, lost ticks={lost}')
    print('Trace SHA-256',sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    if len(sys.argv)==1:check(S/'replay64.log',64,32768,24)
    else:check(Path(sys.argv[1]),*map(int,sys.argv[2:]))
