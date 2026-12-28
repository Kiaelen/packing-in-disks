"""Replay the final moving-frame certificates and audit their C++ headers.

Use python -I -B expanded.py. Optionally pass --cxx g++ for boundary tests.
The default invocation runs stability.py first, including the earlier proofs.
Use --supplement-only after a separate run of stability.py.
"""
from pathlib import Path
import sys
import argparse
import os
import tempfile
import subprocess
import itertools
import re

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import verify_all as prior
import stability
import cross
import distal
import away
from variant import IDS, v

WINDOWS = [('cross',cross.CROSS),('distal',distal.DISTAL)]


def check_symmetric(name,widths):
    reference = prior.source('funnel_wide.hpp')
    text = prior.source('funnel_'+name+'.hpp')
    d = dict(zip(IDS,widths))
    prior.table(text,'width',12,[(0,0,0)]+[d[i] for i in v.INDEX])
    def omit_values(s):
        return re.sub(r'width\[12\]=\{[^;]+;', 'width[12]={};',s)
    v.check(omit_values(text)==omit_values(reference.replace('wide11',name+'11')),
            ('unexpected change in C++ comparison',name))
    print('PASS',name,'literal widths and identical guard code')


def check_directed():
    text=prior.source('funnel_away.hpp')
    v.check(set(away.AWAY)==set(IDS)-{6,8,9},'directed labels')
    prior.table(text,'width',12,[away.AWAY.get(i,(0,)*6) for i in range(12)])
    for expression in [
        'if(id==6||id==8||id==9)returntrue;',
        'constautow=funnel11::window[id];constautoh=width[id];',
        'turn=wide(360000000)*DEG;',
        'constwidespan=(wide(hi)-lo)*1000000;',
        'for(intq=0;q<(id==7?1:4);++q){',
        'x=(wide(lo)+wide(90*q)*DEG)*1000000-wide(w.angle)*DEG;',
        'angle=((x+turn/2)%turn+turn)%turn-turn/2;',
        'left=a*1000000-wide(w.x)*N;',
        'right=b*1000000-wide(w.x)*N;',
        'low=c*1000000-wide(w.y)*N;',
        'high=d*1000000-wide(w.y)*N;',
        'if(left>=(wide(h.x0)*1000+1)*N&&right<=(wide(h.x1)*1000-1)*N&&'
        'low>=(wide(h.y0)*1000+1)*N&&high<=(wide(h.y1)*1000-1)*N){',
        'if(id==7)returnlo==0&&hi==0;',
        'if(angle>=offset11::angle_lower(h.a0)*DEG&&'
        'angle+span<=offset11::angle_upper(h.a1)*DEG)returntrue;',
        'a=c;b=d;c=-v;d=-u;',
    ]:
        v.check(expression in text,('directed guard',expression))
    v.check('N<=1000000' in text and 'DEG<=1000000' in text,'denominators')
    print('PASS directed widths, labels and integer comparisons')


def compile_tests(compiler):
    lines=[]
    def emit(name,i,ds):
        def test(actual,ok):
            args=','.join(map(str,(i,*actual)))
            fn=name+'11::fits<1000000,1000000>('+args+')'
            lines.append('static_assert('+('' if ok else '!')+fn+');')
        if ds is None:
            test((-1,1,-1,1,-1,1),True)
            return
        a=prior.limits(i,ds)
        test(a,True)
        for k in range(6):
            b=list(a)
            b[k]+=1 if k%2 else -1
            test(b,False)
        if i!=7:
            x,y,z,w,l,h=a
            for q in range(1,4):
                x,y,z,w=z,w,-y,-x
                s=90000000*q-360000000
                test((x,y,z,w,l+s,h+s),True)
    for name,widths in WINDOWS:
        lines.append('#include "funnel_'+name+'.hpp"')
        for i,width in zip(IDS,widths):
            emit(name,i,tuple(itertools.chain.from_iterable((-x,x) for x in width)))
    lines.append('#include "funnel_away.hpp"')
    for i in IDS:
        emit('away',i,away.AWAY.get(i))
    with tempfile.TemporaryDirectory(prefix='window-cxx-') as tmp:
        env=dict(os.environ,TMP=tmp,TEMP=tmp,TMPDIR=tmp)
        subprocess.run([compiler,'-std=c++17','-fsyntax-only','-Wall','-Wextra','-pedantic',
                        '-I',str(HERE),'-x','c++','-'],cwd=tmp,env=env,
                       input=('\n'.join(lines)+'\n').encode('ascii'),check=True)
    print('PASS',len(lines)-len(WINDOWS)-1,'compile-time boundary checks')


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--cxx')
    cli.add_argument('--supplement-only',action='store_true')
    args=cli.parse_args()
    if args.supplement_only:
        v.setup(v.root())
        prior.audit()
    else:
        stability.run()
    for name,widths in WINDOWS:
        check_symmetric(name,widths)
    check_directed()
    cross.replay()
    distal.replay()
    away.replay()
    if args.cxx:
        compile_tests(args.cxx)
    print('PASS all final supplemental windows')


if __name__=='__main__':
    main()
