"""Replay all three 11-square windows and audit the integer C++ constants.

Use python -I -B verify_all.py for the standard-library replay. Optional
--cxx g++ adds independent compile-time tests of all guard boundaries.
The original files verify.py and certify11.py are used without edits.
"""
import argparse
import ast
import itertools
import json
import os
import tempfile
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from variant import IDS, WIDE, WIDE_MIX, v, replay
from offset import KLIST, profile, verify as verify_offset

check = v.check
PRIMARY = {i:v.PARAM[i][-3:] for i in v.INDEX}
OTHER = dict(zip(IDS,map(tuple,WIDE)))
OUTER = (6,9,1,3,5,11,4,10)
INNER = (7,2,8)
ORDER = (7,6,9,2,1,3,5,8,11,4,10)


def source(name):
    raw = (HERE/name).read_text(encoding='utf-8-sig')
    return re.sub(r'\s+', '', re.sub(r'//[^\n]*','',raw))


def table(text,key,n,values):
    """Compare a literal C++ initializer with the independently built table."""
    marker = key+'['+str(n)+']={'
    check(text.count(marker) == 1, ('array declaration',key))
    initial = text.split(marker)[1].split('};',1)[0]
    def emit(t):
        if isinstance(t,int):
            return str(t)
        return '{'+','.join(emit(x) for x in t)+'}'
    check(initial.rstrip(',') == ','.join(emit(x) for x in values), ('array entries',key))


def integer(expr,k):
    """Read only integer arithmetic used by the offset header, without eval."""
    def read(x):
        if isinstance(x,ast.Constant) and type(x.value) is int:
            return x.value
        if isinstance(x,ast.Name) and x.id=='k':
            return k
        if isinstance(x,ast.UnaryOp) and isinstance(x.op,ast.USub):
            return -read(x.operand)
        if isinstance(x,ast.BinOp):
            a,b=read(x.left),read(x.right)
            if isinstance(x.op,ast.Add):
                return a+b
            if isinstance(x.op,ast.Sub):
                return a-b
            if isinstance(x.op,ast.Mult):
                return a*b
            if isinstance(x.op,ast.Div):
                check(a>=0 and b>0,'integer division')
                return a//b
        raise ArithmeticError(('unexpected expression',expr))
    return read(ast.parse(expr,mode='eval').body)


def audit():
    base = source('funnel.hpp')
    wide = source('funnel_wide.hpp')
    off = source('funnel_offset.hpp')
    table(base,'window',12,[(0,)*6]+[v.PARAM[i][1:] for i in v.INDEX])
    table(base,'outer_id',8,OUTER)
    table(base,'inner_id',3,INNER)
    table(base,'ordered_id',11,ORDER)
    table(wide,'width',12,[(0,)*3]+[OTHER[i] for i in v.INDEX])
    cases = re.findall(r'case(\d+):return\{([^}]+)\};',off)
    check(len(cases)==8,'offset case count')
    for k in KLIST:
        actual = {int(i):tuple(integer(x,k) for x in text.split(',')) for i,text in cases}
        check(actual == profile(k),('directed bounds',k))

    # Verify the safety margins in the written integer comparisons.
    checks = [
        (base,['constwided=dx*1000-1;',
               'returna*1000000>=(x-d)*n&&b*1000000<=(x+d)*n;',
               'constwidelimit=(wide(w.da)*57295-1)*DEG;',
               'if(y>=-limit&&y+width<=limit)returntrue;']),
        (wide,['constwidelimit=(wide(r.a)*57295-1)*DEG;',
               'if(y>=-limit&&y+span<=limit)returntrue;']),
        (off,['all=(bits(1)<<19)-1;', 'bounds(id,50+10*r)',
              'returnwide(a)*(a>=0?57296:57295)+1;',
              'returnwide(a)*(a>=0?57295:57296)-1;',
              'angle>=angle_lower(h.a0)*DEG&&angle+span<=angle_upper(h.a1)*DEG',
              'left<(wide(h.x0)*1000+1)*N||right>(wide(h.x1)*1000-1)*N||',
              'low<(wide(h.y0)*1000+1)*N||high>(wide(h.y1)*1000-1)*N',
              'if(id==6||id==8||id==9||!wanted)returnwanted;']),
    ]
    for text,pieces in checks:
        for part in pieces:
            check(part in text,('constant or bound changed',part))
        check('turn=wide(360000000)*DEG;' in text and
              'x=(wide(lo)+wide(90*q)*DEG)*1000000-wide(w.angle)*DEG;' in text,
              'frame arithmetic')
        check('((x+turn/2)%turn+turn)%turn-turn/2;' in text,
              'angle normalization')
        check('a=c;b=d;c=-v;d=-u;' in text,'quarter-turn update')
        check('N<=1000000' in text and 'DEG<=1000000' in text,'denominators')
    check(tuple(50+10*r for r in range(19)) == KLIST,'mask indexing')
    check((v.PI*v.F('57.295')).hi < 180 < (v.PI*v.F('57.296')).lo,
          'radian conversion')
    print('PASS C++ centers, nominal angles, tolerances, label order,',
          '19 directed tables and angular conversion factors')


def limits(i,ds):
    x,y,p=v.PARAM[i][1:4]
    l,r,b,t,a,c=ds
    low=0 if i==7 else p+1+max(a*57295,a*57296)
    high=0 if i==7 else p-1+min(c*57295,c*57296)
    return (x+1000*l+1,x+1000*r-1,y+1000*b+1,y+1000*t-1,low,high)


def compile_tests(compiler):
    """Exercise the real C++ functions, including the exact maximal integer boxes."""
    out=['#include "funnel_wide.hpp"', '#include "funnel_offset.hpp"']
    def emit(i,ds,fn,bit=None):
        args=limits(i,ds)
        def test(actual,ok):
            call=fn+'<1000000,1000000>('+','.join(map(str,(i,*actual)))+')'
            if bit is not None:
                call='('+call+'&'+str(bit)+'u)'
            out.append('static_assert('+call+('!=0' if ok else '==0')+');')
        test(args,True)
        for j in range(6):
            b=list(args)
            b[j]+=1 if j%2 else -1
            test(b,False)
        if i!=7:
            x,y,z,w,l,h=args
            for q in range(1,4):
                x,y,z,w=z,w,-y,-x
                s=90000000*q-360000000
                test((x,y,z,w,l+s,h+s),True)
    for i in v.INDEX:
        for widths,fn in ((PRIMARY,'funnel11::fits'),(OTHER,'wide11::fits')):
            emit(i,tuple(itertools.chain.from_iterable((-x,x) for x in widths[i])),fn)
    for r,k in enumerate(KLIST):
        for i,ds in profile(k).items():
            emit(i,ds,'offset11::mask',1<<r)
    with tempfile.TemporaryDirectory(prefix='window-cxx-') as tmp:
        env=dict(os.environ,TMP=tmp,TEMP=tmp,TMPDIR=tmp)
        command=[compiler,'-std=c++17','-fsyntax-only','-Wall','-Wextra','-pedantic',
                 '-I',str(HERE),'-x','c++','-']
        subprocess.run(command,cwd=tmp,env=env,input=('\n'.join(out)+'\n').encode('ascii'),
                       check=True)
    print('PASS',len(out)-2,'compile-time endpoint, rejection and quarter-turn tests')


def run():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--cxx',help='also compile boundary checks, e.g. g++')
    cli.add_argument('--headers-only',action='store_true',help='skip the three proof replays')
    args=cli.parse_args()
    v.setup(v.root())
    audit()
    if args.cxx:
        compile_tests(args.cxx)
    if not args.headers_only:
        data=json.loads((HERE/'witness.json').read_text(encoding='utf8'))
        v.verify_linear(data['linear'])
        for sg in (1,-1):
            v.verify_main(sg,data[str(sg)])
        replay('wide',WIDE,WIDE_MIX)
        data=json.loads((HERE/'offset.json').read_text(encoding='utf8'))
        margin=min(verify_offset(q,data[str(q)]) for q in KLIST)
        print('PASS',len(KLIST),'eight-square exclusions, margin >',v.decimal(margin,8))
        print('PASS all three window proofs')


if __name__=='__main__':
    run()

