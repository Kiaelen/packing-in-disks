"""A directed eight-square exclusion near the second low-angle cluster."""
import importlib.util
import json
from pathlib import Path
from fractions import Fraction as F
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from variant import v
from stability import bounded_sum, DELTA

AWAY = {
    7: (-45,55,-125,125,0,0),
    2: (-55,65,-60,40,-15,15),
    1: (-60,55,-110,75,-20,20),
    3: (-10,55,-90,10,-10,10),
    5: (-60,10,65,180,-150,-45),
    11: (-55,55,-50,50,-100,-30),
    4: (-65,-14,-50,50,-90,-45),
    10: (-45,65,-150,-64,-12,12),
}


def profile(k):
    v.check(k in (-1,1),'case')
    d=AWAY.copy()
    z=list(d[3])
    v.check(z[2]<-40<z[3],'partition')
    z[3 if k<0 else 2]=-40
    d[3]=tuple(z)
    return d


# Preserve the original module and re-use its projection and support checks.
spec=importlib.util.spec_from_file_location('away_offset',HERE/'offset.py')
q=importlib.util.module_from_spec(spec)
spec.loader.exec_module(q)
q.profile=profile


def replay():
    data=json.loads((HERE/'away.json').read_text(encoding='utf8'))
    for k in (-1,1):
        row=data[str(k)]
        bounded_sum(row)
        margin=q.verify(k,row)
        v.check(margin>F('1.01')*DELTA,'wall perturbation')
        print('PASS directed case',k,'margin >',v.decimal(margin,8))


if __name__=='__main__':
    v.setup(v.root())
    replay()
