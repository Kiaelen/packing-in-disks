"""Shared routines for additional certified windows. The original is unchanged."""
import importlib.util
import sys
from pathlib import Path
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('wide_base',HERE/'verify.py')
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
IDS = (7,2,8,6,9,1,3,5,11,4,10)

WIDE = [
    [45,125,0], [55,45,30], [25,50,45], [110,160,105], [60,160,80],
    [75,145,85], [105,155,105], [35,65,60], [145,150,100],
    [75,110,85], [45,100,40],
]
WIDE_MIX = [
    (F('.50628094634'), F('-.47084536523')),
    (F('.63260531263'), F(0)),
]


def switch(widths,mix):
    v.check(len(widths) == len(IDS), 'wrong dimension')
    for i,bounds in zip(IDS,widths):
        for k,x in enumerate(bounds):
            v.check(x >= 0 and (i != 7 or k != 2 or x == 0), 'box widths')
            v.L[i,k] = F(x,1000)
        v.check(v.L[i,2] <= F(1,4), 'angle range')
    v.check(v.L[7,1] <= F(1,8), 'slider')
    v.MIX = mix



def replay(name,widths,mix):
    """Apply the same proof to different bounds and two new transverse weights."""
    import json
    switch(widths,mix)
    data = json.loads((HERE/(name+'.json')).read_text(encoding='utf8'))
    v.verify_linear(data['linear'])
    for sg in (1,-1):
        v.verify_main(sg,data[str(sg)])
    print('PASS',name,'window at R_*')


if __name__ == '__main__':
    v.setup(v.root())
    replay('wide',WIDE,WIDE_MIX)

