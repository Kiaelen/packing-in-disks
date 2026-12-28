"""A further enlargement of the second neighborhood."""
from pathlib import Path
import json
from fractions import Fraction as F
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from cross import affine, matrix, switch, v, IDS

DISTAL = [
    [45,125,0], [55,45,45], [25,50,45], [140,210,130], [75,195,105],
    [75,145,85], [105,155,105], [35,65,60], [145,150,100],
    [75,135,85], [45,100,40],
]
DISTAL_MIX = [
    (F('.42170207596'), F('-.45518244509')),
    (F('.56394659005'), F(0)),
]


def replay():
    switch(DISTAL,DISTAL_MIX)
    data=json.loads((HERE/'distal.json').read_text(encoding='utf8'))
    affine(data['linear'],v.linear_cases())
    for sg in (1,-1):
        matrix(sg,data[str(sg)])
    print('PASS further expanded second window, assuming stability.py')


if __name__=='__main__':
    v.setup(v.root())
    replay()
