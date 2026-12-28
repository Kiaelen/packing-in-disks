"""Rebuild the input products and verify each stage's local evidence.

The executable driver creates a new private directory on every run. This module
checks a stage in that directory, without making a stand-alone exclusion claim.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from re import fullmatch
from struct import unpack_from, iter_unpack
import sys

N = 8192
# File, exponent, signed boxes, raw tests, after chains, retained, SHA-256.
COVERS = (
    ('z214-10-4.dat', 4, 88, 5324000, 23487, 7767,
     'ca88e28faa57208b7d6a9e0bf8548833db79ba38a920eebbca32e51586dfe9b0'),
    ('z214-10-5.dat', 5, 254, 451344, 52761, 32505,
     '62b01a46ddd7c283445b17b3b8bb684158978b83122ec92fd1cbb79c25e5c7b5'),
    ('z214-10-6.dat', 6, 688, 1978368, 328284, 137980,
     'ad31e6baa37803b0f6d3e5c9db93e3def64114e91c8abead1e671c1b9c6845ca'),
    ('z214-10-7.dat', 7, 1732, 8539936, 2439259, 571517,
     'f8ec5f70d71618488e8560354aad0e46ff9ff3ee3745b621949e6a4582ba1a91'),
    ('target224-0-10-8.dat', 8, 2744, 35840288, 11469619, 192893,
     '24524796e44bb1672a3e5f2ff450833b8e69a364baf4fb1d2c47f2ff08bd0122'),
    ('strong224-0-10-8.dat', 8, 868, 192893, 192893, 10194,
     '763c62099b2a5ace75c39488859c4ab4730b37d1c6c5b75bc63142c2a26f1184'),
    ('strong224-1-10-9.dat', 9, 0, 166512, 67863, 0,
     'af5570f5a1810b7af78caf4bc70a660f0df51e42baf91d4de5b2328de0e83dfc'),
)
STAGES = ((0,1,2,3),(4,),(5,),(6,))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def viable(a,b,c,d):
    # Signed y-intervals never straddle zero. Take the least possible |y|
    # and then the least x satisfying x >= |y| in this rectangle.
    y=max(c,-d)
    x=max(a,y)
    return x<=b and 25*x<=21*N and x*x+y*y<=N*N


def digest(root,idx):
    name,_,n,_,_,m,h=COVERS[idx]
    p=root/name
    check(p.is_file() and not p.is_symlink(),f'missing output {name}')
    check(p.stat().st_size==8+16*(n+m),f'length mismatch in {name}')
    check(sha256(p.read_bytes()).hexdigest()==h,f'digest mismatch in {name}')


def read(root,idx):
    digest(root,idx)
    name,lev,n,_,_,m,h=COVERS[idx]
    data=memoryview((root/name).read_bytes())
    check(sha256(data).hexdigest()==h and unpack_from('<ii',data)==(n,m),'header or digest')
    width=N>>lev
    boxes=list(iter_unpack('<iiii',data[8:8+16*n]))
    for k,(a,b,c,d) in enumerate(boxes):
        check(0<=a<b<=N and -N<=c<d<=N and b-a==d-c==width,'coordinate bounds')
        check(a%width==c%width==0 and viable(a,b,c,d),'grid or wedge')
        check(boxes[k^1]==(a,b,-d,-c) and (k%2==0)==(c>=0),'reflection pairing')
    check(len(set(boxes))==n,'duplicate rectangle')
    triples=[]
    for i,j,k,mask in iter_unpack('<iiii',data[8+16*n:]):
        check(mask==2 and j%2==0 and 0<=min(i,j,k) and max(i,j,k)<n,'indices or mask')
        triples.append((i,j,k))
    check(len(set(triples))==len(triples)==m,'duplicate or missing triples')
    return boxes,triples


def ancestry(idx,old,new):
    if idx==0:
        # Every retained box is an admissible dyadic root cell by read().
        return
    if idx==6:
        check(new==([],[]),'terminal cover must be empty')
        return
    width=N>>COVERS[idx-1][1]
    lookup={q:k for k,q in enumerate(old[0])}
    parent=[]
    for a,b,c,d in new[0]:
        x=a//width*width
        y=c//width*width
        parent.append(lookup.get((x,x+width,y,y+width),-1))
    prev=set(old[1])
    for i,j,k in new[1]:
        check((parent[i],parent[j],parent[k]) in prev,'retained triple has no parent')


def count_children(q,idx,roles,i):
    a,b,c,d=q
    if idx==5:
        return 1
    w,h=b-a,d-c
    if idx==6 and ((roles[i]|roles[i^1])==1 or
                   (roles[i]==4 and not roles[i^1] and d<=-N//4)):
        w//=2
    elif idx==6 and roles[i]==4 and not roles[i^1] and c>=N//4:
        h//=2
    else:
        w//=2
        h//=2
    return sum(viable(x,x+w,y,y+h) for x in range(a,b,w) for y in range(c,d,h))


def batches(idx,old):
    """Independently predict batch boundaries and raw Cartesian product counts."""
    if idx==0:
        w=N>>4
        n=sum(viable(a,a+w,c,c+w) for a in range(0,N,w) for c in range(-N,N,w))
        check(n==220,'signed root count')
        return [(0,n**3//2)]
    boxes,triples=old
    # Interleave digits by a lookup table. Stable sorting breaks ties by prior index.
    digits=[sum(((j>>k)&1)<<(6*k) for k in range(10)) for j in range(1024)]
    key=[(digits[a//16]<<1)+digits[(c+N)//16] for a,b,c,d in boxes]
    order=sorted(triples,key=lambda t:(key[t[0]]<<4)+(key[t[2]]<<2)+key[t[1]])
    budget=(4300 if idx<=3 else 3200)//(2 if idx==5 else 8)
    cap=50000 if idx<=3 else (38000,90000,78000)[idx-4]
    result=[]
    start=0
    while start<len(order):
        seen=set()
        end=start
        while end<len(order) and end-start<cap:
            seen.update(i//2 for i in order[end])
            if len(seen)>budget:
                break
            end+=1
        check(end>start,'batch with no parents')
        roles=Counter()
        block=order[start:end]
        for a,b,c in block:
            roles[a]|=1
            roles[b]|=2
            roles[c]|=4
        sizes={i:count_children(boxes[i],idx,roles,i) for i in roles}
        tests=sum(sizes[a]*sizes[b]*sizes[c] for a,b,c in block)
        result.append((end,tests))
        start=end
    return result


def numbers(pattern,line):
    m=fullmatch(pattern,line.strip())
    if m:
        return tuple(map(int,m.groups()))


def check_level(lines,idx,old):
    name,lev,_,tests,chains,retained,h=COVERS[idx]
    expected=batches(idx,old)
    check(sum(total for _,total in expected)==tests,'raw enumeration count')
    kept=post=coarse=fine=0
    for at,tested in expected:
        nt=nc=None
        inputs=outputs=blocks=caps=0
        for line in lines:
            trial=numbers(r'[\d.]+s tested (\d+), left (\d+)',line)
            if trial:
                check(nt is None,'extra group')
                nt,nc=trial
                continue
            row=numbers(r'pre \d+ coarse \d+ kept (\d+)/(\d+) [\d.]+s cuts (\d+) => (\d+), iterations \d+',line)
            if row is None and idx<=3:
                z=numbers(r'pre \d+ coarse \d+ [\d.]+s cuts (\d+) => (\d+), iterations \d+',line)
                if z:
                    row=(0,0,*z)
            if row:
                check(nt is not None and row[0]+row[1]<=row[3]<=row[2],'cut accounting')
                coarse+=row[0]
                fine+=row[1]
                inputs+=row[2]
                outputs+=row[3]
                blocks+=1
                continue
            cap=numbers(r'capped (\d+) ops \d+',line)
            if cap:
                check(cap==(0,),'unexpected final iteration cap')
                caps+=1
                continue
            end=numbers(r'level (\d+) parents (\d+)/(\d+) cumulative (\d+)',line)
            if end:
                break
        else:
            raise ValueError('incomplete stage log')
        check(nt==tested and nt>=nc==inputs and blocks==caps>0,'unprocessed block')
        post+=nc
        kept+=outputs
        check(end==(lev,at,len(old[1]),kept),'parent coverage or cumulative count')
    check(post==chains and kept==retained,'stage totals')
    check((coarse,fine)==((2644,190249) if idx==4 else (0,0)),'deferred totals')
    print(f'checked {name}: {len(expected)} batches, {tests} tested, {chains} after chains, {kept} retained')
    print(f'SHA-256 {h}')


def verify(root,stage):
    indices=STAGES[stage-1]
    rows=(root/f'stage{stage}.log').read_text(encoding='utf8').splitlines()
    check(rows and rows[-1]==f'completed 224 checkpoint stage {stage}','missing completion')
    lines=iter(rows[:-1])
    old=read(root,indices[0]-1) if indices[0] else ([],[])
    for idx in indices:
        new=read(root,idx)
        ancestry(idx,old,new)
        check_level(lines,idx,old)
        old=new
    check(not list(lines),'trailing stage output')


if __name__=='__main__':
    check(len(sys.argv)==2 and sys.argv[1] in ('1','2','3','4'),'expected stage number 1..4')
    verify(Path.cwd(),int(sys.argv[1]))
