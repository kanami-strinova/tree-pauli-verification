"""Cross-check the entire diameter-six frontier using partial collections of arms.
Only JSON is read. No imports of the main generator, formula, or its helper code.
"""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
from math import comb
import json
import sys

ROOT=Path(__file__).resolve().parents[1]

def grow(a,D):
    if len(a)<D-1:
        yield (0,)+a
    for j,v in enumerate(a):
        if v<D-1 and (j+1==len(a) or a[j+1]!=v):
            yield a[:j]+(v+1,)+a[j+1:]

def record(a,D,d):
    # For exponent k, the first field encodes -log2(blocked-root cap);
    # second field encodes -log2(active-root cap/2), infinity D+1.
    # Each field uses unary bits so that max becomes OR.
    caps=forced=0
    for k in range(D-1):
        free=(len(a)<=k)
        h=sum(z>k for z in a)
        allowed_on=free
        allowed_off=(h==0)
        on=(1<<(D-1-h)) if free else 0
        off=(1<<(D-1)) if allowed_off else 0
        blocked=D-on.bit_length() if on else D+1
        # on + off in units of 2^{1-D}.
        if k>=d-1:
            active=D+1-(on+off).bit_length() if (on+off) else D+1
            if not (allowed_on and allowed_off): forced|=1<<k
        else: active=0
        caps |= (((1<<blocked)-1) | (((1<<active)-1)<<(D+1))) << (2*k*(D+1))
    return caps,forced

def enumerate_maxima(D,d):
    arms=[a for p in range(D) for a in combinations_with_replacement(range(D),p)]
    info={a:record(a,D,d) for a in arms}
    bigger={a:tuple(set(info[b] for b in grow(a,D))) for a in arms}
    keep=[a for a in arms if info[a] not in bigger[a]]
    packed=[(a,*info[a],tuple(r^info[a][0] for r,f in bigger[a] if f==info[a][1])) for a in keep]
    all_bits=(1<<(D+1))-1
    def score(caps,F,d):
        # Total cost = 3*2^{D-1} minus weighted admissible masses at all smaller thresholds.
        total=3<<(D-1)
        for k in range(D-1):
            b=(caps&all_bits).bit_count(); caps>>=D+1
            u=(caps&all_bits).bit_count(); caps>>=D+1
            if b<=D: total-=(1<<k)>>b
            if k>=d-1 and u<=D:
                total-=(2<<k)>>max(u,F[k])
        return total
    def test(seq,caps):
        T=tuple(packed[i][0] for i in seq)
        if sum(bool(a and a[-1]) for a in T)<2: return
        if d<D and all(len(a)<D-1 and (not a or a[-1]<D-1) for a in T):return
        F=[sum((packed[i][2]>>k)&1 for i in seq) for k in range(D-1)]
        s=score(caps,F,d)
        if d<D and score(caps,F,d+1)==s:return
        for i in set(seq):
            a,_,f,_=packed[i]
            for z,y in bigger[a]:
                new=[f0+((y^f)>>k&1) for k,f0 in enumerate(F)]
                w=score(caps|z,new,d)
                assert w>=s
                if w==s:return
        yield T,s

    def extend(seq,start,caps,forbid):
        if len(seq)==d:
            yield from test(seq,caps)
            return
        for i in range(start,len(packed)):
            a,z,f,extra=packed[i]
            U=caps|z
            constraints=forbid+extra
            if any((m&U)==m for m in constraints):continue
            yield from extend(seq+(i,),i,U,constraints)
    return extend((),0,0,())

def canonical(T):
    return tuple(sorted((tuple(sorted(a)) for a in T),key=lambda a:(len(a),a)))

def verify(D):
    got={}
    for d in range(2,D+1):
        for T,s in enumerate_maxima(D,d):
            assert T not in got
            got[T]=s
    f=ROOT/f'frontier{D}.json'
    if D<=6 or f.is_file():
        raw=json.loads(f.read_bytes())
        expect={canonical(T) for T in raw}
        assert len(expect)==len(raw) and set(got)==expect,(D,len(got),len(expect),list(set(got)^expect)[:3])
        print(f.name, len(raw), 'profile keys verified')
    # Profile comparisons are required through D=6 and certificate comparisons for D=5..7.
    cert_file=ROOT/f'degree{D}.json'
    if 5<=D<=7:
        cert=json.loads(cert_file.read_bytes())
        matches={canonical(T):len(rows) for T,rows in cert if rows}
        assert len(matches)==len(cert) and matches==got,(D,len(got),len(matches))
        print(cert_file.name, len(cert), 'profile keys and support counts verified')
    m=comb(2*D-1,D)
    trees=sum(comb(m+d-1,d)-comb(D+d-1,d)-(m-D)*comb(D+d-2,d-1)
              for d in range(2,D+1))
    print('trees with maximum degree at most',D,trees)
    print('max degree',D,'maximal',len(got),'by center degree',sorted(Counter(map(len,got)).items()),
          'by support',sorted(Counter(got.values()).items()),flush=True)
    return len(got)

if __name__=='__main__':
    for D in range(2,int(sys.argv[1]) + 1 if len(sys.argv)>1 else 8):
        verify(D)
