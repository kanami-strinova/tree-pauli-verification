"""Standalone boundary audit. Standard Python, no imports from the proof package.
For j>=5 the sum is over the random sample size S, not a thinning of
an HG draw. All probability bounds are integer or rational comparisons.
"""
from pathlib import Path
from math import comb, log2
from fractions import Fraction as F
from functools import lru_cache

def check(b, what):
    if not b:
        raise AssertionError(what)

def sorted_types():
    seq = list(map(int, (Path(__file__).parent/'inputs'/'walsh8_D30.txt').read_text().split()))
    check(sorted(seq)==list(range(1,128)), 'representatives')
    ages = {i:[] for i in range(2,11)}
    ages[9]=[255]; ages[10]=[0]
    for age in range(8,1,-1):
        for _ in range(1<<(8-age)):
            word=seq.pop(0)
            ages[age].extend([word,word^255])
    check(sorted(sum(ages.values(),[]))==list(range(256)), 'ages')
    out={3:set(),4:set(),5:set()}
    for h in range(1,256):
        for target in range(2):
            w2=[sum(1 if (h & x).bit_count()%2==target else -1 for x in group) for group in ages.values()]
            check(sum(w2)==0 and w2[0]%2==0, 'balance')
            for j in out:
                d2=sum(w2[:j-2])+sum(abs(w) for w in w2[j-2:])
                check(d2%2==0, 'integer threshold')
                out[j].add((64+w2[0]//2,d2//2))
    return out

@lru_cache(None)
def table(k, s):
    # x is the number of successes from the first s out of all 256 slots.
    # We choose k slots uniformly. The numerator is indexed by x.
    return [comb(s,x)*comb(256-s,k-x) for x in range(31)]

@lru_cache(None)
def mixed(n):
    # Count pairs consisting of a binary string of length n with s ones,
    # and a set of 128 slots with exactly i in the first s positions.
    # The common denominator is 2**n * C(256,128).
    acc=[0]*16
    for s in range(n+1):
        z=comb(n,s)
        for i,w in enumerate(table(128,s)[:16]):
            acc[i]+=z*w
    return acc

def maximize(j, types):
    # Stochastic order. A smaller k yields fewer hits on a fixed x-set.
    # A larger d increases both positive part and indicator.
    edge=[(k,d) for k,d in types if d>0 and not any(
        (p,q)!=(k,d) and p<=k and q>=d for p,q in types)]
    out=(F(0),)
    for k,d in edge:
        if j==3:
            z=F(sum(table(128,128)[:d]),comb(256,128))
            out=max(out,(z,0,k,d))
        elif j==4:
            a=table(128,64); b=table(k,128)
            num=sum(a[i]*b[l] for i in range(d) for l in range(d-i))
            out=max(out,(F(num,comb(256,128)*comb(256,k)),128,k,d))
        else:
            for x in range(257):
                n=256-x
                a=mixed(n); b=table(k,x)
                num=sum(a[i]*b[l]*(d-i-l) for i in range(d) for l in range(d-i))
                out=max(out,(F(num,comb(256,128)*comb(256,k)*(1<<n)),x,k,d))
    return out,len(edge)

def exp_lower(t):
    acc=v=F(1)
    for i in range(1,201):
        v=v*t/i
        acc+=v
    return acc

def audit():
    types=sorted_types()
    check(max(abs(k-64) for k,d in types[3])==14, 'age 2')
    for j,maxd,bits in [(3,30,60),(4,22,74),(5,16,62)]:
        check(max(d for _,d in types[j])==maxd, 'max threshold')
        (p,x,k,d),size=maximize(j,types[j])
        check(p*(1<<bits)<1, 'chain')
        print(j, 'types', len(types[j]), 'undominated',size, 'x k d',x,k,d,
              'minus log2(bound)',log2(p.denominator)-log2(p.numerator))
    ex,s=min((2*(F(127,2)+F(25*s,128))**2/
              (11+F(s*(256-s),256)+F((384-s)*(128+s),512)),s)
             for s in range(257))
    print('two branches',ex,'at',s)
    check(ex>64, 'two branches')
    for b in [8,9]:
        C=b+2; m=2**b
        M1=C*b**C*4*m
        M2=16*b**(2*C)*m*m
        if b==8:
            lim1,lim2=2**60,exp_lower(F(64))
        else:
            lim1,lim2=exp_lower(F(9*m,100)),exp_lower(F(15*m,100))
            check(2*(F(m,4)-F(m,14))**2/(F(3*m,5)+C+4)>=F(9*m,100),'chain 9')
            check(2*F(m-2,4)**2/(F(3*m,4)+C+1)>=F(15*m,100),'two branches 9')
        check(lim1>16*C*C*M1 and lim2>16*C*C*M2, 'LLL')
        print('b',b,'LLL safety factors at least',float(F(lim1,16*C*C*M1)),float(F(lim2,16*C*C*M2)))
    m=2**13
    check(2*(F(m,56)-F(1,2))**2/(1+F(m,8))>=F(m,210),'Walsh 13')
    check(exp_lower(F(m,210))>2**24,'Walsh union bound')
    print('PASS')
if __name__=='__main__':
    audit()
