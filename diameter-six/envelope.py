"""Maximal diameter-six profiles by degree bound D, without enumerating every tree."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from subcubic import *
from math import comb
from functools import lru_cache

def count(D):
    # Subtract profiles with no deep arm and exactly one deep arm.
    m=comb(2*D-1,D)
    return sum(comb(m+d-1,d)-comb(D+d-1,d)-(m-D)*comb(D+d-2,d-1) for d in range(2,D+1))

def canon(T):
    return tuple(sorted((tuple(sorted(x,reverse=True)) for x in T),key=lambda x:(len(x),x[::-1])))

def add(T,D):
    if len(T)<D: yield canon(T+((),))
    for i,x in enumerate(T):
        if i and T[i-1]==x: continue
        def update(z): return canon(T[:i]+(z,)+T[i+1:])
        if len(x)<D-1: yield update(x+(0,))
        for j,k in enumerate(x):
            if k<D-1 and (not j or k!=x[j-1]):
                yield update(x[:j]+(k+1,)+x[j+1:])

def envelopes(D):
    # All maximal profiles have every arm length and every leaf count at least min(a,b).
    for d in range(2,D+1):
        a=d-1
        for b in range(1,D):
            t=min(a,b)
            pairs=[(p,c) for p in range(t,b+1) for c in range(t,D)]
            for data in combinations_with_replacement(pairs,d):
                if data[-1][0]!=b: continue
                h=max(c for p,c in data)
                if max(a,b,h)!=D-1: continue
                # The first leaf count of a longest arm bounds lambda_1 only.
                maxima=tuple(max(c for p,c in data if p>j) for j in range(b))
                for rest in combinations_with_replacement(range(t,h+1),b-1):
                    lam=(h,)+rest[::-1]
                    if any(x>y for x,y in zip(lam,maxima)): continue
                    yield canon(tuple(tuple(min(m,c) for m in lam[:p]) for p,c in data))

def frontier(D):
    @lru_cache(maxsize=200000)
    def f(T): return formula(T)
    for T in envelopes(D):
        k=f(T)
        if all(f(U)>k for U in add(T,D)): yield T

def all_frontiers(D):
    return [T for e in range(2,D+1) for T in frontier(e)]

if __name__=='__main__':
    for D in range(2,int(sys.argv[1])+1):
        L=list(frontier(D))
        print('D',D,'trees <= D',count(D),'maximal with exact D',len(L),sorted(Counter(map(formula,L)).items()),flush=True)
        assert len(set(L))==len(L)
        if D<=4:
            brute={t for g in maximal(shapes(D)).values() for t in g}
            assert brute==set(all_frontiers(D)),(brute-set(all_frontiers(D)),set(all_frontiers(D))-brute)
        (here/f'frontier{D}.json').write_text(json.dumps(L))
