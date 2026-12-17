"""Exact test on a finite cofinal set of subcubic trees with diameter six."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from itertools import combinations_with_replacement, permutations
from pathlib import Path
from collections import Counter
import json, random, sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'tools'))
from d6_local import formula
from check_five import accepted, bit_columns

def shapes(D=3):
    arms=[t[::-1] for k in range(D) for t in combinations_with_replacement(range(D),k)]
    for d in range(2,D+1):
        for T in combinations_with_replacement(arms,d):
            if sum(map(any,T))>=2:
                yield T

def embeds(T,U):
    if len(T)>len(U): return False
    return any(all(len(x)<=len(y) and all(a<=b for a,b in zip(x,y))
                   for x,y in zip(T,Q)) for Q in permutations(U,len(T)))

def size(T): return 1+sum(1+len(x)+sum(x) for x in T)

def maximal(all_shapes):
    bycost={}
    for T in sorted(all_shapes,key=size,reverse=True):
        group=bycost.setdefault(formula(T),[])
        if not any(embeds(T,U) for U in group):
            group.append(T)
    return bycost

def graph(T):
    ch=[[]]
    def append(p):
        v=len(ch)
        ch[p].append(v)
        ch.append([])
        return v
    for arm in T:
        x=append(0)
        for c in arm:
            y=append(x)
            for _ in range(c): append(y)
    nb=[0]*len(ch)
    for u,children in enumerate(ch):
        for v in children:
            nb[u]|=1<<v
            nb[v]|=1<<u
    return ch,nb

def pauli(nb,m):
    return ''.join('XY'[(z&m).bit_count()%2] if m>>v&1 else 'Z' for v,z in enumerate(nb))

def test(T,rows):
    ch,nb=graph(T)
    n=len(nb)
    full,columns=bit_columns(n)
    counts=[0]*sum(w for w,_ in rows).bit_length()
    assert sum(w for w,_ in rows)%3==0
    M=sum(w for w,_ in rows)//3
    assert len(rows)==len(set(m for w,m in rows))==formula(T)
    for w,m in rows:
        assert w>0 and not w&(w-1) and 0<m<(1<<n)
        hit=accepted(n,nb,pauli(nb,m))
        k=w.bit_length()-1
        while hit:
            counts[k],hit=counts[k]^hit,counts[k]&hit
            k+=1
    assert sum((x&1)<<k for k,x in enumerate(counts))==3*M
    allowed=full^1
    best=0
    for bits in reversed(counts):
        best=2*best
        if bits&allowed:
            best+=1
            allowed &= bits
    return best==M

def search(T,seed,tries):
    rng=random.Random(seed)
    ch,nb=graph(T)
    n=len(nb)
    M=1<<(max(z.bit_count() for z in nb)-1)
    if M==2: weights=[1]*6
    else: weights=[2]*(3*M-formula(T))+[1]*(2*formula(T)-3*M)
    assert sum(weights)==3*M
    N=len(weights)
    indices=list(range(N))
    def divide(g,k):
        rng.shuffle(g)
        g.sort(key=lambda i:-weights[i])
        size=sum(weights[i] for i in g)//k
        if weights[g[0]]>size: return None
        labels=list(range(k))
        rng.shuffle(labels)
        bag={}
        used=0
        for i in g:
            bag[i]=labels[used//size]
            used+=weights[i]
        return bag
    for r in range(1,tries+1):
        m=[0]*N
        ng=rng.randrange(sum(w==2 for w in weights)+1)
        rootset=[i for i in indices if (i<ng or (weights[i]==1 and i<weights.count(2)+M-2*ng))]
        if sum(weights[i] for i in rootset)!=M: continue
        for i in indices:
            if i not in rootset: m[i]|=1
        ok=True
        for v,kids in enumerate(ch):
            if not kids: continue
            parts=[[],[]] if v else [[]]
            for i in indices:
                if m[i]>>v&1: parts[(m[i]&nb[v]).bit_count()].append(i)
                else: m[i]|=sum(1<<u for u in kids)
            for part in parts:
                z=divide(part,1<<len(kids))
                if z is None:
                    ok=False
                    break
                for i,mask in z.items():
                    for j,u in enumerate(kids): m[i]|=((mask>>j)&1)<<u
            if not ok: break
        if ok and len(set(m))==N and test(T,list(zip(weights,m))):
            return r,list(zip(weights,m))
    return tries,None

def main():
    trees=list(shapes())
    groups=maximal(trees)
    print('counts by local lower bound',sorted(Counter(map(formula,trees)).items()))
    f=here/'subcubic.json'
    if '--find' in sys.argv:
        certs=[]
        for k,group in sorted(groups.items()):
            for j,T in enumerate(group):
                r,rows=search(T,k*1000+j,20000)
                print(k,T,r,rows,flush=True)
                certs.append((T,rows))
        f.write_text(json.dumps(certs))
    certs={tuple(map(tuple,T)):rows for T,rows in json.loads(f.read_text())}
    assert set(certs)=={t for L in groups.values() for t in L}
    for T,rows in certs.items():
        assert test(T,rows),T
    print('full-spectrum checks', len(certs), sum((1<<size(t))-1 for t in certs),'nonzero syndromes')
    for T in trees:
        assert any(embeds(T,U) and formula(T)==len(rows) for U,rows in certs.items())
    print('all',len(trees),'nonisomorphic trees covered')
if __name__=='__main__': main()
