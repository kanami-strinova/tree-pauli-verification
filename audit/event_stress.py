"""Adversarial checks of the deterministic event reduction, not a proof of LLL.
Build truncated windows with explicit activity masks. A marked error is checked
on all 3m rows by literal connected components with bit-parallel row operations.
"""
from collections import Counter
from functools import reduce
from operator import xor
from pathlib import Path
from random import Random

def audit(b):
    m=2**b; C=b+2; n=3*m; full=(1<<n)-1
    rng=Random(48293+b)
    filename={8:'walsh8_D30.txt',9:'walsh9_D36.txt'}.get(b,'walsh%d.txt'%b)
    seq=[0]+[int(x) for x in (Path(__file__).parent/'inputs'/filename).read_text().split()]
    assert sorted(seq)==list(range(m//2))
    words=[[m-1]*m, list(range(m))]
    for i in range(2,b+1):
        t=2**(b-i)
        words.append([v for x in seq[t:2*t] for v in (x,m-1-x)])
    words.extend([[m-1],[0]])
    assert sorted(sum(words[2:],[]))==list(range(m))
    root=[i for i,x in enumerate(words) for _ in x]
    def node(ages):
        label=[0]*n; masks=[]
        for j,x in enumerate(words):
            ids=[i for i,t in enumerate(ages) if t==j]
            assert len(ids)==len(x)
            masks.append(sum(1<<i for i in ids))
            rng.shuffle(ids)
            for i,u in zip(ids,x):label[i]=u
        kids=[[t+1 if (x>>r)&1 else 0 for x,t in zip(label,ages)] for r in range(b)]
        for a in kids:assert sorted(a)==root
        return masks,kids
    def nz(a):return sum(1<<i for i,x in enumerate(a) if x)
    def parity(words,h):return reduce(xor,(u for j,u in enumerate(words) if (h>>j)&1),0)
    # order v_C to v_0, port zero on the path
    v={};s={};a=root
    for i in range(C,-1,-1):
        z,arms=node(a)
        v[i]=z
        if i:
            s[i]=node(arms[1])
            a=arms[0]
    f=[nz(w) for w in arms]
    Z=[v[i][0] for i in range(C+1)]
    assert all((Z[i]&Z[i+1])==0 for i in range(C))
    # Explicit path component parities. An odd component rejects at its upper endpoint.
    def direct(h,path,side,extra=None):
        reject=Z[0]
        openbits=parity(f,h)
        for i in range(C+1):
            if i:
                z,children=s[i]
                childmark=full if side>>i&1 else 0
                if extra and extra[0]==i:
                    reject|=z[0]
                    childmark^=parity([nz(t) for t in children],extra[1])
                incoming=openbits
                branch=childmark&~z[0]
                reject|=(incoming|branch)&Z[i]
                openbits=incoming^branch
            if (path>>i)&1:openbits^=full
            openbits&=~Z[i]
        return full&~(reject|openbits)
    obs=Counter()
    def check(h,path,side,extra=None):
        E=direct(h,path,side,extra)
        F=parity(f,h)^(full if path&1 else 0)
        R=F^(full if path&2 else 0)
        assert (E&Z[0])==0 and not (E&v[0][1]&F)
        if side&2 or (extra and extra[0]==1):
            assert E.bit_count()<=m
            obs['sibling']+=1
            return
        assert not (E&v[0][2]&R)
        if extra:
            i,g=extra
            z,children=s[i]
            G=full&~(z[0]|(z[1]&(parity([nz(o) for o in children],g)^(full if side>>i&1 else 0))))
            assert G.bit_count()==3*m//2
            assert not E&~G
            obs['fork']+=1
            return
        j=min([i for i in range(2,C+1) if side>>i&1]+[i+1 for i in range(2,C) if path>>i&1]+[C+1])
        if j==2 or j>C:
            assert E.bit_count()<=m
            obs['near' if j==2 else 'local']+=1
            return
        Y=Z[j]; good1=v[0][1]&~F;good2=v[0][2]&~R
        assert not E&Y&(good1|good2)
        bias=[(R&v[0][i]).bit_count()*-1+len(words[i])/2 for i in range(2,C+1)]
        l=min(j-1,4)-1 if b==8 else 1
        D=sum(bias[:l])+sum(abs(x) for x in bias[l:])
        assert E.bit_count()<=m+D-(Y&(good1|good2)).bit_count()
        obs['chain-%d'%j]+=1
    for h in range(1,m):
        for j in range(2,C+1):
            for p in range(4):
                check(h,p,1<<j)
                if j>=3:check(h,p|(1<<(j-1)),0)
        for p in range(4):check(h,p,0)
    for _ in range(5000):
        h=rng.randrange(1,m); path=rng.randrange(1<<(C+1));side=rng.randrange(1<<C)<<1
        check(h,path,side)
        check(h,path,side,(rng.randrange(1,C+1),rng.randrange(1,m)))
    print('b',b,'all rows',n,'errors tested',sum(obs.values()), 'cases',dict(obs),flush=True)
if __name__=='__main__':
    for b in (8,9,10):audit(b)

