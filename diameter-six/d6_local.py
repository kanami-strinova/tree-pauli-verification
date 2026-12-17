"""Minimum support under local constraints on radius-three trees.
T is a tuple of arms, each arm a tuple of leaf counts per second-level vertex.
"""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from itertools import accumulate
from collections import Counter

def constants(T):
    a=1<<(len(T)-1)
    b=[1<<len(arm) for arm in T]
    c=[[1<<k for k in arm] for arm in T]
    B=max(b)
    M=max(a,B,*(z for row in c for z in row))
    return a,b,c,B,M

def good(t,b,c):
    L={i for i,r in enumerate(b) if r>t}
    h=[sum(z>t for z in row) for row in c]
    H={i for i,r in enumerate(h) if r}
    if L&H: return 0
    return min(2*t>>len(L|H),*(t>>h[i] for i in H)) if H else (2*t>>len(L))

def formula(T):
    a,b,c,B,M=constants(T)
    size=2*a+B
    t=a
    while t<M:
        size+=2*t-good(t,b,c)
        t*=2
    t=B
    while t<M:
        size+=t-(t>>max(sum(z>t for z in row) for row in c))
        t*=2
    return size

def construct(T):
    a,b,c,B,M=constants(T)
    d=len(T)
    C=[max([1,*row]) for row in c]
    def demand(i,y): return max([1]+[r for j,r in enumerate(c[i]) if (y>>j)&1])
    orders=[sorted(range(b[i]),key=lambda y:demand(i,y)) for i in range(d)]
    rows=[]
    for t in range(B):
        Y=[orders[i][t*b[i]//B] for i in range(d)]
        F=max([B]+[demand(i,y) for i,y in enumerate(Y)])
        rows.extend([0,2*a-1,M//F,Y,{}] for _ in range(F//B))
    left=[M//a]*(2*a)
    t=a
    while t<=M:
        weight=M//t
        need=good(t,b,c)-(2*M-sum(left))//weight
        for x in range(2*a):
            if not need: break
            if any((b[i] if (x>>i)&1 else C[i])>t for i in range(d)): continue
            take=min(need,left[x]//weight)
            left[x]-=take*weight
            need-=take
            rows.extend([1,x,weight,[r-1 for r in b],{}] for _ in range(take))
        assert need==0
        t*=2
    assert not sum(left) and len(rows)==formula(T)
    rows.sort(key=lambda r:-r[2])
    def packed(group,n):
        load=0
        cap=M//n
        for r in group:
            k=load//cap
            load+=r[2]
            assert load<=(k+1)*cap
            yield r,k
        assert load==M
    for i in range(d):
        for r,k in packed((r for r in rows if r[0] and (r[1]>>i)&1),b[i]):
            r[3][i]=orders[i][k]
        for j,z in enumerate(c[i]):
            for e in [0,1]:
                for r,k in packed((r for r in rows if (r[1]>>i)&1==e and (r[3][i]>>j)&1),z):
                    r[4][i,j]=k
    return rows,M

def verify(T,global_test=False):
    rows,M=construct(T)
    parent=[0]
    for arm in T:
        i=len(parent)
        parent.append(0)
        for k in arm:
            j=len(parent)
            parent.extend([i]+[j]*k)
    n=len(parent)
    neighborhoods=[Counter() for v in parent]
    adj=[[] for v in parent]
    for v,p in enumerate(parent[1:],1): adj[v].append(p); adj[p].append(v)
    seen=set()
    if global_test:
        full=(1<<(1<<n))-1
        bits=[full//((1<<(1<<v))+1)<<(1<<v) for v in range(n)]
        counts=[0]*(M.bit_length()+2)
    assert sum(r[2] for r in rows)==3*M
    for root,x,weight,y,z in rows:
        active=[root]
        for i,arm in enumerate(T):
            active.append((x>>i)&1)
            for j,k in enumerate(arm):
                active.append((y[i]>>j)&1)
                leaves=z.get((i,j),(1<<k)-1)
                active.extend((leaves>>h)&1 for h in range(k))
        mask=tuple(active)
        assert mask not in seen
        seen.add(mask)
        for v,h in enumerate(active):
            if h: neighborhoods[v][tuple(active[p] for p in adj[v])]+=weight
            else: assert all(active[p] for p in adj[v])
        if global_test:
            ok=full-1
            par=[bits[v] if a else 0 for v,a in enumerate(active)]
            for v in range(n-1,-1,-1):
                if v and active[parent[v]]: par[parent[v]]^=par[v]
                else: ok&=~par[v]
            k=weight.bit_length()-1
            while ok:
                counts[k],ok=counts[k]^ok,counts[k]&ok
                k+=1
    for v,k in enumerate(neighborhoods):
        assert len(k)==1<<len(adj[v]) and all(w*len(k)==2*M for w in k.values())
    if global_test:
        top=M.bit_length()-1
        if any(counts[top+1:]) or any(counts[top]&x for x in counts[:top]):
            return False
    return True

def parts(n,f):
    if not n: yield ()
    for z in range(1,min(f,n)+1):
        for tail in parts(n-z,z): yield (z-1,)+tail

def trees(N):
    arms=[(k,(arm)) for k in range(1,N-3) for arm in parts(k-1,k)]
    def rec(budget,s,T,count):
        if count>=2: yield T
        for i in range(s,len(arms)):
            k,arm=arms[i]
            if k>budget: break
            yield from rec(budget-k,i,T+(arm,),count+int(any(arm)))
    yield from rec(N-1,0,(),0)

if __name__=='__main__':
    stats=Counter(); gaps=Counter()
    for T in trees(16):
        n=1+sum(1+len(arm)+sum(arm) for arm in T)
        status=verify(T,n<=12)
        stats[n]+=1
        if not status: gaps[n]+=1
    print('local support and neighborhoods',sorted(stats.items()),'sum',sum(stats.values()))
    print('global violations of this specific greedy ordering through n=12',sorted(gaps.items()))
    for T in [((1,),(1,)), ((2,),(1,)), ((2,),(2,)), ((3,),(3,)), ((4,4),(4,)), ((3,3,3),(3,),())]:
        print(T,formula(T))
