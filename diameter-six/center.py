"""Every radius-three tree of diameter six with a maximum-degree center.
Construct the exact optimum when d >= 7. Smaller d use degree4/5/6.json.
The input tuple is in arm order; counts within an arm may be unsorted.
"""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from collections import defaultdict
from functools import lru_cache
from degree4 import encode,check_dp
from subcubic import test,formula,size,graph,pauli

def parity(x):
    return x.bit_count()&1

def power(a,e,m,f):
    def mul(x,y):
        z=0
        while y:
            if y&1: z^=x
            y>>=1
            x<<=1
            if x>>m: x^=f
        return z
    z=1
    for _ in range(e): z=mul(z,a)
    return z

@lru_cache(None)
def box(m):
    f={3:0b1011,4:0b10011,5:0b100101}[m]
    a=[power(x,14 if m==4 else 3,m,f) for x in range(1<<m)]
    assert sorted(a)==list(range(1<<m))
    peak=max(abs(sum((-1)**parity((v&w)^(u&x)) for x,w in enumerate(a)))
             for v in range(1,1<<m) for u in range(1<<m))
    assert 2*peak<=1<<m
    return a,peak

def transform(x,n):
    assert n>=3 and 0<=x<1<<n
    out=k=0
    while n:
        m=n if n<=5 else 3
        out|=box(m)[0][(x>>k)&((1<<m)-1)]<<k
        n-=m
        k+=m
    return out

def colors(d):
    assert d>=7
    offsets=[(1,2,j) for j in range(3,d)]+[(1,3,5),(2,4,7 if d>7 else 6)]
    endpoints=defaultdict(list)
    vec={}
    for i in range(d):
        pivots={}
        for j,O in enumerate(offsets):
            v=sum(1<<((i+h)%d) for h in O)
            vec[i,j]=v
            assert v.bit_count()==3 and not (v>>i)&1
            for e in (v,v^(1<<i)): endpoints[e].append((i,j))
            while v and v.bit_length() in pivots: v^=pivots[v.bit_length()]
            assert v
            pivots[v.bit_length()]=v
        assert len(pivots)==d-1
    assert max(map(len,endpoints.values()))<=2
    label={}
    for edge in vec:
        if edge in label: continue
        todo=[edge]
        label[edge]=0
        while todo:
            a=todo.pop()
            for e in (vec[a],vec[a]^(1<<a[0])):
                for b in endpoints[e]:
                    if b==a: continue
                    if b not in label:
                        label[b]=1-label[a]
                        todo.append(b)
                    assert label[a]!=label[b]
    return vec,label

def quot(x,i,d):
    # Remove i and use the final coordinate of the remaining word as reference.
    z=(x&((1<<i)-1))|((x>>(i+1))<<i)
    if z>>(d-2): z^=(1<<(d-1))-1
    return transform(z,d-2)

def construct(T):
    d=len(T)
    assert d>=7 and sum(map(any,T))>=2
    assert all(0<=len(arm)<d and all(0<=c<d for c in arm) for arm in T)
    vec,label=colors(d)
    A=1<<(d-1)
    m=max(map(len,T))
    order=[sorted(range(len(arm)),key=lambda j:-arm[j]) for arm in T]
    rows=[]
    for r in range(1<<m):
        y=[sum(((r>>k)&1)<<j for k,j in enumerate(js)) for js in order]
        f=max([m]+[c for i,arm in enumerate(T) for j,c in enumerate(arm) if y[i]>>j&1])
        for _ in range(1<<(f-m)):
            rows.append([0,2*A-1,A>>f,y,{}])
    for x in range(2*A):
        y=[]
        z={}
        for i,arm in enumerate(T):
            if not arm:
                y.append(0)
            elif x>>i&1:
                y.append(sum((parity(x&vec[i,j])^label[i,j])<<j for j in range(len(arm))))
            else:
                y.append((1<<len(arm))-1)
                u=quot(x,i,d)
                for j,c in enumerate(arm):
                    if c: z[i,j]=parity(x&vec[i,j])|((u&((1<<(c-1))-1))<<1)
        rows.append([1,x,1,y,z])
    rows.sort(key=lambda r:-r[2])
    for i,arm in enumerate(T):
        for j,c in enumerate(arm):
            if not c: continue
            cap=A>>c
            loads=[0,0]
            for root,x,w,y,z in rows:
                if x>>i&1 and y[i]>>j&1:
                    q,r=divmod(loads[root],cap)
                    assert r+w<=cap
                    z[i,j]=(q<<1)|root
                    loads[root]+=w
            assert loads==[A//2,A//2]
    assert len(rows)==formula(T)
    return encode(T,rows)

def local(T,rows):
    ch,nb=graph(T)
    A=1<<(len(T)-1)
    assert sum(w for w,m in rows)==3*A
    assert len(set(m for w,m in rows))==len(rows)==formula(T)
    for v,ns in enumerate(nb):
        counts=defaultdict(int)
        for w,mask in rows:
            if mask>>v&1: counts[mask&ns]+=w
            else: assert mask&ns==ns
        assert len(counts)==1<<ns.bit_count()
        assert set(counts.values())=={2*A//len(counts)}

def examples():
    yield ((1,),(1,))+ ((),)*5
    yield ((2,),(3,))+ ((),)*5
    yield ((1,0),(0,2,1))+ ((),)*5
    yield ((4,),(4,))+ ((),)*5
    yield ((6,),(6,))+ ((),)*5
    yield ((6,2,4),(5,6),(1,4),(),(0,1),(),(4,))
    yield ((5,2),(6,1,0,4),(7,7),(3,),(),(),(),())
    yield ((8,),(8,),(8,),(7,4),(),(),(),(),())
    yield ((1,2,1,1,2),)*7

if __name__=='__main__':
    for k in (3,4,5): print('block',k,'permutation',box(k)[0],'Walsh peak',box(k)[1])
    for d in range(7,81): colors(d)
    print('independence and endpoint checks d=7..80')
    for T in examples():
        rows=construct(T)
        local(T,rows)
        assert check_dp(T,rows),T
        if size(T)<=20: assert test(T,rows),T
        print('d',len(T),'n',size(T),'s',len(rows),'DP + local ok'+(' Pauli nullspaces verified' if size(T)<=20 else ''),flush=True)
