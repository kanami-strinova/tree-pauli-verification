"""Finite checks of grafting.md. Standard Python 3.11+, assertions enabled.
Tests the algebra of the extension, not the probability argument or the long
cycle template. All connected labelled bases on 2, 3, 4 vertices are tried;
each root gets its own new two-edge path. For every possible Pauli setting
and every activity pattern on the new sites, check all lifted compatible
indices and each extra closed-component indicator against the full graph.
"""
from fractions import Fraction as F
from itertools import product,combinations

def parity(n): return n.bit_count()&1

def compatible(a,x,nx,ny):
    # nx and ny disjoint; remaining sites have axis Z.
    return (x&~(nx|ny))==0 and (a&nx)==0 and ((a^x)&ny)==0

def neighbor_vector(adj,x):
    return sum(parity(v&x)<<i for i,v in enumerate(adj))

def connected(adj):
    s=1
    while True:
        t=s
        for i,v in enumerate(adj):
            if (s>>i)&1: t|=v
        if s==t: return s==(1<<len(adj))-1
        s=t

def rows(adj):
    n=len(adj)
    Ax=[neighbor_vector(adj,x) for x in range(1<<n)]
    for axes in product(range(3),repeat=n):
        X,Y=[sum(1<<i for i,a in enumerate(axes) if a==t) for t in (1,2)]
        yield X,Y,[x for x in range(1<<n) if compatible(Ax[x],x,X,Y)]

def test(n):
    edges=list(combinations(range(n),2))
    counts=[0,0,0]
    for sel in range(1<<len(edges)):
        adj=[0]*n
        for i,(u,v) in enumerate(edges):
            if (sel>>i)&1:
                adj[u]|=1<<v
                adj[v]|=1<<u
        if not connected(adj):continue
        counts[0]+=1
        full=[adj[i]|(1<<(i+n)) for i in range(n)]
        full.extend((1<<i)|(1<<(i+2*n)) for i in range(n))
        full.extend(1<<(i+n) for i in range(n))
        parity_cache=[neighbor_vector(full,x) for x in range(1<<(3*n))]
        for X,Y,space in rows(adj):
            for f,g in product(range(1<<n),repeat=2):
                counts[1]+=1
                # roots are bits [0,n), first children [n,2n), leaves [2n,3n)
                newY=(Y^(f&(X|Y))) | ((f&(X^Y^g))<<n) | ((g&f)<<(2*n))
                newX=(X|Y|(f<<n)|(g<<(2*n)))^newY
                for x in space:
                    h=x|((x&f)<<n)|((x&f&g)<<(2*n))
                    assert compatible(parity_cache[h],h,newX,newY)
                    counts[2]+=1
                for i in range(n):
                    a=1<<i
                    if (f&a) and not ((X|Y)&a): # closed child component
                        h=(a<<n)|((a&g)<<(2*n))
                    elif (g&a) and not (f&a): # closed leaf component
                        h=a<<(2*n)
                    else:
                        continue
                    assert compatible(parity_cache[h],h,newX,newY)
                    counts[2]+=1
    print(n,'base vertices; connected bases, cases, checked indices:',counts)

def constants():
    def f(a,d,p):
        return p*a*d+(F(1,3)-p)*(a+d-2*a*d)/2+(1-a)*(1-d)/6
    top=max(f(a,d,p) for a,d in product([F(0),F(15,16)],repeat=2)
            for p in [F(0),F(1,3)])
    assert top==F(451,1536)<F(1,3)-F(1,32)
    assert 2**40>100*40**2*1536*42
    assert F(2**17,2*32*32*2)==32
    print('maximum expectation bound',top)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Please run without -O')
    constants()
    for n in range(2,5):test(n)
