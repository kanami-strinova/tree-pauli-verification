"""Finite sanity checks for regularnotes.tex, pp. 3-7. Python 3.11+, no packages."""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial, prod


def matchings(sockets):
    if not sockets:
        yield ()
        return
    i = sockets[0]
    for k in range(1,len(sockets)):
        for rest in matchings(sockets[1:k]+sockets[k+1:]):
            yield ((i,sockets[k]),)+rest


def pair_count(n):
    return prod(range(1,n,2))


def verify_pairing(degrees):
    n = sum(degrees)
    pairs = list(matchings(tuple(range(n))))
    assert len(pairs)==pair_count(n)
    cross = [p for p in pairs if all(i<n//2<=j for i,j in p)]
    assert len(cross)==factorial(n//2)
    assert len(cross)*comb(n,n//2)==len(pairs)*2**(n//2)
    for k in range(n//2+1):
        assert sum(all((i<2*k)==(j<2*k) for i,j in p) for p in pairs)==pair_count(2*k)*pair_count(n-2*k)
        assert sum(all((i<k)==(j<n//2+k) for i,j in p) for p in cross)*comb(n//2,k)==len(cross)

    def verify_source(a):
        # Compare independent enumeration of all partner words to the count
        # in the factorial formula, for EVERY attained ordered word.
        counts=Counter()
        for p in pairs:
            b=[None]*n
            for i,j in p:
                b[i],b[j]=a[j],a[i]
            counts[tuple(b)]+=1
        for b,num in counts.items():
            tab=Counter(zip(a,b))
            expected=1
            for (x,y),m in tab.items():
                assert tab[y,x]==m and (x!=y or m%2==0)
                if x<y:
                    expected*=factorial(m)
                elif x==y:
                    expected*=pair_count(m)
            assert num==expected
        return len(counts)

    total=0
    for labels in product(range(4),repeat=len(degrees)):
        a=tuple(x for x,t in zip(labels,degrees) for _ in range(t))
        total+=verify_source(a)
    print('PASS pairing',degrees,'matchings',len(pairs),'source/partner tables',total)


def gf2rank(vectors):
    piv={}
    for x in vectors:
        while x:
            i=x.bit_length()
            if i not in piv:
                piv[i]=x
                break
            x^=piv[i]
    return len(piv)


def peel(adj,diag,space):
    live=0
    for x in space:
        live|=x
    initial=live
    n=len(adj)
    active=lambda: [i for i in range(n) if (live>>i)&1]
    isolated=0
    while True:
        assert all(((adj[i] & x).bit_count()^((diag&x)>>i))&1==0 for x in space for i in active())
        leaves=[i for i in active() if (adj[i]&live).bit_count()<=1]
        if not leaves:
            break
        i=leaves[0]
        nb=adj[i]&live
        old=len(space)
        if nb:
            assert diag&(1<<i)
            diag^=nb
        else:
            isolated+=1
        live^=1<<i
        space={x&live for x in space}
        assert old==len(space) or (not nb and old==2*len(space))
    def excess(mask):
        return sum((x&mask).bit_count() for i,x in enumerate(adj) if mask>>i&1)//2-mask.bit_count()
    assert excess(live)==excess(initial)+isolated
    return live


def check_projection(n):
    tests=0
    edges=list(combinations(range(n),2))
    for g in range(1<<len(edges)):
        adj=[0]*n
        for e,(i,j) in enumerate(edges):
            if g>>e&1:
                adj[i]|=1<<j
                adj[j]|=1<<i
        for diag in range(1<<n):
            a=[row^((diag>>i&1)<<i) for i,row in enumerate(adj)]
            sol={x for x in range(1<<n) if all((row&x).bit_count()%2==0 for row in a)}
            assert len(sol)==1<<(n-gf2rank(a))
            # All restrictions by zero or one linear equation.
            for space in {frozenset(x for x in sol if (x&c).bit_count()%2==0) for c in range(1<<n)}:
                core=peel(adj,diag,space)
                on_core={x&core for x in space}
                vanish={x for x in space if x&core==0}
                assert len(vanish)*len(on_core)==len(space)
                assert peel(adj,diag,vanish)==0
                tests+=1
    print('PASS projection and leaf elimination',n,'vertices,',tests,'subspaces')


def check_loss():
    # Every independent set of four coordinates, after up to two extra equations.
    forms=range(16)
    count=0
    for E in product(forms,repeat=2):
        loss=gf2rank(E)
        for subset in range(16):
            cols=[1<<i for i in range(4) if subset>>i&1]
            assert gf2rank([*E,*cols])-loss>=len(cols)-loss
            count+=1
        if loss==2:
            # A quotient class can unite at most 1+loss standard unit vectors.
            for c in forms:
                same=sum(gf2rank([*E,c^(1<<i)])==loss for i in range(4))
                assert same<=loss+(gf2rank([*E,c])>loss)
    print('PASS restricted coordinate ranks',count)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify_pairing((2,2,3,3))
    verify_pairing((2,2,2,4))
    check_projection(4)
    check_projection(5)
    check_loss()
