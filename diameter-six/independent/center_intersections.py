"""Independent exact intersection checks on all maximal arms for d=7,8,9.
The finite field blocks are copied as integer images from the generator log.
No run-time import of the generator, local bound or spectrum checker.
"""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from itertools import product
from collections import defaultdict

BOX={
    3:[0,1,3,4,5,6,7,2],
    4:[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8],
    5:[0,1,8,15,10,31,23,4,26,25,3,6,9,30,5,20,14,18,22,12,24,16,21,27,2,28,11,19,13,7,17,29]
}

def transform(v,n):
    if n<=5:return BOX[n][v]
    return BOX[3][v%8]+8*transform(v//8,n-3)

def parity(v):return v.bit_count()%2

def xor_columns(columns):
    out=[0]
    for c in columns:out.extend(w^c for w in out[:])
    return out

def check(d):
    # Bit m is present in a subset iff pattern x=m lies in it.
    N=1<<d
    U=(1<<N)-1
    X=[sum(((x>>j)&1)<<x for x in range(N)) for j in range(d)]
    F=xor_columns(X)
    G=[]
    for i in range(d):
        # Quotient by the two-point fibers after fixing coordinate i to zero.
        J=[j for j in range(d) if j!=i]
        def val(x):
            q=sum(((((x>>j)^(x>>J[-1]))&1)<<r) for r,j in enumerate(J[:-1]))
            return transform(q,d-2)
        G.append(xor_columns([sum(((val(x)>>k)&1)<<x for x in range(N))
                          for k in range(d-2)]))
    edges={}
    incidence=defaultdict(list)
    for i in range(d):
        R=[(1,2,k) for k in range(3,d)]+[(1,3,5),(2,4,6 if d==7 else 7)]
        masks=[]
        for k,offsets in enumerate(R):
            h=sum(1<<((i+t)%d) for t in offsets)
            masks.append(h)
            edges[i,k]=h
            for v in (h,h^(1<<i)):incidence[v].append((i,k))
        assert len(set(xor_columns(masks)))==1<<(d-1)
    assert max(map(len,incidence.values()))<=2
    # Test BOTH colors for any edge, without assuming a particular coloring.
    CT=CS=0
    arm={}
    for a,h in edges.items():
        i=a[0]
        for color in (0,1):
            T=X[i]&(F[h]^(U if color else 0))
            assert 4*T.bit_count()==N
            E=(T|((U^X[i])&(U^F[h])),T|((U^X[i])&F[h]))
            assert all(2*e.bit_count()==N for e in E)
            arm[a,color]=(T,E)
    for a,h in edges.items():
        i=a[0]
        for b,r in edges.items():
            j=b[0]
            if j==i:continue
            shared=bool({h,h^(1<<i)}&{r,r^(1<<j)})
            for c,e in product(range(2),repeat=2):
                if c==e and shared:continue
                T,E=arm[a,c];Q,H=arm[b,e]
                assert (T&Q).bit_count()*16<=N
                assert (T&X[j]).bit_count()*8==N
                assert all((v&w).bit_count()*4<=N for v,w in product(E,H))
                assert all((T&w).bit_count()*8<=N for w in H)
                assert all((v&X[j]).bit_count()*4==N for v in E)
                CT+=1
            # Test all ordinary leaf parities on the i-th edge. Complementing
            # the accepted parity reverses the sign of the centered statistic.
            M=U^X[i]
            for g in G[i][1:]:
                for u in (0,F[h]):
                    S=(g^u)&M
                    assert 4*S.bit_count()==N
                    n=(S&X[j]).bit_count()
                    for color in (0,1):
                        Q=arm[b,color][0]
                        # Units here are numbers of x, so 1/16 of total mass
                        # corresponds to N/32 points of the active-root cube.
                        assert 16*abs(2*(S&Q).bit_count()-n)<=N
                        CS+=1
    print('d',d,'affine intersections',CT,'ordinary centered inequalities',CS)

if __name__=='__main__':
    for n,b in BOX.items():
        assert sorted(b)==list(range(1<<n))
        peak=max(abs(sum(1-2*parity((z&r)^(x&u)) for x,z in enumerate(b)))
                   for r in range(1,1<<n) for u in range(1<<n))
        assert 2*peak<=1<<n
        print('block',n,'Walsh peak',peak)
    for d in (7,8,9):check(d)
