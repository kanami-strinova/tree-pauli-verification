"""Python 3.11+. Exact checks for pp. 9-11 and a second ring check.
No large instance of the probabilistic gluing is constructed here.
"""
from fractions import Fraction as F
from itertools import product, combinations
from cycle12 import schedule

if not __debug__:
    raise RuntimeError("Run without -O")

def expectation(A,D,p,eta):
    c=1+3*eta
    return p*A*D+(F(1,3)-p)*(A*(c-D)+D*(c-A))/2+(c-A)*(c-D)/6

def joint():
    third=F(1,3)
    corners=list(product((F(0),F(31,32)),(F(0),F(1)),(F(0),third)))
    assert max(expectation(*x,0) for x in corners)==F(31,96)
    # The excess over 1/3 + eta is convex in eta, so check both ends.
    for eta in (0,F(1,100)):
        assert max(expectation(*x,eta) for x in corners)<third+eta-F(1,100)
        for t,p in product([F(0),F(1,32)],[F(0),third]):
            u=t+3*eta
            assert u<=F(1,16)
            assert p*(1-t)+2*(third-p)*u+(third+p)*u/3<=third+eta
    # Sparse union bound: use e<11/4 in all three places.
    e=F(11,4)
    assert (e*16)**6*(3*e/16)**128*e**48<1
    assert (3*e/16)**8*e**3<1
    # Dense union bound. ln(3) < 1.1 by the positive series for exp.
    from math import factorial
    assert sum(F(11,10)**j/factorial(j) for j in range(8))>3
    assert F(2**20,40000)-6*F(11,10)>19
    # Bound 2e M^3 [exp(-19mM)+2exp(-K/8)] by 18 M^3 / 2^(19 M).
    assert 18<2**19 and 2**3<2**19
    assert 12288*3<2**16
    print("PASS exact corner, tail, dependency and gluing constants")

def ring_checks(n):
    """Test via actual Pauli constraints. Use least-bit elimination, then
    derive nullspace generators. No enumeration of active runs is used.
    """
    z=schedule(n)
    equations=[]
    for r in range(12):
        A=sum(1<<i for i,m in enumerate(z) if not (m>>r&1))
        conditions=[]
        for i in range(n):
            nb=(1<<((i-1)%n))|(1<<((i+1)%n))
            flag=1<<i
            conditions.append((nb^(((A&nb).bit_count()%2)<<i)) if A&flag else flag)
        piv={}
        for eq in conditions:
            while eq:
                b=eq&-eq
                if b not in piv:
                    piv[b]=eq
                    break
                eq^=piv[b]
        checks=[]
        for i in range(n):
            x=1<<i
            if x in piv: continue
            for b in sorted(piv,reverse=True):
                if (piv[b]&x).bit_count()%2:x|=b
            assert all((x&v).bit_count()%2==0 for v in conditions)
            checks.append(x)
        equations.append(checks)
    for subset in combinations(equations,5):
        piv={}
        for row in subset:
            for x in row:
                while x:
                    b=x&-x
                    if b not in piv:
                        piv[b]=x
                        break
                    x^=piv[b]
        assert len(piv)==n

joint()
lengths=[*range(6,27),30,53,64,95,128]
for n in lengths: ring_checks(n)
print("PASS raw Pauli constraints on",len(lengths),"ring lengths,",len(lengths)*792,"rank tests")
