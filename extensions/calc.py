"""Search and certify the local table. Python 3.11+, NumPy.
All comparisons in certificate mode are exact. Sequence positions begin at one.
Each number represents a complementary pair of b-bit masks. A leading zero
selects the representative. Two singleton slots are kept implicit.
"""
from pathlib import Path
import numpy as np
from math import comb

def fwht(v):
    k=1
    while k < len(v):
        a=v.reshape(-1,2,k)
        l,r=a[:,0,:].copy(),a[:,1,:].copy()
        a[:,0,:]=l+r
        a[:,1,:]=l-r
        k*=2

def compute(b,m,order):
    n=1<<(b-1)
    assert len(order)==m-1 and m.bit_count()==1
    assert min(order)>=0 and max(order)<n
    D=np.ones(n,dtype=np.int64)
    total=np.ones(n,dtype=np.int64)
    for i in range(1,m.bit_length()):
        size=m>>i
        v=np.bincount(order[size-1:2*size-1],minlength=n).astype(np.int64)
        fwht(v)
        assert v[0]==size and abs(v).max()==size
        if i==1: first=int(abs(v[1:]).max())
        D+=abs(v)
        total+=v
    assert D[0]==m and total[0]==m
    indices=[1<<i for i in range(b-1)]
    indices+=[(1<<i)|(1<<j) for i in range(b-1) for j in range(i)]
    assert len(indices)==comb(b,2)
    return int(D[1:].max()), first, int(abs(total[indices]).max())

from fractions import Fraction as F
import hashlib

def verify_local(b,m,eps,D,U,V):
    # D max sum of abs deviations, U max age-one deviation, V two-child sum.
    C=m.bit_length()+1
    # m>144b is only a sufficient way of bounding count. Test count directly.
    assert m>=512 and m.bit_count()==1 and b>=2
    assert F(0)<eps<F(1,6)
    assert D<=3*m*eps and U<=2*m*eps and V<=2*m*eps
    assert 2*(F(m,4)-F(1,2))**2 > F(m,7)*(C+1+F(3*m,4))
    count=C*b**(3*C-1)*2**(2*b+4)
    assert count**5 < (1<<m)
    print(f'Degree {b+1}, epsilon={eps}, upper bound {3*m}, exponent check OK')
    print(f'D <= {D}, U <= {U}, V <= {V}, window log2 count < {count.bit_length()}')

def product(x,y):
    # GF(2^9) with an explicit modulus, checked by the generator order below.
    z=0
    while y:
        if y&1: z^=x
        x<<=1
        if x&512: x^=0x211
        y>>=1
    return z

def encode99(x,y):
    # Display the b-bit representative as an integer with bit 98 zero.
    # Keep the low 98 bits of the 11 blocks starting with y.
    rep=0
    for i in range(11):
        rep|=y<<(9*i)
        y=product(x,y)
    return rep&((1<<98)-1)

def field_test():
    q=512
    p,orbit=1,set()
    for _ in range(q-1):
        orbit.add(p)
        p=product(p,2)
    assert p==1 and orbit==set(range(1,q))
    m=q**2
    # Every nonzero field element is a unit. All products can use logs.
    # Generate the full local multiset (one mask for each pair).
    # Slots 1..q-1 are x=0. All x>=1 occur as consecutive q-blocks.
    # Age i takes indices m>>i .. 2*(m>>i)-1.
    dig=hashlib.sha256()
    examples=[3,7,15,(1<<98)|1,(1<<99)-1,1<<98,((1<<99)-1)^1]
    W=np.zeros((len(examples),18),dtype=np.int64)
    for s in range(1,m):
        x,y=divmod(s,q)
        p=encode99(x,y)
        dig.update(p.to_bytes(13,'little'))
        i=18-s.bit_length()
        for j,h in enumerate(examples):
            if not h.bit_count()%2:
                W[j,i]+=1-2*((p&h).bit_count()%2)
    print('Local table degree 100 SHA256',dig.hexdigest())
    # The general bounds follow from counting roots, not enumeration.
    for h,w in zip(examples,W):
        assert int(abs(w).sum())+1<=11*q and abs(w[0])<=10*q
        assert abs(sum(w)+(h.bit_count()%2==0))<=10*q
    verify_local(99,m,F(1,100),11*q,10*q,10*q)

def base_checks():
    m=512
    assert 2*(F(m,4)-F(1,2))**2 > F(m,7)*(12+F(3*m,4))
    assert F(81,512)+F(1,72)<F(1,5)
    assert 1+F(7,10)+F(7,10)**2/2+F(7,10)**3/6>2
    assert 3*11**2-32*11+27>0
    print("Exact base comparisons OK")

def small():
    b,m=20,2048
    seq=list(map(int,Path(__file__).with_name('degree21.txt').read_text().split()))
    vals=compute(b,m,seq)
    assert vals==(252,152,140)
    verify_local(b,m,F(1,24),*vals)

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    base_checks()
    small()
    field_test()
    print("PASS. This checks local tables and numerical inequalities only.")
