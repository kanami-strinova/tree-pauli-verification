"""Numerical inequalities in all_degrees.md. Run without python -O."""
from pathlib import Path
from fractions import Fraction as F
import json

ROOT=Path(__file__).parent


def walsh(b):
    fn = 'walsh9_D36.txt' if b==9 else f'walsh{b}.txt'
    seq=[0]+[int(x) for x in (ROOT/fn).read_text().split()]
    m=1<<b
    assert sorted(seq)==list(range(m//2))
    bias=[1]*(m//2)
    for i in range(2,b+1):
        n=1<<(b-i)
        a=[0]*(m//2)
        for x in seq[n:2*n]:a[x]=1
        k=1
        while k<len(a):
            for j in range(0,len(a),2*k):
                for r in range(j,j+k):
                    a[r],a[r+k]=a[r]+a[r+k],a[r]-a[r+k]
            k*=2
        assert a[0]==n
        for j in range(1,len(a)): bias[j]+=abs(a[j])
    d=max(bias[1:])
    assert 14*d<=m
    print('b',b,'maximum total absolute excess',d)


def constants():
    for b in (9,10,11,12):walsh(b)
    # For b>=13 compare the random-table exponent to m/210.
    m=1<<13
    assert 2*(F(1,56)-F(1,2*m))**2/(F(1,m)+F(1,8))>F(1,210)
    assert F(m,210)>26
    # For b>=9 all normalized errors shrink after the first value.
    m,c=512,11
    assert 2*(F(1,4)-F(1,14))**2/(F(3,5)+F(c+4,m))>F(9,100)
    assert 2*(F(1,4)-F(1,2*m))**2/(F(3,4)+F(c+1,m))>F(15,100)
    # Use the series for exp from below, entirely in rational arithmetic.
    def below_exp(n,r):
        term=total=F(1)
        for i in range(1,240):
            term=term*r/i
            total+=term
        return n<total
    for b in (8,9):
        c=b+2
        m=1<<b
        paths=c*b**c*2**(b+2)
        forks=2*b**(2*c)*2**(2*b+3)
        if b==8:
            # exact age-2 bound 14, include both terminal singletons
            def exp2(s):
                V=c+1+F(s*(256-s),256)+F((384-s)*(128+s),512)
                return 2*(F(127,2)+F(25,128)*s)**2/V
            e,s=min((exp2(s),s) for s in range(257))
            assert e>64
            print('b=8 two-terminal lower exponent',e,'at',s)
            assert 16*c*c*paths < 2**60
            assert below_exp(16*c*c*forks,F(64))
        else:
            assert below_exp(16*c*c*paths,F(9*m,100))
            assert below_exp(16*c*c*forks,F(15*m,100))
        print('b',b,'two local lemma inequalities passed',paths,forks)
    for b,filename in [(6,'b6.log'),(7,'test7.log')]:
        block=(ROOT/filename).read_text().splitlines()
        P=[list(map(int,row.split())) for row in block[1:b+1]]
        cert=json.loads((ROOT/f'degree{b+1}.json').read_text())
        assert P==cert['rules'][0]['permutations']
    print('The two C++ certificates match the JSON data exactly.')


if __name__=='__main__':constants()
