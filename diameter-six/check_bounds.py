"""Rational upper bounds for all probabilities used in large-core.md."""
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
from fractions import Fraction as F
from math import comb

def upper(x):
    term = acc = F(1)
    for j in range(1,161):
        term *= x/j
        acc += term
    return 1/acc

def verify(m,cases):
    total=F(0)
    for label,ways,exponent,threshold in cases:
        assert exponent>12
        prob=ways*upper(exponent)
        assert prob<threshold
        print(label,'m',m,'events',ways,'exponent',exponent,'probability below',threshold)
        total+=prob
    print('union bound',float(total))
    assert total<1

m=8
d=m+1
A=1<<m
verify(m,[
    ('full / two deep',comb(d,2)*m*m*(4*A)**2,F(A*A,8*A+32),F(51,10**6)),
    ('full / one deep',16*d*(d-1)*m*A*A,F(A*A,10*A+40),F(69,10000)),
])
m=10
d=m+1
A=1<<m
K=2*A*A/(2+F(3*A,8))
verify(m,[
    ('small b / large leaves',comb(d,2)*m*m*(2*A)**2,K*F(3,32)**2,F(1,10**10)),
    ('small b / small leaves',comb(d,2)*m*m*126**2,K*F(1,16)**2,F(53,1000)),
    ('small b / one deep',d*m*m*2*A,K*F(1,10)**2,F(1,10**17)),
])
