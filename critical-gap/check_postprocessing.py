"""Test the difference between canonical processing and arbitrary perfect processing."""
import numpy as np
I=np.eye(2,dtype=complex)
H=np.array([[1,1],[1,-1]],complex)
G=np.diag([1,1,1,-1])@np.kron(H,H)
U=np.kron(H,I)@G # XZ
V=np.kron(I,H)@G # ZX
def effect(T,f):
    return T.conj().T@np.diag(f)@T/8
tight=[1,0,0,1]
W=effect(U,[1,.5,0,1])/4 + 3*effect(V,tight)/4
Wdup=(effect(U,[1,1,0,1])+effect(U,tight))/8 + 3*effect(V,tight)/4
Wcanon=effect(U,tight)/4 + 3*effect(V,tight)/4
assert np.array_equal(Wdup,W)
assert np.array_equal(Wcanon,np.diag([1,.25,.75,0]))
assert np.array_equal(16*W,[[16,0,0,0],[0,4,0,0],[0,0,13,-1],[0,0,-1,1]])
assert 13 < 7 + 37**.5
print('PASS: merging duplicate settings, unequal weights and randomized processing')
print('Canonical max acceptance on orthogonal subspace = 3/4')
print('Original max diagonal off target = 13/16, but max orthogonal-state acceptance = (7+sqrt(37))/16')
