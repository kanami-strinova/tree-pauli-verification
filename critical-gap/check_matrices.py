# Independent direct-matrix test. Unnormalised arrays have integer real/imaginary parts.
from itertools import product,combinations
from functools import reduce
import numpy as np
I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1,-1]).astype(complex)
B=[np.array([(I+P)[0],(I-P)[0]]) for P in (X,Y)]+[I]
for P,T in zip((X,Y,Z),B):
    assert np.array_equal(T@P,Z@T)
    assert np.array_equal(T@T.conj().T,(1 if P is Z else 2)*I)
def kron(seq): return reduce(np.kron,seq)
def graphs(n):
    if n<=4:
        es=list(combinations(range(n),2))
        for mask in product([0,1],repeat=len(es)):
            yield [e for e,b in zip(es,mask) if b]
    elif n==6:
        yield list(product(range(3),range(3,6)))
        yield [(i,(i+1)%6) for i in range(6)]
g=s=m=nontrivial=0
for n in [1,2,3,4,6]:
    N=2**n
    U=np.eye(N,dtype=complex)
    b=np.array(list(product([0,1],repeat=n)),int)
    walsh=(-1)**((b@b.T)%2)
    rows=[(np.array(p),kron(B[j] for j in p),N*2**sum(j!=2 for j in p)) for p in product(range(3),repeat=n)]
    for E in graphs(n):
        g+=1
        # Start from |0...0>, project successively onto positive stabilizer eigenspaces.
        A=np.zeros((n,n),int)
        for i,j in E: A[i,j]=A[j,i]=1
        psi=U[:,0]
        for i in range(n):
            Ki=kron(X if j==i else Z if A[i,j] else I for j in range(n))
            psi=(U+Ki)@psi
        assert np.array_equal(psi,(-1)**(sum((b[:,i]*b[:,j] for i,j in E),np.zeros(N,int))%2))
        G=psi[:,None]*walsh
        x=b
        y=x@A%2
        for p,T,den in rows:
            s+=1; m+=N-1
            amp=T@G
            prob=(amp*amp.conj()).real
            assert np.all(prob.sum(axis=0)==den)
            keep=prob[:,0]!=0
            compatible=np.all(np.where(p==0,y==0,np.where(p==1,y==x,x==0)),axis=1)
            passes=np.all((b@x[compatible].T)%2==0,axis=1)
            assert np.all(prob[:,passes]==prob[:,[0]])
            assert np.all(prob[keep][:,~passes]==0)
            # Whole matrix identity includes all off-diagonal terms for arbitrary superpositions.
            tv=amp[keep]
            assert np.array_equal(tv.conj().T@tv,np.diag(passes*den))
            nontrivial += int(not passes.all())
    print(n,'cumulative',g,s,m,nontrivial,flush=True)
print('PASS',g,'graphs',s,'settings',m,'nonzero marked tests',nontrivial,'rows rejecting at least one mark')
