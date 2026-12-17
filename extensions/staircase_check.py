from fractions import Fraction as F
from collections import Counter
for d in range(3,7):
 m=2**(d-1); n=2*d
 adj=[2+4*(m-1),1+4*m*(m-1)]+[1]*(d-1)+[2]*(d-1)
 for j,(r,s) in enumerate([(m,3*m),(m,3*m-1),(m-1,3*m-4),(m,3*m-2),(m-1,3*m-5),(m-2,3*m-8)]):
    if j==5 and m==4:continue
    row={}
    for v in range(m):
        J=1-(v in (0,1,2))+(v==3)
        t=[m,m,m-2,m*(v not in (0,1)),m-2,m-4][j]
        a=m*[1,v!=0,v!=0,1-(v==0)+(v==1),J,J][j]
        b=m if j==1 else a
        if t:row[3+4*v*(m+1)]=t
        if a:row[1+4*v+4*m*(m-1)]=a
        if b:row[2+4*(m-1)+4*m*v]=b
    if j==4:row[4*(m*m-1)]=m
    assert len(row)==3*m-[0,1,2,4,5,6][j] and sum(row.values())==s*m
    hist=Counter()
    for A,t in row.items():
        span={0}
        for i,nb in enumerate(adj):
            eq=(nb^((nb&A).bit_count()%2<<i)) if A>>i&1 else 1<<i
            span.update([w^eq for w in span])
        for w in span-{0}:hist[w]+=t
    assert max(hist.values())==r*m
 print('PASS d=',d)
