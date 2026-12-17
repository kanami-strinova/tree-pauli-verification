"""Exact small-cactus tests for sections 5-9 of cactusnotes.
Build the space as the kernel of all constituent Pauli constraints, then
test the resulting coordinates against the graph's actual adjacency.
This verifies ideal products on examples, not the limiting argument.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from cycle12 import SHORT

if not __debug__:
    raise RuntimeError("Do not use -O")

def span(basis):
    values={0}
    for x in basis:
        if x not in values:
            values.update([y^x for y in values])
    return values

def check(blocks):
    n=1+max(max(b) for b in blocks)
    near=[0]*n
    tables=[]
    degrees=[0]*n
    for block in blocks:
        nb={v:0 for v in block}
        for i,v in enumerate(block):
            nb[v]=(1<<block[i-1])|(1<<block[(i+1)%len(block)])
            assert not near[v]&nb[v]
            near[v]|=nb[v]
            degrees[v]+=1
        tab=[]
        for axes in (SHORT[len(block)] if len(block)>2 else ('XZ','ZX','YY')):
            z=y=0
            equations=[]
            for v,axis in zip(block,axes):
                if axis=='Z':
                    z|=1<<v
                    equations.append(1<<v)
                else:
                    if axis=='Y': y|=1<<v
                    equations.append(nb[v]^((axis=='Y')<<v))
            tab.append((sum(1<<v for v in block),z,y,equations))
        tables.append(tab)
    assert sum(degrees)==n+len(blocks)-1 and min(degrees)>0
    prob=F(1)
    for tab in tables:prob/=len(tab)
    hist=defaultdict(F)
    count=0
    for combination in product(*tables):
        seen=z=y=0
        equations=[]
        for mask,bz,by,eq in combination:
            if (bz^z)&seen&mask:break
            seen|=mask
            z|=bz
            y^=by
            equations.extend(eq)
        else:
            count+=1
            p=prob
            for i,d in enumerate(degrees):
                p*=F(3,1 if z>>i&1 else 2)**(d-1)
            # The span of constraint rows is the perpendicular of the
            # chosen check space, hence exactly the list of passing errors.
            passing=span(equations)
            for i,nb in enumerate(near):
                eq=(1<<i) if z>>i&1 else nb^(((y>>i)&1)<<i)
                assert eq in passing
                assert ((1<<i) in passing)==bool(z>>i&1)
            for syndrome in passing: hist[syndrome]+=p
    assert hist.pop(0)==1 and max(hist.values())==F(1,3)
    stars=[sum(1<<i for i in range(n)
               if i==v or any(v in b and i in b for b in blocks))
           for v in range(n)]
    remote=[hist[x] for x in range(1,1<<n) if not any((x&~m)==0 for m in stars)]
    if remote: assert max(remote)<=F(1,3)-F(1,384)
    print('PASS',n,'vertices,',count,'legal products,',2**n-1,
          'nonzero marks, outside-star maximum',max(remote,default=None))

for blocks in (
    [[0,1,2],[2,3,4]],
    [[0,1,2],[1,3,4,5],[4,6,7]],
    [[0,1,2,3,4],[0,5],[2,6,7],[4,8,9]],
    [[0,1,2],[0,3,4],[0,5,6],[6,7,8,9]],
    [[0,1],[1,2,3,4],[3,5,6],[5,7],[7,8,9]],
    [[0,1,2,3],[2,4,5,6],[6,7,8,9],[8,10,11,12]],
):
    check(blocks)
