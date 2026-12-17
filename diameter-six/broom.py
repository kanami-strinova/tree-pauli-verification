if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

import d6_local as six
from itertools import permutations
T=((2,),(2,))
raw,M=six.construct(T)
for i,r in enumerate(raw): print(i,r)
P=[i for i,r in enumerate(raw) if not (r[1]&1)]
Q=[i for i,r in enumerate(raw) if not (r[1]&2)]
print(P,Q)
six.construct=lambda T:(raw,M)
count=0
for p in permutations(range(4)):
    for i,k in zip(P,p): raw[i][4][0,0]=k
    for q in permutations(range(4)):
        for i,k in zip(Q,q): raw[i][4][1,0]=k
        if six.verify(T,True):
            if not count: print('first valid',p,q)
            count+=1
print('count',count)


def check_path():
    masks=['1010110','0110101','0101010','1111011','1101111','1011101']
    for s in range(1,128):
        def passes(row):
            parity=0
            for i,b in enumerate(row):
                if b=='0':
                    if parity: return False
                else:
                    parity^=s>>i&1
            return not parity
        assert sum(passes(row) for row in masks)<=2
    print('P7 passed all 127 nonzero masks')
check_path()
