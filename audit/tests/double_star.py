"""Independent checks via row spans of the local symplectic constraints."""
from pathlib import Path
from collections import Counter
import json
D=Path(__file__).resolve().parents[1]/'inputs'

def check(d):
    b=d-1
    cert=json.loads((D/('rows16.json' if d==3 else f'degree{d}.json')).read_text())
    weights=cert['weights'];rules=cert['rules'];m=len(weights)
    Q=sum(weights)//3
    assert sum(weights)==3*Q
    n=2*d
    children=[[1],[2]+list(range(3,b+2)),list(range(b+2,n))]+[[] for _ in range(n-3)]
    neigh=[0]*n
    for i,ls in enumerate(children):
        for j in ls:
            neigh[j]|=1<<i
            neigh[i]|=1<<j
    assert max(x.bit_count() for x in neigh)==d
    for start in range(len(rules)):
        perm=[None]*n;phase=[None]*n
        perm[0]=list(range(m));phase[0]=start
        active=[0]*m
        for i,C in enumerate(children):
            t=phase[i]
            for s,r in enumerate(perm[i]):
                if (int(rules[t]['active'])>>s)&1:active[r]|=1<<i
            for k,j in enumerate(C):
                perm[j]=[perm[i][z] for z in rules[t]['permutations'][k]]
                phase[j]=(t+1)%len(rules)
        hist=[0]*(1<<n)
        byword=Counter()
        for a,w in zip(active,weights):
            word=[];span=[0];known={0}
            for i,u in enumerate(neigh):
                bit=1<<i
                if not a&bit: eq=bit;word.append('Z')
                elif (a&u).bit_count()%2: eq=u^bit;word.append('Y')
                else: eq=u;word.append('X')
                if eq in known:continue
                more=[t^eq for t in span]
                span.extend(more);known.update(more)
            byword[''.join(word)]+=w
            assert len(known)==len(span)
            for v in span:hist[v]+=w
        assert hist[0]==3*Q and max(hist[1:])==Q
        assert len(byword)==3*2**(d-1) or d==3
        print('degree',d,'phase',start,'settings',len(byword),'nonzero errors',len(hist)-1,
              'maximum',max(hist[1:]),'of',sum(weights),'at',hist[1:].count(Q),'errors')
if __name__=='__main__':
    for d in range(2,9):check(d)
