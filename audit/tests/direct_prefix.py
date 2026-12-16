"""Brute-force every marked path and end-star to height 4 by connected
components in the full rooted shape. No propagation of partial errors."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
D=Path(__file__).resolve().parents[1]/'inputs'

def fixed(b):
    K=1<<b
    N=3*K
    raw=(D/f'degree{b+1}.json')
    data=json.loads(raw.read_text())
    rules=data['rules']
    assert data['weights']==[1]*N and len(rules)==1
    p=rules[0]['permutations']
    assert int(rules[0]['joint'])==(1<<K)-1
    assert int(rules[0]['active'])==(1<<(2*K))-1
    logs=(D/f'spine{b}.txt').read_text().splitlines()
    for h in [2,3,4]:
        kept=Counter();all_checked=0
        for chain in product(range(b),repeat=h-2):
            # vertex h-2 at the bottom of the chain has b children
            par=[-1]+list(range(h-2))+[h-2]*b
            port=[-1]+list(chain)+list(range(b))
            n=len(par)
            labels=[list(range(N))]
            for a,j in zip(par[1:],port[1:]):
                labels.append([labels[a][t] for t in p[j]])
            on=[[False]*N for i in par]
            for i,ren in enumerate(labels):
                for u in ren[:2*K]:on[i][u]=True
            # masks of row indices with the same individual component
            free={};closed={}
            for r in range(N):
                roots=[-1]*n;parts=Counter()
                for i,a in enumerate(par):
                    if on[i][r]:
                        roots[i]=roots[a] if a>=0 and roots[a]>=0 else i
                        parts[roots[i]]|=1<<i
                for k,comp in parts.items():
                    target=free if k==0 and r<K else closed
                    target[comp]=target.get(comp,0)|(1<<r)
            # at least one of the b leaves is marked, any subset above it
            for marks in range(1<<(h-1),1<<n):
                all_checked+=1
                ban=0;pending=0
                for comp,rows in closed.items():
                    if (comp&marks).bit_count()&1:ban|=rows
                for comp,rows in free.items():
                    if (comp&marks).bit_count()&1:pending|=rows
                passed=N-(ban|pending).bit_count()
                assert passed<=K
                size=N-ban.bit_count()
                if size>K:
                    assert size<=(3*K)//2
                    assert (ban&(((1<<K)-1)|(((1<<K)-1)<<(2*K)))).bit_count()>=K
                    kept[size]+=1
        sample=logs[h-2].split(':')[1].strip().split()
        expected={int(k):int(v) for k,v in (s.split('/') for s in sample)}
        assert kept==expected, (h,b,kept,expected)
        print('b',b,'h',h,'marked shapes checked',all_checked,
              'retained',sum(kept.values()),'all histogram entries matched')
if __name__=='__main__':
    for b in (6,7):fixed(b)
