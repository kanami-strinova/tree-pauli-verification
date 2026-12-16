"""Use the published local label maps. Convert a row of weight two to two equal rows."""
import json
from pathlib import Path
for degree in range(2,7):
    source=('degree%d'%degree if degree!=3 else 'rows16')
    d=json.loads((Path('inputs')/(source+'.json')).read_text())
    w=d['weights']
    assert all(type(v) is int and v in (1,2) for v in w) and sum(w)%3==0
    def clone(row):return [sum(w[:row])+i for i in range(w[row])]
    def copybits(mask):
        return sum(1<<k for r in range(len(w)) if int(mask)>>r&1 for k in clone(r))
    with open('small%d.dat'%degree,'w') as f:
        print(degree-1,sum(w),len(d['rules']),file=f)
        for t,r in enumerate(d['rules']):
            assert len(r['permutations'])==degree-1
            print(copybits(r['active']),copybits(r['joint']),file=f)
            for p in r['permutations']:
                assert sorted(p)==list(range(len(w))) and all(w[i]==w[z] for i,z in enumerate(p))
                print(*(k for z in p for k in clone(z)),file=f)
