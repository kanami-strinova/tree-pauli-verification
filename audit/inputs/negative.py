"""A perturbation test: all star frequencies are preserved but the global test fails."""
from pathlib import Path
from tempfile import TemporaryDirectory
import contextlib
import io
import json
from quantum import make_settings,read_cert,check_linear
from branches import verify

def direct(tree,words):
    # The orthogonal syndrome space is the row span of the original
    # compatibility equations (using the actual X,Y,Z axes).
    adj=[0]*len(tree)
    for v,children in enumerate(tree):
        for w in children:
            adj[v]|=1<<w
            adj[w]|=1<<v
    count=[0]*(1<<len(tree))
    for row,weight in words.items():
        space={0}
        for j,axis in enumerate(row):
            vector={'X':adj[j],'Y':adj[j]^(1<<j),'Z':1<<j}[axis]
            if vector not in space:space |= {x^vector for x in space}
        for m in space:count[m]+=weight
    return count

if __name__=='__main__':
    f=Path(__file__).with_name('rows16.json')
    original=read_cert(f)
    data=json.loads(f.read_text())
    edge=data['rules'][0]['permutations'][0]
    edge[0],edge[2]=edge[2],edge[0]
    with TemporaryDirectory() as d:
        changed=Path(d)/'swapped.json'
        changed.write_text(json.dumps(data))
        perturbed=read_cert(changed)
        print('Swapped slots 0 and 2 on the phase-0 left edge. Local checks still pass.')
    for mechanism in (verify,check_linear):
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                mechanism(perturbed)
        except ValueError as e:
            assert e.args[0][0] in ('failure','dependent')
            print(mechanism.__name__,'detected failure',e.args[0][:3])
        else:
            raise RuntimeError('Missed deliberate corruption')
    tree=[[2*i+1,2*i+2] for i in range(7)]+[[] for _ in range(8)]
    before=direct(tree,make_settings(original,tree))
    after=direct(tree,make_settings(perturbed,tree))
    bad=max(after[1:])
    assert max(before[1:])==8 and bad>8
    witness=next(i for i in range(1,len(after)) if after[i]==bad)
    print('Direct enumeration of',len(after)-1,'nonzero syndromes')
    print('Worst acceptance before and after, in units of 1/24:',8,bad)
    print('Witness (root 1, breadth first):',[v+1 for v in range(15) if witness>>v&1])
    print('Its acceptance before and after:',before[witness],after[witness])
