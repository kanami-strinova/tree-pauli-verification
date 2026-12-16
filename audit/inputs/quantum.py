"""Independent exact quantum and finite-space tests. Python 3.10+, standard library."""
from pathlib import Path
import json
from collections import Counter
from itertools import product
from sys import argv


def read_cert(path):
    data = json.loads(Path(path).read_text())
    weights = data['weights']
    n = len(weights)
    rows = (1 << n) - 1
    table = [(int(r['active']),int(r['joint']),r['permutations']) for r in data['rules']]
    if not (weights and min(weights) > 0 and sum(weights)%3 == 0 and table):
        raise ValueError('invalid weights or empty table')
    for t,(a,j,perms) in enumerate(table):
        ca,cj,_=table[(t+1)%len(table)]
        if a & rows != a or a&j != j or len(perms)!=len(table[0][2]):
            raise ValueError('invalid node')
        counts=Counter()
        groups=[a^j]
        for p in perms:
            if sorted(p)!=list(range(n)) or any(weights[x]!=weights[y] for x,y in enumerate(p)):
                raise ValueError('permutation must preserve weights')
            child_active=push(ca,p)
            if child_active | a != rows or push(cj,p)!=child_active & a:
                raise ValueError('edge mismatch')
            groups.append(rows ^ child_active)
        for x,w in enumerate(weights):
            if a>>x & 1:
                counts[tuple((g>>x)&1 for g in groups)]+=w
        if (len(counts)!=2**len(groups) or len(set(counts.values()))!=1
                or 3*sum(counts.values())!=2*sum(weights)):
            raise ValueError('failed star uniformity')
    return weights,table


def push(m,p):
    return sum(1<<k for j,k in enumerate(p) if (m>>j)&1)


def make_settings(cert,tree,initial=0):
    weights,rules=cert
    n=len(tree)
    adjacency=[set() for _ in tree]
    queue=[(0,initial,list(range(len(weights))))]
    seen=set()
    active=[0]*n
    for v,t,cols in queue:
        if v in seen or not 0<=v<n: raise ValueError('not a rooted tree')
        seen.add(v)
        a,_,perm=rules[t]
        active[v]=push(a,cols)
        if len(tree[v])>len(perm): raise ValueError('too many children')
        for k,w in enumerate(tree[v]):
            if not 0<=w<n: raise ValueError('invalid vertex')
            adjacency[w].add(v)
            adjacency[v].add(w)
            queue.append((w,(t+1)%len(rules),[cols[i] for i in perm[k]]))
    if len(seen)!=n: raise ValueError('missing vertices')
    answer=Counter()
    for j,weight in enumerate(weights):
        word=''.join(('XY'[sum((active[w]>>j)&1 for w in adjacency[i])%2] if
                      (a>>j)&1 else 'Z') for i,a in enumerate(active))
        answer[word]+=weight
    return answer


def amplitude_test(cert,tree,phase=0):
    # Work in the computational basis. The input amplitudes of CZ|+...+>
    # are integer signs up to a global normalization. For each word we
    # apply X/Y basis changes using pairs of integers, leaving Z unchanged.
    n=len(tree)
    scale=1<<n
    weights,table=cert
    words=make_settings(cert,tree,phase)
    edges=[(1<<v)|(1<<w) for v,kids in enumerate(tree) for w in kids]
    init=[1-2*(sum((x&e)==e for e in edges)%2) for x in range(scale)]
    passes=[0]*scale
    for word,num in words.items():
        real=init.copy()
        imag=[0]*scale
        flips=0
        for v,axis in enumerate(word):
            if axis=='Z':continue
            b=1<<v
            flips|=b
            for i in range(scale):
                if i & b:continue
                j=i|b
                r,t=real[j],imag[j]
                if axis=='Y':r,t=t,-r
                real[i],real[j]=real[i]+r,real[i]-r
                imag[i],imag[j]=imag[i]+t,imag[i]-t
        norm=[r*r+i*i for r,i in zip(real,imag)]
        if sum(norm)!=scale*(1<<flips.bit_count()):
            raise ArithmeticError('bad normalization')
        support=[i for i,x in enumerate(norm) if x]
        if len({norm[x] for x in support})!=1: raise ArithmeticError('unequal amplitudes')
        # A graph basis error Z^S flips precisely the measured X/Y outcomes
        # indexed by S, and only changes phases in the Z basis. Use the
        # first supported outcome to enumerate shifts giving any overlap:
        # any overlap implies a candidate shift x xor y. Test each directly.
        origin=support[0]
        compatible={origin^y for y in support}
        if any(not norm[x^s] for x in support for s in compatible):
            raise ArithmeticError('detected partial overlap')
        # Thus the supported outcomes form a coset and all other translations
        # are disjoint. The test acts on each graph basis vector as 0 or 1.
        for s in range(scale):
            if s&flips in compatible: passes[s]+=num
    if passes[0]!=sum(weights) or 3*max(passes[1:])!=sum(weights):
        raise ArithmeticError(('wrong spectral gap',max(passes[1:]),sum(weights)))
    return len(words),len(passes)-1


def test_quantum(cert):
    # Every rooted ordered tree (plane tree) up to order 7, and a double star.
    weights,table=cert
    b=len(table[0][2])
    def trees(n):
        def walk(degs,free):
            if len(degs)==n:
                if not free:
                    j=1
                    result=[]
                    for k in degs:
                        result.append(list(range(j,j+k)))
                        j+=k
                    yield result
                return
            if free:
                for k in range(min(b,n-free-len(degs))+1):
                    yield from walk(degs+[k],free-1+k)
        yield from walk([],1)
    count=synd=0
    for n in range(2,8):
        for tree in trees(n):
            for t in range(len(table)):
                r,s=amplitude_test(cert,tree,t)
                count+=1
                synd+=s
    print('tree and phase cases',count,'nonzero syndromes',synd)
    # The two largest-degree vertices are 1 and 2.
    double=[[1],[2]+list(range(3,b+2)),list(range(b+2,2*b+2))]+[[] for j in range(2*b-1)]
    if b<=4:
        print('double star (words, nonzero syndromes)',amplitude_test(cert,double))
    else:
        print('double star words',len(make_settings(cert,double)))


def check_linear(cert):
    # Explicit linear independence on every minimal overweight subset.
    weights,table=cert
    n=len(weights)
    if n>19:raise ValueError('this form of exhaustive check is for weighted constructions')
    tests=[]
    for m in range(1,1<<n):
        labels=[k for k in range(n) if m>>k&1]
        w=sum(weights[k] for k in labels)
        if 3*w>sum(weights) and all(3*(w-weights[k])<=sum(weights) for k in labels):
            tests.append(m)
    print('minimal row sets',len(tests))
    last=[{} for t in table]
    h=0
    while True:
        h+=1
        new=[]
        for t,(a,j,perms) in enumerate(table):
            incoming=last[(t+1)%len(table)]
            arms=[{push(m,p):[push(x,p) for x in basis] for m,basis in incoming.items()} for p in perms]
            states={}
            for m in tests:
                vectors=[m&a]+[x for arm in arms for x in arm.get(m,())]
                piv={}
                # Pivots outside the common rows are eliminated first.
                for x in vectors:
                    while x:
                        lead=((x&~j) or x).bit_length()-1
                        if lead not in piv:
                            piv[lead]=x
                            break
                        x ^= piv[lead]
                    if not x:raise ValueError(('dependent',h,t,m))
                keep=tuple(piv[i] for i in sorted(piv) if j>>i&1)
                if keep:states[m]=keep
            new.append(states)
        print('level',h,'dimensions',*[dict(sorted(Counter(map(len,x.values())).items())) for x in new])
        if new==last:
            print('Exact fixed point confirmed by independent elimination')
            return
        last=new
        if h>80:raise ValueError('did not stabilize in 80 steps')


if __name__=='__main__':
    files=argv[1:] or sorted(Path(__file__).parent.glob('*.json'))
    for f in files:
        print(Path(f).name,flush=True)
        certificate=read_cert(f)
        if len(certificate[0])<20:check_linear(certificate)
        test_quantum(certificate)
