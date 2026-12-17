"""Check the cut-vertex star projection on every connected labelled simple graph
of order 2..5, every Pauli measurement word and every possible center.
Standard library, Python 3.10+. No claims about optimality inferred from testing.
"""
from itertools import product,combinations
from collections import Counter

def components(nb, rem):
    result=[]
    while rem:
        s=rem & -rem
        old=0
        while s!=old:
            old=s
            for i,v in enumerate(nb):
                if old>>i&1:
                    s|=v&rem
        rem &= ~s
        result.append(s)
    return result

def check(n):
    pairs=list(combinations(range(n),2))
    full=(1<<n)-1
    words=list(product(range(1,4),repeat=n))
    graphs=cases=0
    tcounts=Counter()
    for graph in range(1<<len(pairs)):
        nb=[0]*n
        for j,(u,v) in enumerate(pairs):
            if graph>>j&1:
                nb[u]|=1<<v; nb[v]|=1<<u
        if len(components(nb,full))!=1:
            continue
        graphs+=1
        k=graph.bit_count()-n+1
        # Build the projections and star pullbacks from component sets only.
        projections=[]
        for v in range(n):
            groups=[c&nb[v] for c in components(nb,full^(1<<v))]
            t=len(groups)
            tcounts[t]+=1
            if not all(groups) or t<max(1,nb[v].bit_count()-k):
                raise ValueError((n,graph,v,'components'))
            blocks=[1<<v]+groups
            # Each nonempty star mark set maps to a distinct nonempty mark set.
            pull=[sum(a for i,a in enumerate(blocks) if w>>i&1) for w in range(1<<(t+1))]
            if len(set(pull))!=len(pull) or pull[0]!=0:
                raise ValueError((n,graph,v,'pullback'))
            images=[sum(((a&x).bit_count()&1)<<i for i,a in enumerate(blocks))
                    for x in range(1<<n)]
            for i,a in enumerate(blocks):
                if any(((a&x).bit_count()&1)!=(y>>i&1) for x,y in enumerate(images)):
                    raise ValueError((n,graph,v,'pairing'))
            projections.append(images)
        # Label 0=I, 1=X, 2=Z, 3=Y. Build each word's full compatible space.
        labels=[[(x>>i&1)+2*((nb[i]&x).bit_count()&1) for i in range(n)] for x in range(1<<n)]
        compatible=[[] for _ in words]
        index={word:j for j,word in enumerate(words)}
        for x,mask in enumerate(labels):
            for word in product(*[(v,) if v else (1,2,3) for v in mask]):
                compatible[index[word]].append(x)
        for j,L in enumerate(compatible):
            for v,proj in enumerate(projections):
                image={proj[x] for x in L}
                if any(y&1 for y in image) and (len(image)!=2 or 0 not in image):
                    raise ValueError((n,graph,v,words[j],'not star line',image))
                cases+=1
    if graphs!={2:1,3:4,4:38,5:728}[n] or cases!=graphs*n*3**n:
        raise ValueError((n,graphs,cases))
    print(n,'connected graphs:',graphs,'word-center checks:',cases,'centers by t:',sorted(tcounts.items()))
    return cases

if __name__=='__main__':
    print('PASS all cases:',sum(check(n) for n in range(2,6)))
