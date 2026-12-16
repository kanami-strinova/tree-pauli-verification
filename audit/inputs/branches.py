"""Branch convolution in the alphabet {blocked,even,odd}. No linear-space code.

For high degrees use indexed exact intersections. On the smaller examples the
result can also be compared to a full Cartesian product by using --full.
"""
from quantum import read_cert, push, Path, argv


def indexed_join(left,right,k,heavy,full=False):
    def score(v):
        return v.bit_count()+(v&heavy).bit_count()
    def raw():
        for c,x in left:
            for d,y in right:
                m=c&d
                if score(m)>k: yield m,(x^y)&m
    if full or len(left)*len(right)<150000:
        return set(raw())
    # Pigeonhole filter. If score(c)=k+q, at most q-1 positions of c can
    # be outside d. Some one of q disjoint groups of set bits lies in d.
    right=list(right)
    universe=(1<<len(right))-1
    size=max(d.bit_length() for d,y in right)
    bitsets=[bytearray((len(right)+7)//8) for _ in range(size)]
    for i,(d,y) in enumerate(right):
        while d:
            bit=d&-d
            bitsets[bit.bit_length()-1][i//8] |= 1<<(i%8)
            d ^= bit
    tables=[int.from_bytes(b,'little') for b in bitsets]
    res=set()
    for c,x in left:
        q=score(c)-k
        positions=[]
        tmp=c
        while tmp:
            bit=tmp&-tmp
            j=bit.bit_length()-1
            positions.append(tables[j] if j<size else 0)
            tmp ^= bit
        allowed=0
        for a in range(q):
            group=universe
            for column in positions[a::q]:
                group &= column
                if not group:break
            allowed |= group
        while allowed:
            bit=allowed&-allowed
            d,y=right[bit.bit_length()-1]
            m=c&d
            if score(m)>k:res.add((m,(x^y)&m))
            allowed ^= bit
    return res


def verify(cert,full=False):
    w,rules=cert
    if not set(w)<={1,2}: raise ValueError('unsupported weights')
    limit=sum(w)//3
    heavy=sum(1<<i for i,x in enumerate(w) if x==2)
    def score(m):return m.bit_count()+(m&heavy).bit_count()
    zero=((1<<len(w))-1,0)
    tables=[{zero} for r in rules]
    for h in range(1,101):
        next_tables=[]
        for t,(a,j,perms) in enumerate(rules):
            prev=tables[(t+1)%len(tables)]
            groups=[{(push(c,p),push(o,p)) for c,o in prev} for p in reversed(perms)]
            while len(groups)>1:
                groups=[indexed_join(groups[i],groups[i+1],limit,heavy,full)
                        if i+1<len(groups) else groups[i] for i in range(0,len(groups),2)]
            out={zero}
            for c,x in groups[0]:
                for marked in (False,True):
                    if not marked and (c,x)==zero: continue
                    odd=c & (x^a) if marked else x
                    even=c^odd
                    if score(even)>limit:
                        raise ValueError(('failure',t,h,even,score(even)))
                    opening=j&odd
                    if score(even|opening)>limit:out.add((even|opening,opening))
            if not tables[t]<=out: raise ValueError('lost states')
            next_tables.append(out)
        print('height',h,'states',*[len(x) for x in next_tables],flush=True)
        if next_tables==tables:
            print('Exact simultaneous closure confirmed.',flush=True)
            return
        tables=next_tables
    raise ValueError('no fixed point by 100')


if __name__=='__main__':
    files=[a for a in argv[1:] if not a.startswith('--')] or sorted(p for p in Path(__file__).parent.glob('*.json') if p.stem not in ('degree7','degree8'))
    for f in files:
        print(Path(f).name,flush=True)
        verify(read_cert(f),'--full' in argv)
