"""Exact gap test via the full set of detected / open row masks."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from subcubic import *
from d6_local import constants,good
from generate import generate

def check_dp(T,rows):
    ch,nb=graph(T)
    n=len(ch)
    total=sum(w for w,_ in rows)
    assert total%3==0 and len(set(m for w,m in rows))==len(rows)==formula(T)
    assert all(w>0 and 0<m<(1<<n) for w,m in rows)
    target=2*total//3
    all_rows=[m for w,m in rows for _ in range(w)]
    live=[sum(((m>>v)&1)<<a for a,m in enumerate(all_rows)) for v in range(n)]
    # states[i] represents nonempty markings in subtree i. The empty one
    # is added separately to prevent a nonempty undetected error from hiding.
    states=[None]*n
    for i in range(n-1,-1,-1):
        mask=live[i]
        if mask.bit_count()!=target: return False
        cur={(0,mask)}
        for j in ch[i]:
            new=cur.copy()
            for d,p in states[j]:
                # Close the child at blocked parent positions.
                dd=d | (p&~mask)
                if dd.bit_count()>=target: continue
                pp=p&mask
                if (dd|pp).bit_count()<target: return False
                new.add((dd,pp))
                for a,b in cur:
                    f=dd|a
                    if f.bit_count()>=target: continue
                    q=(pp^b)&~f
                    if (q|f).bit_count()<target: return False
                    new.add((f,q))
            cur=new
        states[i]=cur
    return True

def local_random(T,rng):
    a,b,c,B,M=constants(T)
    d=len(T)
    C=[max([1,*row]) for row in c]
    def need(i,y): return max([1]+[r for j,r in enumerate(c[i]) if (y>>j)&1])
    def order(i):
        return sorted(range(b[i]),key=lambda y:(max(B,need(i,y)),rng.random()))
    orders=[order(i) for i in range(d)]
    rows=[]
    for t in range(B):
        Y=[orders[i][t*b[i]//B] for i in range(d)]
        F=max([B]+[need(i,y) for i,y in enumerate(Y)])
        rows.extend([0,2*a-1,M//F,Y,{}] for _ in range(F//B))
    left=[M//a]*(2*a)
    t=a
    while t<=M:
        weight=M//t
        todo=good(t,b,c)-(2*M-sum(left))//weight
        avail=[x for x in range(2*a) if all((b[i] if (x>>i)&1 else C[i])<=t for i in range(d))
               for _ in range(left[x]//weight)]
        for x in rng.sample(avail,todo):
            left[x]-=weight
            rows.append([1,x,weight,[r-1 for r in b],{}])
        t*=2
    assert not sum(left) and len(rows)==formula(T)
    def assign(group,quotas):
        rng.shuffle(group)
        group.sort(key=lambda r:-r[2])
        cap=[M//len(quotas)]*len(quotas)
        for r in group:
            k=rng.choice([k for k,req in enumerate(quotas) if r[2]<=cap[k] and r[2]*req<=M])
            cap[k]-=r[2]
            yield r,k
        assert not any(cap)
    for i in range(d):
        for r,k in assign([r for r in rows if r[0] and (r[1]>>i)&1],[need(i,y) for y in range(b[i])]):
            r[3][i]=k
        for j,z in enumerate(c[i]):
            for e in [0,1]:
                for r,k in assign([r for r in rows if (r[1]>>i)&1==e and (r[3][i]>>j)&1],[1]*z):
                    r[4][i,j]=k
    return encode(T,rows)

def encode(T,rows):
    out=[]
    for root,x,weight,y,z in rows:
        m=root
        h=1
        for i,arm in enumerate(T):
            m|=((x>>i)&1)<<h
            h+=1
            for j,k in enumerate(arm):
                m|=((y[i]>>j)&1)<<h
                h+=1
                m|=z.get((i,j),(1<<k)-1)<<h
                h+=k
        out.append((weight,m))
    return out

def univ(T):
    ch,_=graph(T)
    data=generate([(i,j) for i,child in enumerate(ch) for j in child])
    return [(r["numerator"],sum((x!="Z")<<v for v,x in enumerate(r['pauli']))) for r in data["settings"]]

def run():
    trees=list(shapes(4))
    groups=maximal(trees)
    print('distribution by lower bound',sorted(Counter(map(formula,trees)).items()))
    f=here/'degree4.json'
    if '--find' in sys.argv:
        certs=json.loads((here/'subcubic.json').read_text())
        for k,group in sorted(groups.items()):
            if k<18: continue
            for j,T in enumerate(group):
                rng=random.Random(k*1000+j)
                for r in range(1,101):
                    rows=local_random(T,rng) if k<24 else univ(T)
                    if check_dp(T,rows):break
                else: rows=None
                print(k,j,T,r,'ok' if rows else 'missing',flush=True)
                certs.append((T,rows))
                f.write_text(json.dumps(certs))
    certs={tuple(map(tuple,T)):rows for T,rows in json.loads(f.read_text())}
    assert set(certs)=={t for L in groups.values() for t in L}
    for T,rows in certs.items():
        if not rows: print('MISSING',T); continue
        assert check_dp(T,rows),T
        if size(T)<=18: assert test(T,rows),T
    hit=Counter()
    for T in trees:
        if any(certs[U] and embeds(T,U) for U in groups[formula(T)]):
            hit[formula(T)]+=1
    print('covered',sorted(hit.items()),sum(hit.values()),'of',len(trees))
    assert sum(hit.values())==len(trees)
if __name__=='__main__': run()
