"""Self-contained finite binary checks for sparse branching, standard Python 3.10+."""
from itertools import combinations
from collections import Counter

P = [771, 3084, 51, 204, 816, 3264]
TAIL = [
    [], [284,1091,564,3264,57,450,2100], [537,1122,773,3090,393,1076,840,2212],
    [58,449,2100], [537,2210,277,3264], [53,1410,2104,1665,92],
]
def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def pure(i,s):
    return (i-s)%6 in (0,2)


def segments(z):
    b = [i for i,m in enumerate(z) if m]
    return [sum(1<<i for i in range(a+1,c)) for a,c in zip(b,b[1:])]


def verify_windows():
    assert P==[sum(3<<(2*s) for s in range(6) if pure(i,s)) for i in range(6)]
    for anchor in range(6):
        windows = [segments([pure(anchor+i-6,s) for i in range(13)]) for s in range(6)]
        for triple in combinations(windows,3):
            rows = sum(triple,[])
            assert rank(rows)==rank(rows+[1<<6])
    for j,tail in enumerate(TAIL):
        assert len(tail)<=8 and len(tail)%6==j
        windows = []
        for r in range(12):
            a = r//2
            z = [(pure(i,a) if i<0 else (tail[i]>>r)&1 if i<len(tail)
                  else pure(i,a+j)) for i in range(-10,18)]
            assert all(any(z[k:k+5]) for k in range(24))
            windows.append([(v>>4)&((1<<20)-1) for v in segments(z)])
        for five in combinations(windows,5):
            assert rank(x for row in five for x in row)==20


def arm(w,s):
    # w is a six-bit word for positions 1..6, root position 0 unmarked.
    # 0 = failed inside the arm, +1 or -1 = even or odd open parity.
    b = [-1]+[i for i in range(13) if pure(i,s)]+[13]
    sign = 1
    for a,c in zip(b,b[1:]):
        if (sum(1<<i for i in range(a+1,c)) & (w<<1)).bit_count()%2:
            if a<0:
                sign = -1
            else:
                return 0
    return sign


def verify_arms():
    counts = Counter()
    for w in range(1,64):
        B = [arm(w,s) for s in (0,4)]
        A = [arm(w,s) for s in (1,5,2,3)]
        triple = B.count(1),A.count(1),A.count(-1)
        assert triple[0]+max(triple[1:])<=2
        if w==1:
            assert A==[1,1,-1,-1]
        else:
            assert sum(triple[1:])<=2
        counts[triple]+=1
    print('PASS 63 marked arm patterns',sorted(counts.items()))


def helper(i,m):
    if m%2 and i==m-2:
        return 1,m-1
    return (i+1)%m,(i+2)%m


def verify_helpers(m):
    forms = set()
    for i in range(m):
        j,k = helper(i,m)
        assert (j^k)&1
        forms.update(((i,),tuple(sorted((j,k))),tuple(sorted((i,j,k)))))
    assert len(forms)==3*m


def active_seeds(p):
    """Return (x, T, mass). Each x splits 12 units among T = 0..11."""
    even = sum(1<<i for i in range(0,p,2))
    odd = ((1<<p)-1) ^ even
    reps = [x for x in range(1<<p) if x&3 == 0]
    assert len(reps) == 1<<(p-2)
    for i,x in enumerate(reps):
        for t in range(12):
            a = max(12*i, t*len(reps))
            b = min(12*i+12, (t+1)*len(reps))
            if a<b:
                for y in [0,even,odd,even^odd]:
                    yield x^y,t,b-a


def phases(p,x):
    ans = []
    for i in range(p):
        j,k = helper(i,p)
        a,b = (x>>i)&1, ((x>>j)^(x>>k))&1
        ans.append((1,5,2,3)[2*a+b])
    return tuple(ans)


def seeds(p):
    # Common denominator 18*2^p makes the active mass exactly 2/3.
    for t in range(12):
        for phase in (0,4):
            yield (phase,)*p,t,1<<(p-2)
    for x,t,w in active_seeds(p):
        yield phases(p,x),t,w


def check_distribution(p):
    rows=list(seeds(p))
    W=18*(1<<p)
    assert sum(w for _,_,w in rows)==W and len(rows)<=2**p+56
    if p==4:
        assert len(rows)==72 and all(w==4 for _,_,w in rows)
    for i in range(p):
        c=Counter()
        for s,t,w in rows:
            c[s[i],t]+=w
        assert len(c)==72 and set(c.values())=={W//72}
    for i,j in combinations(range(p),2):
        c=Counter()
        for s,t,w in rows[24:]:
            c[s[i],s[j]]+=w
        assert len(c)==16 and set(c.values())=={W//24}
    # With a uniform arm phase independent of T, check actual seam numbering
    # for both ends, every path length modulo 6 and all seam differences.
    for l in range(96,102):
        for right in (False,True):
            c=Counter()
            for s,t,w in rows:
                a,b,k=(t//2,l-s[0]-2,l-32) if right else (s[0],t//2,24)
                c[(b-a)%6,2*((a-k)%6)+t%2]+=w
            assert len(c)==72 and set(c.values())=={W//72}


def four_arms():
    # Check all 2^25-1 nonempty patterns at a root of degree 4, using
    # equal response vectors as equivalence classes. 0 = reject.
    by_pattern=Counter(tuple(arm(m,s) for s in range(6)) for m in range(64))
    rows=list(seeds(4))
    dist=Counter({(0,(1<<72)-1,0):1})
    for i in range(4):
        new=Counter()
        for pattern,count in by_pattern.items():
            ok=sum(1<<k for k,(s,_,_) in enumerate(rows) if pattern[s[i]])
            odd=sum(1<<k for k,(s,_,_) in enumerate(rows) if pattern[s[i]]<0)
            for (marked,good,parity),num in dist.items():
                g=good&ok
                new[marked or pattern!=(1,)*6,g,(parity^odd)&g]+=count*num
        dist=new
    assert by_pattern[(1,)*6]==1
    hist=Counter()
    for (marked,good,parity),num in dist.items():
        for root in (0,1):
            if marked or root:
                bad=parity^((((1<<48)-1)<<24) if root else 0)
                hist[(good&~bad).bit_count()]+=num
    assert sum(hist.values())==2**25-1 and max(hist)==24
    print("PASS four full arms plus root",sum(hist.values()),"nonempty patterns, max",max(hist),"/72")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify_windows()
    print("PASS 120 periodic ranks and 6 x 792 seam ranks")
    verify_arms()
    for m in range(4,501):
        verify_helpers(m)
    for m in range(4,11):
        check_distribution(m)
    print("PASS helpers 4..500, weighted seeds and both seam orientations 4..10")
    four_arms()
