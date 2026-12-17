"""Python 3.10+, standard library. Verify the finite part of the all-cycle certificate.
Run python -B cycle12.py. See cycle12.md for the step from finite tests to all lengths.
Vertices i and row numbers r start at zero. A 1 in bit r of Z[i] means blocked.
"""
from itertools import combinations, product
from collections import Counter

P = [771, 3084, 51, 204, 816, 3264]
TAIL = {
    0: [],
    1: [284, 1091, 564, 3264, 57, 450, 2100],
    2: [537, 1122, 773, 3090, 393, 1076, 840, 2212],
    3: [58, 449, 2100],
    4: [537, 2210, 277, 3264],
    5: [53, 1410, 2104, 1665, 92],
}
EXCEPT = {
    7: [771, 3084, 354, 2181, 312, 581, 1176],
    8: [771, 3084, 306, 2244, 531, 1188, 281, 2244],
    9: [771, 3084, 705, 1080, 2179, 792, 2086, 960, 3120],
    11: [771, 3084, 163, 1796, 209, 2310, 1049, 2848, 1232, 554, 2132],
}
SHORT = {
    3: ['XXX','XZZ','YYY','YYY','ZXZ','ZZX'],
    4: ['XYXY','XZXZ','YXYX','YZZY','ZXZX','ZYYZ'],
    5: ['XXXXX','XZYYZ','YYZXZ','YZXZY','ZXZYY','ZYYZX'],
}
def schedule(n):
    assert n >= 6
    if n in EXCEPT:
        return EXCEPT[n]
    tail=TAIL[n%6]
    k,r=divmod(n-len(tail),6)
    assert r==0 and k>=1
    return P*k+tail

def rank(rows):
    pivot={}
    for v in rows:
        while v:
            i=v.bit_length()
            if i not in pivot:
                pivot[i]=v
                break
            v^=pivot[i]
    return len(pivot)

def run_checks(z,r):
    """Each run of active vertices between two consecutive blocked sites."""
    n=len(z)
    blocks=[i for i,x in enumerate(z) if x>>r&1]
    assert blocks
    return [sum(1<<(i%n) for i in range(a+1,b))
            for a,b in zip(blocks,blocks[1:]+[blocks[0]+n])]

def finite(n):
    z=schedule(n)
    assert len(z)==n and all(0<=x<4096 and x.bit_count()==4 for x in z)
    checks=[run_checks(z,r) for r in range(12)]
    assert all(1<=v.bit_count()<=4 for row in checks for v in row)
    for i,x in enumerate(z):
        assert all(x!=z[(i+d)%n] for d in (1,2,3))
        assert not(x&z[i-1]) and (x&z[i-2]).bit_count()==2
    lists=list(combinations(checks,5))
    assert len(lists)==792
    for sub in lists:
        assert rank(v for row in sub for v in row)==n
    return max(v.bit_count() for row in checks for v in row)

def short(n):
    """Use all compatible checks on each short cycle."""
    masks=[]
    for word in SHORT[n]:
        good=[]
        for x in range(1<<n):
            def ok(i):
                a=x>>i&1
                b=(x>>((i-1)%n)^x>>((i+1)%n))&1
                if word[i]=='Z': return not a
                if word[i]=='X': return not b
                return a==b
            if all(map(ok,range(n))): good.append(x)
        for i in range(n):
            assert any((v>>i)&1 for v in good)==(word[i]!='Z')
        masks.append(good)
    for i in range(n): assert Counter(w[i] for w in SHORT[n])=={'X':2,'Y':2,'Z':2}
    assert len({tuple(w[i]=='Z' for w in SHORT[n]) for i in range(n)})==n
    for sub in combinations(masks,3):
        assert rank(v for row in sub for v in row)==n

def local():
    """Check reconstruction using intervals strictly between blocked endpoints.
    Window 0..12 represents center i at position 6 plus offsets -6..6.
    """
    assert all(P[i]==sum(3<<(2*s) for s in range(6) if (i-s)%6 in (0,2)) for i in range(6))
    count=0
    for i in range(6):
        for triple in combinations(range(6),3):
            rows=[]
            for s in triple:
                b=[j for j in range(13) if (i+j-6-s)%6 in (0,2)]
                rows.extend(sum(1<<k for k in range(a+1,c)) for a,c in zip(b,b[1:]))
            assert rank(rows)==rank(rows+[1<<6])
            count+=1
    return count

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O')
    assert len(set(P))==6
    for n in range(3,6): short(n)
    print('PASS C3,C4,C5: six equal-weight rows with full compatible checks')
    print('PASS periodic local reconstructions:',local())
    maxrun=0
    for n in range(6,27): maxrun=max(maxrun,finite(n))
    print('PASS C6..C26: all 792 five-row ranks at each length; maximum run',maxrun)
    # Additional nonessential regression tests.
    for n in [27,28,29,30,31,32,73,99]: assert finite(n)<=4
    print('PASS optional regression C27..C32,C73,C99')
    print('PASS distinct blocked-row masks within cycle distance three')
