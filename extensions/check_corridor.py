"""Verify the local linear-algebra certificates for joining arbitrary long corridors.
Python 3.10+, standard library. Run with python -B check_corridor.py, no -O.
Uses row indexing and masks from the accompanying cycle12.py.
"""
from itertools import combinations, product
from collections import Counter
from cycle12 import TAIL, local, rank

def blocked(position,phase):
    return (position-phase)%6 in (0,2)

def seam_bit(x, left, right, c, bit):
    # x is the position relative to c, the first physical index of an eight-site slot.
    j=(right-left)%6
    tail=TAIL[j]
    label=2*((left-c)%6)+bit
    if x<0: return blocked(c+x,left)
    if x<len(tail): return bool(tail[x]>>label&1)
    return blocked(c+x,right)

def checks(z,start,stop,open_ends=False):
    # Restrict complete run checks to marked interval start,...,stop-1.
    B=[i for i,u in enumerate(z) if u]
    if open_ends: B=[-1]+B+[len(z)]
    return [sum(1<<(j-start) for j in range(max(a+1,start),min(b,stop)))
            for a,b in zip(B,B[1:])]

def test_seams():
    for j in range(6):
        assert len(TAIL[j])<=8 and len(TAIL[j])%6==j
        for c in range(6):
            by_label=[None]*12
            for left,bit in product(range(6),range(2)):
                right=(left+j)%6
                z=[seam_bit(x,left,right,c,bit) for x in range(-10,18)]
                label=2*((left-c)%6)+bit
                assert by_label[label] is None
                assert z==[seam_bit(x,label//2,(label//2+j)%6,0,label%2) for x in range(-10,18)]
                assert all(any(z[p:p+5]) for p in range(24))
                by_label[label]=checks(z,4,24)
            if c==0: reference=by_label
            else: assert by_label==reference
        # Only 20 central sites may contain marks, all outside checks can be ignored.
        for sub in combinations(reference,5):
            assert rank(v for row in sub for v in row)==20

def test_arms():
    # An arm starts at the core endpoint and runs for 12 further positions.
    # Test every possible phase, both orientations and all triples.
    for step in [-1,1]:
        for anchor in range(6):
            V=[checks([blocked(anchor+i*step,s) for i in range(13)],0,13,True)
               for s in range(6)]
            for sub in combinations(V,3):
                assert rank(v for row in sub for v in row)==13

def test_glue():
    # Six lengths account for the right endpoint position modulo six.
    for length in range(96,102):
        a=24
        b=length-32
        assert a+8<=b
        for lr,rr,mid,bit,bit2 in product(range(6),range(6),range(6),range(2),range(2)):
            z=[seam_bit(i-a,lr,mid,a,bit) if i<b
               else seam_bit(i-b,mid,rr,b,bit2) for i in range(length+1)]
            assert all(any(z[p:p+5]) for p in range(length-3))
            for x,y,s in [(0,24,lr),(32,length-32,mid),(length-24,length+1,rr)]:
                assert all(z[p]==blocked(p,s) for p in range(x,y))
            for c,left,right,coin in [(a,lr,mid,bit),(b,mid,rr,bit2)]:
                assert z[c-10:c+18]==[seam_bit(j,left,right,c,coin) for j in range(-10,18)]
        # Weighted phase count for matching one endpoint (the other may be dependent).
        for anchor in (0,length):
            counts=Counter()
            for event,mass in [(True,1),(False,2)]:
                admitted=[s for s in range(6) if blocked(anchor,s)==event]
                assert len(admitted)==2*mass
                for s in admitted:
                    counts[s]+=mass*2//len(admitted)
            assert counts==Counter(range(6))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O')
    assert local()==120
    print('PASS 120 local reconstruction ranks')
    test_seams()
    print('PASS 6 seams x 792 five-label rank tests on 20 possible marks, all offsets')
    test_arms()
    print('PASS 13-site arms in both orientations, all phase shifts and triples')
    test_glue()
    print('PASS two seams on lengths 96..101, all triples of phases and both local coins')
