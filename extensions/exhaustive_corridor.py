"""Exact additional checks with no use of rank(), GF(2) elimination or run_checks().
Run: python -B exhaustive_corridor.py  (Python 3.10+ only).
For a width-w set of mutable sites, bit index j of each large integer denotes
the outcome for the j-th subset of those sites; i.e. all 2**w subsets are packed.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from cycle12 import P, TAIL


def need(cond, tag):
    if not cond:
        raise ValueError(tag)


@lru_cache(None)
def data(w):
    count=1<<w
    allsets=(1<<count)-1
    bits=[]
    for j in range(w):
        on=1<<j
        word=((1<<on)-1)<<on
        size=2*on
        while size<count:
            word |= word<<size
            size*=2
        bits.append(word)
    return allsets,bits


def histogram(zrows,w,lo=0,closed=True):
    # Site lo+k holds mark k. Remaining sites are guaranteed unmarked.
    # closed=True permits tests of the two end fragments. Otherwise we use
    # only complete checks strictly between blockers, ignoring both ends.
    full,marks=data(w)
    multiplicity=[full]+[0]*len(zrows)
    for i,zrow in enumerate(zrows):
        odd=0
        passed=full
        started=closed
        for p,blocked in enumerate(zrow):
            if blocked:
                if started: passed &= ~odd
                started=True
                odd=0
            elif lo<=p<lo+w:
                odd ^= marks[p-lo]
        if closed: passed &= ~odd
        # In-place descending update: every old outcome either moves up
        # one counter or stays, depending on this setting's test.
        for k in range(i+1,-1,-1):
            multiplicity[k] = ((multiplicity[k] & ~passed) |
                               (multiplicity[k-1] & passed if k else 0))
    need(multiplicity[-1]&1,'empty syndrome was rejected')
    hist=[(x&~1).bit_count() for x in multiplicity]
    need(sum(hist)==(1<<w)-1,'outcome count')
    return hist


def periodic_and_arms():
    # Direct 13-site test for both free endpoints, every phase offset.
    # Also test all marked sets that include the center with incomplete
    # end segments ignored (the 120 local rank claims).
    histset=set()
    for anchor,step in product(range(6),(1,-1)):
        zrows=[[(P[(anchor+step*i)%6]>>(2*r))&1 for i in range(13)] for r in range(6)]
        hist=histogram(zrows,13)
        need(hist[2]>0 and not any(hist[3:]),('arm',anchor,step,hist))
        histset.add(tuple(hist[:3]))
        # All 4096 patterns on the other sites, with center forced marked.
        accepted=[0]*4096
        for row in zrows:
            prev=False
            intervals=[]
            mask=0
            for i,z in enumerate(row):
                if z:
                    if prev: intervals.append(mask)
                    mask=0
                    prev=True
                else: mask |= 1<<i
            for j in range(4096):
                w=(j&63)|64|((j>>6)<<7)
                accepted[j]+=int(all((m&w).bit_count()%2==0 for m in intervals))
        need(max(accepted)<=2,('local center',anchor,step))
    print('13-site arms, 8191 nonempty syndromes per orientation and offset, pass histograms:',sorted(histset))
    print('13-site interiors, all 4096 center-marked patterns per orientation and offset PASS')


def seam():
    # Rebuild each table on a 28-site interval [-10,17], including the
    # four unmarked sites on each end. No seam_bit() is used.
    for j in range(6):
        T=TAIL[j]
        need(len(T)%6==j and len(T)<=8,('length',j))
        masks=[P[i%6] for i in range(-10,0)]+T+[P[(i-len(T))%6] for i in range(len(T),18)]
        need(len(masks)==28,'seam window')
        zrows=[[m>>r&1 for m in masks] for r in range(12)]
        for row in zrows:
            need(all(any(row[i:i+5]) for i in range(24)),('long active run',j))
            need(any(row[:4]) and any(row[-4:]),('insufficient guards',j))
        hist=histogram(zrows,20,lo=4,closed=False)
        need(hist[4]>0 and not any(hist[5:]),('seam',j,hist))
        print('seam',j,'1048575 nonempty syndromes, pass counts 0..4:',hist[:5])


def guard_geometry():
    # Verify inclusion / disjointness identities for both seam windows.
    for length in range(96,205):
        allsites=set(range(1,length))
        pure=[range(1,24),range(32,length-32),range(length-24,length)]
        eliminated={v for R in pure for v in R if v-6 in R and v+6 in R}
        left={*range(1,7)}
        right={*range(length-6,length)}
        centers=set()
        windows=set()
        for c in (24,length-32):
            W=set(range(c-10,c+18))
            J=set(range(c-6,c+14))
            need(not windows&W and W<=allsites,'seam overlap')
            need(W-J<=eliminated,'guards not forced unmarked')
            need(len(W-J)==8 and len(J)==20,'seam dimensions')
            windows.update(W)
            centers.update(J)
        need(allsites-eliminated == left|right|centers,'partition')
        need(not (left|right)&windows,'arm overlap')
        need(all(i in eliminated for i in list(range(7,13))+list(range(length-12,length-6))),'arm guards')
    print('corridor geometry 96..204 PASS')


if __name__=='__main__':
    periodic_and_arms()
    seam()
    guard_geometry()
