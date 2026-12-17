"""Exercise the lift, including simultaneous growth at both internal levels."""
if not __debug__:
    raise RuntimeError("Use Python with checks enabled.")

from random import Random
from collections import Counter
from lift import lift,levels
from solve6 import project,distribution,validate
from subcubic import shapes, test, size
from degree4 import check_dp

def check(T,dp=True):
    T=validate(T)
    rows=lift(T,project)
    D,H=distribution(T)
    assert Counter(w for w,z in rows)==H and sum(w for w,z in rows)==D
    if dp:
        assert check_dp(T,rows)
        if size(T)<=18: assert test(T,rows)
    return len(rows)

def run():
    count=0
    for T in shapes(3):
        check(T)
        count+=1
    print("subcubic",count)
    examples=[
        ((7,),(1,),()),
        ((2,0,0,1,2,1,2),(1,7)),
        ((0,1,2,2,0,2,2,0),(3,8),(0,)),
        ((7,),(7,),(3,)),((8,),(7,),(6,)),
        ((1,1,1,0,2,0,2),(2,1,2,1,2,2,1),(7,1)),
        ((2,1,1,1,0,0,1),(8,3),(6,4)),
        ((1,4,2,4,1,3,1),(3,2,2,1,1,1,4,4),(7,7,0),(8,7)),
        ((1,2,0,1,1,0,7,2),(1,)),
        ((8,7,7,7,7,7,7),(7,1)),
        ((7,0,7,0,7,0,7,0),(2,1,1)),
        ((0,1,0,1,1,0,0,1),(1,),(),(),(),(),(),()),
    ]
    for t in examples:
        m,K=levels(t)
        if K and m+len(K)>6:
            print("outside finite scope",t,m,K)
            continue
        print("n",size(t),"m",m,"keep",K,"support",check(t),flush=True)
    rng=Random(317)
    count=full=0
    for _ in range(240):
        d=rng.randint(2,5)
        t=tuple(tuple(rng.choice([0,1,1,2,3,4,6,7]) for _ in range(rng.randint(1,rng.choice([2,3,7])))) for i in range(d))
        m,K=levels(t)
        if sum(map(any,t))<2 or (K and m+len(K)>6): continue
        do_dp=size(t)<=30
        check(t,do_dp)
        count+=1
        full+=do_dp
    print("additional profiles",count,"DP",full)
if __name__=='__main__': run()
