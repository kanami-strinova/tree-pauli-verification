"""Regression tests. Run with assertions enabled."""
import random
import sys
from solve6 import *
from subcubic import shapes
from d6_local import trees
from center import examples

def run():
    if not __debug__: raise RuntimeError('Run without -O')
    rng=random.Random(61825)
    total=0
    for D in range(4,8):
        num=0
        for group in database(D).values():
            for T,rows in group:
                assert distribution(T)==(sum(w for w,m in rows),Counter(w for w,m in rows))
                num+=1
                Z=[rng.sample(arm,len(arm)) for arm in T]
                rng.shuffle(Z)
                result,den=construct(Z)
                assert len(result)==len(rows)
                if num%37==1: assert check_dp(validate(Z),result)
                total+=len(rows)
        print('catalog',D,'relabelings',num,'cumulative rows',total,flush=True)
    count=0
    for T in trees(13):
        if degree(T)>7: continue
        assert construct(T,True)
        count+=1
    print('direct Pauli checks for all n<=13, D<=7:',count,flush=True)
    for T in shapes(3):
        assert construct(T,True)
    print('all 196 subcubic inputs projected and checked',flush=True)
    for r in range(1,9):
        for s in range(max(2,r),9):
            T=((r,),(s,))
            rows=broom(T)
            assert len(rows)==2*(1<<s)+2 and check_dp(T,rows)
            if size(T)<=18: assert test(T,rows)
    for T in examples():
        if len(T)>7:
            assert construct(T,True)
    assert mode(((7,),(7,),(5,5,5,5,5),(6,),(),())) is None
    try: construct(((7,),(7,),(5,5,5,5,5),(6,),(),()))
    except ValueError: pass
    else: raise AssertionError('uncertified input called exact')
    assert mode(((7,),(3,),()))=="threshold-lift"
    for t in [((7,4,1,2,4,7,2),(6,7,7,3)), ((7,),(2,0,2,1,0,2,1,2)), ((7,),(3,),())]:
        assert construct(t,True)
    assert mode(((9,),(9,))+((),)*7)=="existence-only"
    assert mode(((9,),(9,),(8,)*8))=="existence-only"
    print('double brooms, two arms, lifting, large centers and scope guard passed')
if __name__=='__main__':run()
