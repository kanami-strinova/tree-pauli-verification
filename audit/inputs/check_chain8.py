"""Exact single-chain bad-event upper bounds for b=8, j=3, j=4, j>=5.

The supplied table is a permutation of the integers 1..127. Entry t
(positions start at 1) represents a complement pair with b-bit first
member (0,entry). Positions 2**(b-i)..2**(b-i+1)-1 go to age i.
"""
from functools import lru_cache
from math import comb
from pathlib import Path

m = 256
TABLE = Path(__file__).with_name("walsh8_D30.txt")


def walsh():
    values = [0] + list(map(int, TABLE.read_text().split()))
    assert sorted(values) == list(range(128))
    for h in range(1, 256):
        # Sum of (-1)**(h dot x) divided by two within each age group.
        # The special age-9 and age-10 singletons remain separate.
        w = []
        for i in range(2, 9):
            s = 0
            for u in values[2**(8-i):2**(9-i)]:
                s += 1 - 2*((u & h).bit_count() % 2)
                s += 1 - 2*(((255-u) & h).bit_count() % 2)
            assert s % 2 == 0
            w.append(s // 2)
        assert 2*sum(w) + (1-2*(h.bit_count() % 2)) + 1 == 0
        yield w


@lru_cache(None)
def hg(k, n):
    # PMF numerators for Hypergeom(256,k,n) with denominator C(256,n).
    return tuple(comb(k,i)*comb(m-k,n-i) for i in range(min(k,n)+1))


@lru_cache(None)
def thin(n):
    # Draw Z ~ HG(256,128,n) and retain each success independently w.p. 1/2.
    # Return PMF numerators with denominator C(256,n)*2**n.
    return tuple(sum(w*comb(i,j)*(1 << (n-i))
                     for i,w in enumerate(hg(128,n)) if i >= j)
                 for j in range(31))


@lru_cache(None)
def check_tail(j, b2, threshold):
    if threshold <= 0:
        return
    assert threshold <= 30
    if j == 3:
        numerator = sum(hg(128,128)[:threshold])
        denominator = comb(m,128)
        assert numerator*2**60 < denominator
    elif j == 4:
        a = hg(128,64)
        b = hg(64+b2,128)
        numerator = sum(v*sum(b[:threshold-i]) for i,v in enumerate(a[:threshold]))
        denominator = comb(m,64)*comb(m,128)
        assert numerator*2**74 < denominator
    else:
        # x = the number of rows in Y with a blocked. The other m-x rows have
        # a active, necessarily at age <=8, so a's child u is fair in each group.
        # Use the convex majorant (threshold-X)_+ of 1{X < threshold}.
        for x in range(m+1):
            n = m-x
            a = thin(n)
            b = hg(64+b2,x)
            numerator = sum((threshold-i-k)*v*w
                            for i,v in enumerate(a[:threshold])
                            for k,w in enumerate(b[:threshold-i]))
            denominator = comb(m,n)*comb(m,x)*(1 << n)
            assert numerator*2**62 < denominator


def main():
    table = list(walsh())
    max_abs = max(abs(w[0]) for w in table)
    assert max_abs == 14
    print("b=8, maximum absolute age-2 excess", max_abs)
    for j, exponent in ((3,60),(4,74),(5,62)):
        tests = set()
        for w in table:
            for sign in (-1,1):
                # All ages 2..min(j-1,4) have the same sign. Allow arbitrary
                # signs above. The two terminal singletons cost at most 1 total.
                threshold = sign*sum(w[:j-2]) + sum(map(abs,w[j-2:])) + 1
                tests.add((sign*w[0], threshold))
        for pair in tests:
            check_tail(j,*pair)
        print(f"j{'>=' if j==5 else '='}{j}, max threshold "
              f"{max(d for _,d in tests)}, probability below 2^-{exponent}")


if __name__ == "__main__":
    main()
