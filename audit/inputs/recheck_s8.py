"""Independent integer check for the age-8 pair table."""
from pathlib import Path
from math import comb, log2
from functools import lru_cache
from fractions import Fraction


def scores():
    seq = (Path(__file__).parent / "walsh8_D30.txt").read_text()
    pairs = [0] + list(map(int, seq.split()))
    assert sorted(pairs) == list(range(128))
    a = [None] * 256
    a[0], a[255] = 10, 9
    for t, word in enumerate(pairs[1:], 1):
        a[word] = a[255-word] = 9-t.bit_length()
    assert [a.count(j) for j in range(2,11)] == [128,64,32,16,8,4,2,1,1]
    for h in range(1,256):
        v = [0]*11
        for x, stage in enumerate(a):
            v[stage] += (-1)**((h & x).bit_count())
        assert not sum(v)
        yield v


@lru_cache(None)
def draw(n, k):
    # In a uniformly chosen k-subset of [256], how many are among the first n?
    return [comb(n, i)*comb(256-n, k-i) if i <= k else 0 for i in range(31)]


@lru_cache(None)
def thin(n):
    # [z^128] (1+z)^(256-n) (2+z+zy)^n, truncated in y.
    coeffs = []
    for i in range(31):
        coeffs.append(comb(n, i)*sum(
            comb(256-n, 128-i-l)*comb(n-i,l)*2**(n-i-l)
            for l in range(min(128-i,n-i)+1)))
    return coeffs


@lru_cache(None)
def tails(j, b2, d):
    if d <= 0:
        return Fraction(), 0
    k = 64+b2
    if j == 3:
        return Fraction(sum(draw(128,128)[:d]), comb(256,128)), 128
    if j == 4:
        x1, x2 = draw(64,128), draw(128,k)
        return Fraction(sum(x1[i]*sum(x2[:d-i]) for i in range(d)),
                        comb(256,128)*comb(256,k)), 128
    highest = Fraction()
    arg = 0
    for x in range(257):
        x1, x2 = thin(256-x), draw(x,k)
        numerator = sum(x1[i]*sum(x2[z]*(d-i-z) for z in range(d-i))
                        for i in range(d))
        value = Fraction(numerator, comb(256,128)*2**(256-x)*comb(256,k))
        if value > highest:
            highest, arg = value, x
    return highest, arg


def verify():
    vals = list(scores())
    peak = max(abs(v[2]) for v in vals)//2
    print("Maximum absolute age-2 excess =", peak)
    assert peak <= 16
    for j, limit in ((3,60), (4,74), (5,62)):
        tests = {}
        for h,v in enumerate(vals,1):
            for sign in [-1,1]:
                twice = sign*sum(v[2:j])+sum(map(abs,v[j:]))
                assert twice%2 == 0
                d = twice//2
                key = sign*v[2]//2
                if d > tests.get(key,(0,0))[0]:
                    tests[key] = d, h
        p,x,d,h,b2 = max((*tails(j, b2, d),d,h,b2)
                        for b2,(d,h) in tests.items())
        assert p*2**limit < 1
        print("j=",j,"max D=",max(d for d,h in tests.values()),
              "worst tail at (x,D,h,b2)",(x,d,h,b2),
              "-log2(bound)=",log2(p.denominator)-log2(p.numerator))
    def exponent(s):
        # A worst case for both singleton classes, tolerate the bigger peak 16.
        v = 10+96+Fraction(3*s,2)-Fraction(9*s*s,1536)
        return 2*(Fraction(127,2)+Fraction(3*s,16))**2/v
    e, s = min((exponent(s),s) for s in range(257))
    assert e > 63
    print("Incomparable bound, lower exponent", e, float(e), "at s =", s)


if __name__ == '__main__':
    verify()
