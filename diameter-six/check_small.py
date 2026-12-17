"""Exact finite checks for the diameter-six proof with m = d-1 = 8,9.

Only Python 3.10+ standard library is used. No source files or certificates
are read. All comparisons with asserted bounds use integers or Fractions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("This verifier requires Python assertions. Run without -O.")


def triples(items):
    return [tuple(int(c) for c in s) for s in items.split()]


DIRECTIONS = triples("001 010 012 101 102 110 111 112 120 121")
POINTS = list(product(range(3), repeat=3))*2 + triples(
    "122 121 100 112 120 200 020 111 002 102"
)


def labels(d, copies):
    table = [[sum(u*v for u,v in zip(direction, point)) % 3
              for point in POINTS*copies] for direction in DIRECTIONS[:d]]
    single = max(max(Counter(seq).values()) for seq in table)
    paired = max(max(Counter(zip(x,y)).values()) for x,y in combinations(table,2))
    assert single <= 22*copies and paired <= 9*copies
    A = 256*copies
    for seq in table:
        for q in (2,3,4):
            free = 1 << (q-2)
            counts = Counter()
            fine = []
            for ell in seq:
                fine.append(((counts[ell] % free) << 2) | (ell+1))
                counts[ell] += 1
            coarse = [k << 2 for k in range(free)]*(A//(4*free))
            assert len(fine) == len(coarse) == A//4
            assert max(Counter(fine+coarse).values()) <= A >> q
            for v in range(4,1 << q):
                zero = sum((z&v).bit_count()%2 == 0 for z in fine)
                assert max(zero,len(fine)-zero) <= A//8+3
    print("  GF(3) multiplicities, single/pair", single, paired)


def parity(z):
    return z.bit_count() & 1


def walsh(f):
    # Maximum absolute unnormalized correlation with every linear character.
    return max(abs(sum((-1)**(b ^ parity(z&a)) for z,b in enumerate(f)))
               for a in range(len(f)))


def quadratics():
    # The coefficient order is 12,13,14,23,24,34.
    monomials = [sum((((z>>i)&(z>>j))&1) << k
                     for k,(i,j) in enumerate(combinations(range(4),2)))
                 for z in range(16)]
    forms = []
    for a,b,c,d,e,f in product(range(2),repeat=6):
        if (a*f ^ b*e ^ c*d) != 1:
            continue
        v = a | b<<1 | c<<2 | d<<3 | e<<4 | f<<5
        forms.append([parity(v&z) for z in monomials])
    assert len(forms) == 28
    individual = max(walsh(f) for f in forms)
    restricted = max(walsh(f[::2]) for f in forms)
    pair = max(walsh([a^b for a,b in zip(f,g)]) for f,g in combinations(forms,2))
    assert (individual, restricted, pair) == (4,4,8)
    print("Quadratic forms",len(forms),"Walsh peaks /16, /8, /16:",
          individual,restricted,pair)


def probability(m):
    d = m+1
    A = 1 << m
    N = A//2
    copies = A//256
    print("m",m,"A",A)
    labels(d,copies)
    H = comb(A,N)
    # C[i][j] for j = 0...N. Binomial coefficients outside 0..i vanish.
    C = [[comb(i,j) for j in range(N+1)] for i in range(A+1)]
    tail = []
    for size in range(A+1):
        # tail[size][z] counts N-subsets meeting a fixed size-set in >=z points.
        cumul = [0]*(N+2)
        for k in range(N,-1,-1):
            cumul[k] = cumul[k+1] + C[size][k]*C[A-size][N-k]
        assert cumul[0] == H
        tail.append(cumul)

    def prob(w,R,S,B):
        # w,R,S,B are integer row counts, scaled in units 1/A.
        total = denom = 0
        for h in range(N+1):
            for u in range(R+1):
                v = N-h-u
                if not 0 <= v <= N-R:
                    continue
                ways = C[N][h]*C[R][u]*C[N-R][v]
                denom += ways
                at_least = A-w-B-u+1
                if at_least <= N:
                    total += ways*tail[S+h][max(0,at_least)]
        assert denom == H
        return Fraction(total,H*H)

    def worst(w):
        patterns = ((64,64,64),(128,128,0),(64,128,0),(128,64,0),(64,64,32))
        terms = [prob(w*copies, R*copies, S*copies, B*copies) for R,S,B in patterns]
        print("  w/256",w,"maximum tail",float(max(terms)))
        return max(terms)

    bare = Fraction(tail[N][3*A//8+1],H)
    K = 2*(A-1)
    terms = (comb(d,2)*m*m*K*K*worst(64),
             2*comb(d,2)*3*30*K*worst(70),
             comb(d,2)*3*30*30*worst(73),
             d*m*m*K*bare)
    print("  bare-arm tail",float(bare))
    print("  four union contributions",list(map(float,terms)))
    print("  union",float(sum(terms)))
    assert sum(terms) < (Fraction(164,1000) if m==8 else Fraction(105,100000000))


if __name__ == "__main__":
    quadratics()
    probability(8)
    probability(9)
