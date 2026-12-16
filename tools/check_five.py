"""Exhaust diameter-five shapes using Pauli equations, without the component test.

Run python -B tools/check_five.py from the project root. No dependencies.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
import sys

if __package__:
    from .solve import construct
else:
    from solve import construct


def parts(size, limit):
    if not size:
        yield ()
    for k in range(min(size,limit),0,-1):
        for rest in parts(size-k,k):
            yield (k-1,)+rest


def profiles(limit):
    # Each side is an integer partition into arm sizes, with at least one
    # size >= 2. Pair unordered sides since the middle edge is intrinsic.
    groups = {n:[x for x in parts(n,n) if x[0]>0] for n in range(2,limit-3)}
    for size in range(6,limit+1):
        for left in range(2,(size-2)//2+1):
            right = size-2-left
            if right == left:
                yield from combinations_with_replacement(groups[left],2)
            else:
                for a in groups[left]:
                    for b in groups[right]:
                        yield a,b


def fixture(left,right):
    edges = [(0,1)]
    for center, group in enumerate((left,right)):
        for k in group:
            v = len(edges)+1
            edges.append((center,v))
            for _ in range(k):
                edges.append((v,len(edges)+1))
    return edges


def direct_cost(L,R):
    # Independently sum per-pattern maxima using replicated sorted demands.
    def demands(side):
        out=[1]
        for k in side:
            out += [max(1 << k,d) for d in out]
        return sorted(out)
    x,y = demands(L),demands(R)
    a,b = len(x),len(y)
    d = max(a,b)
    return (sum(max(a,f,y[-1])//a for f in x)+sum(max(b,g,x[-1])//b for g in y)+
            sum(max(d,x[z*a//d],y[z*b//d])//d for z in range(d)))


@lru_cache(maxsize=1)
def bit_columns(n):
    all_bits=(1 << (1 << n))-1
    return all_bits, [all_bits//((1 << (1 << i))+1) << (1 << i) for i in range(n)]


def accepted(n, nb, word):
    # Row reduction on the actual compatible stabilizer equations. Each bit
    # of the returned integer is indexed by a different graph-basis error.
    basis={}
    for v,axis in enumerate(word):
        eq = {"X":nb[v], "Y":nb[v]^(1 << v), "Z":1 << v}[axis]
        while eq:
            top=eq.bit_length()-1
            if top not in basis:
                basis[top]=eq
                break
            eq ^= basis[top]
    full, columns=bit_columns(n)
    out=full
    for j in range(n):
        if j in basis:
            continue
        kernel=1 << j
        odd=columns[j]
        for pivot in sorted(basis):
            if (basis[pivot]&kernel).bit_count()&1:
                kernel |= 1 << pivot
                odd ^= columns[pivot]
        out &= ~odd
    return out


def check(L,R):
    edges = fixture(L,R)
    n=len(edges)+1
    results, info=construct(edges)
    if info["mode"] != "exact-diameter-five" or len(results["settings"]) != direct_cost(L,R):
        raise ArithmeticError(("support mismatch", L,R))
    nb=[0]*n
    for i,j in edges:
        nb[i] |= 1 << j
        nb[j] |= 1 << i
    total=results["denominator"]
    counts=[0]*total.bit_length()
    for row in results["settings"]:
        m = row["numerator"]
        if m < 1 or m & (m-1):
            raise ArithmeticError("not dyadic")
        hit=accepted(n,nb,row["pauli"])
        k=m.bit_length()-1
        while hit:
            counts[k],hit=counts[k]^hit,counts[k]&hit
            k+=1
    if sum((bits&1)<<k for k,bits in enumerate(counts)) != total:
        raise ArithmeticError("target rejected")
    active=bit_columns(n)[0] ^ 1
    best=0
    for digit in reversed(counts):
        best *= 2
        if active & digit:
            active &= digit
            best += 1
    if 3*best != total:
        raise ArithmeticError(("gap mismatch",L,R,best,total))
    return n


if __name__=="__main__":
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 16
    if not 6<=limit<=18:
        raise SystemExit("supported vertex limit is 6 through 18")
    tally=Counter(check(L,R) for L,R in profiles(limit))
    print("by vertex count",sorted(tally.items()))
    print("passed",sum(tally.values()),"shapes")
    print("nonzero syndromes checked",sum(number*((1 << n)-1) for n,number in tally.items()))
