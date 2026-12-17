"""Local random cycle protocols. Python 3.10+ without -O. Exact certificate checks."""
from fractions import Fraction
from itertools import combinations
from random import Random
from cycle12 import P, TAIL, SHORT, schedule, run_checks, rank, short, local
from check_corridor import test_seams

C12 = [771,3084,658,3168,408,1061,538,1220,2090,1345,674,1108]
C18 = TAIL[3] + P + [57,450,2100] + P


def short_table(n):
    if n == 12:
        return C12
    if n == 18:
        return C18
    if n >= 24 and n % 6 == 0:
        return TAIL[3] + P + TAIL[3] + P * (n // 6 - 2)
    return schedule(n)


def pair_gap(z, rows):
    n = len(z)
    return min((Fraction(sum((x ^ z[i-d]).bit_count() for i, x in enumerate(z)),
                         2 * n * rows), n, d) for d in range(1, n))


def verify_short(n):
    if n < 6:
        short(n)
        rows = SHORT[n]
        for i in range(n):
            assert sum(w[i] == 'X' and w[i-1] == w[(i+1)%n] == 'Z' for w in rows) == 1
        return pair_gap([sum(1 << j for j, w in enumerate(rows) if w[i] == 'Z')
                         for i in range(n)], 6)
    z = short_table(n)
    assert len(z) == n and all(m.bit_count() == 4 and 0 < m < 4096 for m in z)
    for i, m in enumerate(z):
        assert not (m & z[i-1]) and (m & z[i-2]).bit_count() == 2
    checks = [run_checks(z, r) for r in range(12)]
    assert all(1 <= v.bit_count() <= 4 for row in checks for v in row)
    for sub in combinations(checks, 5):
        assert rank(v for row in sub for v in row) == n
    return pair_gap(z, 12)


def mask(d, j):
    if d < 0:
        return P[d % 6]
    return TAIL[j][d] if d < len(TAIL[j]) else P[(d-j) % 6]


def verify_long():
    assert local() == 120
    test_seams()
    for j in range(6):
        for d in range(-8, 16):
            m = mask(d, j)
            assert m.bit_count() == 4
            assert not (m & mask(d-1,j))
            assert (m & mask(d-2,j)).bit_count() == 2
    near = [sum((mask(d,j) ^ mask(d-h,j)).bit_count() for d in range(8)
                for j in range(6)) for h in range(1,8)]
    toggles = [sum(((mask(d,j) >> (2*s)) & 3) in (1,2) for j in range(6)
                   for s in range(6)) for d in range(8)]
    assert near == [384,192,332,206,290,220,288]
    assert sum(toggles) == 68
    p = Fraction(63,64)**62 / 64
    gap = p * min(sum(toggles), min(near)) / 144
    assert gap > Fraction(1,384)
    print('PASS 120 periodic identities, 6 x 792 seam ranks, marginals and isolation')
    print('Near counts',near,'single-coin toggles',toggles,'gap >=',float(gap))


def place_seams(proposals):
    n = len(proposals)
    assert n >= 64
    special = {i for i in range(n) if proposals[i] and
               not any(proposals[(i+d)%n] for d in range(-31,32) if d)}
    base = [32*i for i in range(n//32)]
    chosen = special | {i for i in base if not any((i+d)%n in special
                                                    for d in range(-31,32))}
    if len(chosen) == 1:
        assert n <= 125
        chosen.add((next(iter(chosen))+32)%n)
    seams = sorted(chosen)
    assert len(seams) >= 2 and all(32 <= (i-seams[u-1])%n <= 125
                                   for u,i in enumerate(seams))
    return seams


def axes(z):
    n = len(z)
    return ''.join('Z' if b else ('Y' if z[i-1] != z[(i+1)%n] else 'X')
                   for i,b in enumerate(z))


def greedy_colors(n, limit):
    colors = []
    for i in range(n):
        used = {colors[j] for j in range(max(0,i-limit),i)}
        used.update(colors[j] for j in range(max(0,min(i,i+limit-n+1))))
        c = 0
        while c in used:
            c += 1
        assert c <= 2*limit
        colors.append(c)
    return colors


def sample_word(n, rng, limit=None):
    """Independent draws by default. Pass limit >= 1000 to use shared colors."""
    if n < 3:
        raise ValueError('n must be at least 3')
    if n < 64:
        k = rng.randrange(n)
        if n < 6:
            w = rng.choice(SHORT[n])
        else:
            r = rng.randrange(12)
            w = axes([m>>r & 1 for m in short_table(n)])
        return w[k:]+w[:k]
    if limit is not None and limit < 1000:
        raise ValueError('limit must be at least 1000')
    colors = list(range(n)) if limit is None else greedy_colors(n,limit)
    sources = [(rng.randrange(64) == 0,rng.randrange(6),rng.randrange(2))
               for _ in range(max(colors)+1)]
    proposals, phases, coins = zip(*(sources[c] for c in colors))
    seams = place_seams(proposals)
    z = [None] * n
    for u,c in enumerate(seams):
        prev = seams[u-1]
        a = (phases[prev] - ((c-prev)%n)) % 6
        b = phases[c]
        j = (b-a) % 6
        label = 2*a + coins[c]
        for d in range((seams[(u+1)%len(seams)]-c)%n):
            z[(c+d)%n] = mask(d,j) >> label & 1
    assert None not in z
    return axes(z)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    gap = min(verify_short(n) for n in range(3,64))
    assert gap == (Fraction(1,54),18,9)
    print('PASS C3..C63, minimum gap and witness',gap)
    verify_long()
    rng = Random(314159)
    for n in range(64,400):
        for v in range(n if n < 126 else 1):
            place_seams([i == v for i in range(n)])
        for _ in range(4):
            w = sample_word(n, rng)
            assert 'ZZ' not in w+w and all('Z' in (w+w)[i:i+5] for i in range(n))
    for n in [999,1001,2001,2002,3207]:
        colors = greedy_colors(n,1000)
        assert all(colors[i]!=colors[i-h] for i in range(n) for h in range(1,min(n,1001)))
        w = sample_word(n,rng,1000)
        assert 'ZZ' not in w+w and all('Z' in (w+w)[i:i+5] for i in range(n))
    print('PASS supplementary seam placement, color assignment and sampler regressions')
