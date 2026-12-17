"""Independent checker. Reads only the two JSON files and the rank executable."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
import json
import os
import subprocess

here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Run the checker with Python assertions enabled.')


def load(name):
    data = (here.parent / name).read_bytes()
    records = json.loads(data)
    print(name, len(records), 'SHA256', sha256(data).hexdigest(), flush=True)
    return records


def adjacency(arms):
    parent = [-1]
    for arm in arms:
        x = len(parent)
        parent.append(0)
        for leaf_count in arm:
            y = len(parent)
            parent += [x] + [y] * leaf_count
    neighbors = [0 for _ in parent]
    for v in range(1, len(parent)):
        p = parent[v]
        neighbors[v] |= 1 << p
        neighbors[p] |= 1 << v
    return neighbors


def check_local(adj, rows):
    n = len(adj)
    total = sum(w for w, m in rows)
    assert total > 0 and total % 3 == 0
    assert len({m for w, m in rows}) == len(rows)
    assert all(isinstance(w, int) and w > 0 and 0 < m < (1 << n) for w, m in rows)
    for i, nb in enumerate(adj):
        blocked, patterns = 0, Counter()
        for w, m in rows:
            if m & (1 << i):
                patterns[m & nb] += w
            else:
                blocked += w
                assert m & nb == nb
        assert 3 * blocked == total
        assert len(patterns) == 2 ** nb.bit_count() and len(set(patterns.values())) == 1


def expected_minimal_sets(rows):
    freq = Counter(w for w, m in rows)
    threshold = sum(freq.elements()) // 3
    count = 0
    for picks in product(*(range(v + 1) for v in freq.values())):
        mass = sum(p * w for p, w in zip(picks, freq))
        if mass > threshold and all(not p or mass - w <= threshold for p, w in zip(picks, freq)):
            count += prod(comb(n, p) for n, p in zip(freq.values(), picks))
    return count


def check_ranks(records):
    cases = []
    stream = []
    for arms, rows in records:
        adj = adjacency(arms)
        check_local(adj, rows)
        cases.append((len(adj), len(rows), expected_minimal_sets(rows)))
        stream.extend([f'{len(adj)} {len(rows)}', ' '.join(map(str, adj))])
        stream.extend(f'{w} {m}' for w, m in rows)
    exe = here / ('rank.exe' if os.name == 'nt' else 'rank')
    bad = ['ZXZXZX', 'ZYYZXZ', 'XZXZYY', 'XZYYZX', 'YYZYYZ', 'YXXXXY']
    negative = '6 6\n2 5 10 20 40 16\n' + ''.join(
        '1 %d\n' % sum((c != 'Z') << j for j, c in enumerate(word)) for word in bad)
    reject = subprocess.run([str(exe)], input=negative, text=True, capture_output=True)
    assert reject.returncode != 0 and 'Rank failure' in reject.stderr
    print('Negative control: P6 with gap 1/2 rejected as expected.', reject.stderr.strip())
    output = subprocess.run([str(exe)], input='\n'.join(stream) + '\n',
                            check=True, text=True, stdout=subprocess.PIPE).stdout.splitlines()
    assert len(output) == len(records)
    for idx, ((n, k, goal), result) in enumerate(zip(cases, output), start=1):
        count, rank = map(int, result.split())
        assert (count, rank) == (goal, n)
        print(f'{idx:2}: n={n:2} rows={k:2} minimal_overweight={count:7} min_rank={rank:2}')
    print('Certificates:', len(cases), 'rank tests:', sum(x[2] for x in cases),
          'covered nonzero errors:', sum((1 << n) - 1 for n, k, count in cases), flush=True)


@lru_cache(None)
def arm_bounds(arm, t):
    # In units of 1/8 of scaled mass, with (root, arm) activity bits
    # (0,1) or (1,1), then (1,0). Count admissible child patterns.
    on = 0
    width = 2 ** len(arm)
    if width <= t:
        for mask in range(width):
            if all(not (mask >> j & 1) or (1 << k) <= t for j, k in enumerate(arm)):
                on += 8 // width
    off = 8 if all((1 << k) <= t for k in arm) else 0
    return on, off


@lru_cache(None)
def lower(shape):
    # D = largest 2^(degree-1) at an active vertex.
    # For D in {1,2,4,8}, D = 8 - 4[D<=4] - 2[D<=2] - [D<=1].
    cost = 24 * 8
    width = 2 ** (len(shape) - 1)
    for t in (1, 2, 4):
        bounds = [arm_bounds(a, t) for a in shape]
        blocked = min(on for on, off in bounds)
        slots = prod(int(on > 0) + int(off > 0) for on, off in bounds)
        active = min(8 * slots // width, min(on + off for on, off in bounds)) if width <= t else 0
        cost -= t * (blocked + active)
    assert cost % 8 == 0
    return cost // 8


def standard(arms):
    return tuple(sorted(tuple(sorted(a)) for a in arms))


@lru_cache(None)
def reduced(arm):
    # Remove one terminal vertex. An empty arm is handled separately.
    out = set()
    for j, leaves in enumerate(arm):
        a = arm[:j] + arm[j+1:]
        out.add(tuple(sorted(a + (leaves - 1,))) if leaves else a)
    return out


def pruned(shape):
    for i, arm in enumerate(shape):
        if i and shape[i-1] == arm:
            continue
        rest = shape[:i] + shape[i+1:]
        deep = sum(bool(a and a[-1]) for a in rest)
        if not arm:
            if deep >= 2:
                yield rest
        else:
            for child in reduced(arm):
                if deep >= 2 or (child and child[-1]):
                    yield tuple(sorted(rest + (child,)))


def check_cover(records, degree, expected):
    certs = {standard(t): len(rows) for t, rows in records}
    assert len(certs) == len(records)
    top = ((degree - 1,) * (degree - 1),) * degree
    # Each layer has one fewer vertex. Forward every valid witness through
    # leaf deletion, retaining only those at the child's local lower bound.
    layer = {top: None}
    histogram = Counter()
    found = set()
    while layer:
        pending = {}
        for shape, witness in layer.items():
            need = lower(shape)
            if shape in certs:
                assert need == certs[shape] and witness is None
                found.add(shape)
                witness = shape
            assert witness is not None and certs[witness] == need, (shape, need, witness)
            histogram[need] += 1
            for smaller in pruned(shape):
                # A larger-cost witness is not passed on as optimal.
                assert lower(smaller) <= need
                if smaller not in pending or not pending[smaller]:
                    pending[smaller] = witness if lower(smaller) == need else None
        layer = pending
    assert found == set(certs)
    print('Degree <=', degree, 'matching lower bounds:', sorted(histogram.items()))
    print('Optimal coverage', sum(histogram.values()), 'maximal shapes', len(found), flush=True)
    deep = comb(2 * degree - 1, degree - 1) - degree
    formula = sum(comb(deep + j - 1, j) * comb(degree + d - j - 1, d - j)
                  for d in range(2, degree + 1) for j in range(2, d + 1))
    assert sum(histogram.values()) == expected == formula


if __name__ == '__main__':
    degree4 = load('degree4.json')
    subcubic = load('subcubic.json')
    assert len(subcubic) == 8 and len(degree4) == 33
    assert all(record in degree4 for record in subcubic)
    check_ranks(degree4)
    check_cover(subcubic, 3, 196)
    check_cover(degree4, 4, 81096)
