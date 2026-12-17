"""Exact GF(2) edge-flow check for the two larger families. No imports from search."""
if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from collections import Counter
import sys
from verify import load, adjacency, check_local, standard


def rank(equations):
    pivots = {}
    for r in equations:
        while r:
            i = r.bit_length()
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    return len(pivots)


def pauli_check(adj, active):
    # The row space of the compatibility matrix consists of accepted errors.
    # Compare it to the incidence-image model (active edge and blocked unit).
    pauli, generators = [], []
    for v, neighbors in enumerate(adj):
        unit = 1 << v
        if not active & unit:
            pauli.append(unit)
            generators.append(unit)
        else:
            pauli.append(neighbors ^ (unit if (neighbors & active).bit_count() & 1 else 0))
            ends = neighbors & active & (unit - 1)
            while ends:
                bit = ends & -ends
                generators.append(unit | bit)
                ends ^= bit
    dim = rank(pauli)
    assert dim == len(generators) == rank(generators) == rank(pauli + generators)


def flows(adj, rows):
    # Represent rows by unary integer weights; every bit is one unit.
    total = sum(w for w, m in rows)
    threshold = total // 3
    all_bits = (1 << total) - 1
    active = []
    for v in range(len(adj)):
        m = 0
        for w, word in rows:
            m = (m << w) | (((word >> v) & 1) * ((1 << w) - 1))
        active.append(m)
    seen = []

    def subtree(v, parent):
        # (zero, one) are rows admitting the corresponding outgoing edge bit.
        # zero and one are disjoint. Use the empty marking as a real state.
        states = {(all_bits, 0), (all_bits ^ active[v], active[v])}
        child_mask = adj[v] & ~(1 << parent)
        parts = []
        while child_mask:
            bit = child_mask & -child_mask
            parts.append(subtree(bit.bit_length() - 1, v))
            child_mask ^= bit
        for part in sorted(parts, key=len):
            nxt = set()
            for a, b in states:
                for c, d in part:
                    z = (a & c) | (b & d)
                    o = (a & d) | (b & c)
                    if (z | o).bit_count() > threshold:
                        # A nonempty marking whose external edge is zero
                        # extends by all zeros on the complement.
                        if z.bit_count() > threshold:
                            assert a == c == all_bits, ('nonzero accepted too often', v)
                        nxt.add((z, o))
            states = nxt
        bridge = active[v] & active[parent] if v != parent else 0
        result = {(a, b & bridge) for a, b in states
                  if (a | (b & bridge)).bit_count() > threshold}
        seen.append(len(result))
        return result

    assert subtree(0, 0) == {(all_bits, 0)}
    return max(seen)


def cost(arms, maximum):
    # Same capacity bound as for degree 4, scaled to arbitrary maximum.
    unit = 1 << (maximum - 1)
    value = 3 * unit * unit
    for e in range(maximum - 1):
        t = 1 << e
        cap = unit
        slots = 1
        branch_cap = 2 * unit
        for arm in arms:
            on = 0 if len(arm) > e else unit >> sum(k > e for k in arm)
            off = 0 if any(k > e for k in arm) else unit
            cap = min(cap, on)
            slots *= int(on > 0) + int(off > 0)
            branch_cap = min(branch_cap, on + off)
        active = 0 if len(arms) > e + 1 else min(branch_cap, slots * (unit >> (len(arms) - 1)))
        value -= t * (cap + active)
    assert value % unit == 0
    return value // unit


def main(maximum):
    examples = load(f'degree{maximum}.json')
    shapes = set()
    sizes = Counter()
    checks = peak = errors = 0
    for idx, (arms, rows) in enumerate(examples, 1):
        assert sum(any(a) for a in arms) >= 2
        shape = standard(arms)
        assert shape not in shapes
        shapes.add(shape)
        adj = adjacency(arms)
        degree = max(m.bit_count() for m in adj)
        assert degree <= maximum and (maximum == 4 or degree == maximum)
        assert rows and len(rows) == cost(arms, degree)
        check_local(adj, rows)
        for w, m in rows:
            pauli_check(adj, m)
        s = flows(adj, rows)
        peak = max(peak, s)
        checks += len(rows)
        errors += (1 << len(adj)) - 1
        sizes[len(rows)] += 1
        print(f'case {idx:3} n={len(adj):3} rows={len(rows):3} peak_flow_states={s}', flush=True)
    print('rows by count:', sorted(sizes.items()))
    print('All verified, degree', maximum, 'cases', len(shapes), 'Pauli row spaces', checks,
          'nonzero errors covered', errors, 'peak edge states', peak, flush=True)


def negative_control():
    # Local tables on P6 that admit a nonzero error of weight 3/6.
    words = ['ZXZXZX', 'ZYYZXZ', 'XZXZYY', 'XZYYZX', 'YYZYYZ', 'YXXXXY']
    adj = [2, 5, 10, 20, 40, 16]
    rows = [(1, sum((c != 'Z') << j for j, c in enumerate(word))) for word in words]
    check_local(adj, rows)
    for _, m in rows:
        pauli_check(adj, m)
    try:
        flows(adj, rows)
    except AssertionError as exc:
        assert exc.args[0][0] == 'nonzero accepted too often'
        print('Negative control: P6 with gap 1/2 rejected as expected.')
        return
    raise RuntimeError('Invalid P6 protocol accepted.')


if __name__ == '__main__':
    negative_control()
    for x in sys.argv[1:] or [4, 5, 6]:
        main(int(x))
