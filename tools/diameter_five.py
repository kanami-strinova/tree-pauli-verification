"""Minimum support with arbitrary weights for a tree of diameter exactly five.

The input is a validated adjacency list. See diameter-five.md. Bit one means
an active vertex, and the most significant external leaf bit distinguishes
the two half-cubes on a large arm.
"""
from collections import Counter
from dataclasses import dataclass

if __package__:
    from .generate import make_result
else:
    from generate import make_result


def middle_edge(adj):
    """Find the central edge by two simultaneous rounds of leaf removal."""
    degree = list(map(len, adj))
    tips = [i for i, d in enumerate(degree) if d == 1]
    for _ in range(2):
        nxt = []
        for v in tips:
            degree[v] = 0
            for u in adj[v]:
                if degree[u] > 0:
                    degree[u] -= 1
                    if degree[u] == 1:
                        nxt.append(u)
        tips = nxt
    core = [v for v, d in enumerate(degree) if d]
    if len(core) != 2:
        return None
    c, d = core
    return (c, d) if d in adj[c] else None


def arms(adj, center, other):
    return [(u, tuple(x for x in adj[u] if x != center))
            for u in adj[center] if u != other]


def profiles(adj, edge):
    c, d = edge
    return tuple(tuple(len(leaves) for _, leaves in arms(adj, u, v))
                 for u, v in [(c, d), (d, c)])


def costs(left, right):
    """Three support contributions in center order 01, 10, 11.

    Each input contains the number of external leaves on each arm (possibly 0).
    No local patterns or protocol rows are enumerated.
    """
    if any(not side or any(type(k) is not int or k < 0 for k in side)
           or not max(side) for side in (left, right)):
        raise ValueError("each center needs at least one depth-two leaf")
    p, q = len(left), len(right)
    l, r = Counter(left), Counter(right)
    u, v = max(left), max(right)
    maximum = max(p, q, u, v)

    def sector(a, b):
        low = max(p if a else u, q if b else v)
        total = 1 << low
        nl = nr = 0
        for j in range(maximum-1, low-1, -1):
            nl += l[j+1]*a
            nr += r[j+1]*b
            total += (1 << j) - (1 << (j-max(nl, nr)))
        return total

    return sector(0, 1), sector(1, 0), sector(1, 1)


def minimum(adj, edge):
    return sum(costs(*profiles(adj, edge)))


@dataclass
class Row:
    centers: tuple
    masks: tuple
    mass: int
    active: int = 0


def _skeleton(lengths, centers):
    """Pair central patterns by quantiles and split each paired cell."""
    c, d = centers
    L, R = lengths
    a, b = 1 << len(L), 1 << len(R)
    U, V = 1 << max(L), 1 << max(R)
    M = max(a, b, U, V)
    reverse = a == b == 2 and min(U, V) == 2

    def pattern_order(leaf_counts):
        # Pairs are (largest active leaf-mode count, activity mask).
        out = [(1, 0)]
        for i, k in enumerate(leaf_counts):
            out += [(max(x, 1 << k), mask | (1 << i)) for x, mask in out]
        return sorted(out)

    X, Y = pattern_order(L), pattern_order(R)
    rows = []

    def emit(on, masks, bound, cells):
        active = (on[0] << c) | (on[1] << d)
        for _ in range(bound//cells):
            rows.append(Row(on, masks, M//bound, active))

    for v, y in Y:
        emit((0, 1), (a-1, y), max(U, b, v), b)
    for u, x in X:
        emit((1, 0), (x, b-1), max(V, a, u), a)
    D = max(a, b)
    for z in range(D):
        u, x = X[z*a//D]
        v, y = Y[(D-1-z if reverse else z)*b//D]
        emit((1, 1), (x, y), max(D, u, v), D)
    if sum(r.mass for r in rows) != 3*M:
        raise ArithmeticError("incorrect total slot mass")
    return rows, M, reverse


def _assign(rows, M, side, own, other, reverse):
    # All arm assignments preserve the same dyadic row masses.
    def fill(batch, start, how_many, capacity):
        running = 0
        for r in batch:  # rows were sorted globally, largest weight first
            label = start + running//capacity
            running += r.mass
            if running > (label-start+1)*capacity:
                raise ArithmeticError("assignment crossed a leaf-pattern boundary")
            for j, vertex in enumerate(leaves):
                r.active |= ((label >> j) & 1) << vertex
        if running != how_many*capacity:
            raise ArithmeticError("wrong total leaf-pattern mass")

    for i, (root, leaves) in enumerate(own):
        u = 1 << len(leaves)
        large = u >= 1 << len(own)
        inactive_center = []
        active_center = [[], []]
        for r in rows:
            if not r.masks[side] >> i & 1:
                for v in leaves:
                    r.active |= 1 << v
                continue
            r.active |= 1 << root
            if r.centers[side]:
                active_center[r.centers[1-side]].append(r)
            else:
                inactive_center.append(r)
        for bit, group in enumerate(active_center):
            if large:
                fill(group, bit*(u//2), u//2, M//u)
            else:
                fill(group, 0, u, M//(2*u))
        if not large or reverse:
            fill(inactive_center, 0, u, M//u)
            continue
        halves = [[], []]
        if len(other) >= 2:
            for r in inactive_center:
                bit = (r.masks[1-side] & 3).bit_count() & 1
                halves[bit].append(r)
        else:
            # Both opposite masks have an even number of equal-weight copies.
            counts = [0, 0]
            for r in inactive_center:
                mask = r.masks[1-side]
                halves[counts[mask] % 2].append(r)
                counts[mask] += 1
            if any(n % 2 for n in counts):
                raise ArithmeticError("opposite masks cannot be bisected")
        for bit, group in enumerate(halves):
            fill(group, bit*(u//2), u//2, M//u)


def optimal(adj, edge):
    c, d = edge
    left = arms(adj, c, d)
    right = arms(adj, d, c)
    lengths = profiles(adj, edge)
    if 2+sum(len(x)+sum(x) for x in lengths) != len(adj):
        raise ValueError("expected two depth-two sides")
    expected = sum(costs(*lengths))
    rows, M, reverse = _skeleton(lengths, edge)
    rows.sort(key=lambda r: -r.mass)
    _assign(rows, M, 0, left, right, reverse)
    _assign(rows, M, 1, right, left, reverse)
    neighbors = [sum(1 << v for v in ns) for ns in adj]

    def word(active):
        return "".join("XY"[(nb & active).bit_count() & 1] if active >> i & 1 else "Z"
                       for i, nb in enumerate(neighbors))

    result = make_result(adj, "exact-diameter-five", ((word(r.active), r.mass) for r in rows))
    if result["denominator"] != 3*M or len(result["settings"]) != expected:
        raise ArithmeticError("support check failed")
    return result
