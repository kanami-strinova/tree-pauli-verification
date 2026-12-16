"""Checked random construction for trees of maximum degree at least nine.

See algorithm.md for the scope of the checks, the probability bounds, and
the distinction between resampling an event and scanning a group of events.
All thresholds are integers. A local row is an index from 0 to 3*m-1.
"""
from collections import defaultdict, deque
from hashlib import sha256
from itertools import chain
import random

if __package__:
    from .generate import INPUTS, make_result, rooted
else:
    from generate import INPUTS, make_result, rooted


def transform(a):
    """In-place unnormalized Walsh-Hadamard transform."""
    k = 1
    while k < len(a):
        for start in range(0, len(a), 2*k):
            for i in range(start, start+k):
                a[i], a[i+k] = a[i]+a[i+k], a[i]-a[i+k]
        k *= 2


def age_table(b, rng):
    """Generate child words by age and twice their signed deviations."""
    m = 1 << b
    reps = list(range(1, m//2))
    if b <= 12:
        name = {8: "walsh8_D30.txt", 9: "walsh9_D36.txt"}.get(b, f"walsh{b}.txt")
        raw = (INPUTS/name).read_bytes()
        # The special 8-ary probability bounds use this exact permutation.
        if b == 8 and sha256(raw.replace(b"\r\n", b"\n")).hexdigest() != \
                "b0e7bfd91c6130cae0cb642b3c9cc7862c02502b329614b67d3017924fa09840":
            raise ValueError("incorrect 8-ary certificate")
        fixed = list(map(int, raw.split()))
        if sorted(fixed) != reps:
            raise ValueError("invalid table of pair representatives")
        reps = fixed
    while True:
        if b >= 13:
            rng.shuffle(reps)
        seq = [0] + reps
        words = [[m-1]*m, list(range(m))]
        for i in range(2, b+1):
            t = 1 << (b-i)
            words.append([y for x in seq[t:2*t] for y in (x, x ^ (m-1))])
        words.extend([[m-1], [0]])
        twice = []
        for row in words[2:]:
            values = [0]*m
            for x in row:
                values[x] += 1
            transform(values)
            twice.append(values)
        if b == 8 or all(7*sum(abs(col[h]) for col in twice) <= m for h in range(1, m)):
            return words, twice
        if b <= 12:
            raise ValueError("invalid Walsh deviation bound")


def pack(flags, size):
    """Pack an iterable of truth values into a Python integer, row 0 first."""
    bits = bytearray((size+7)//8)
    for i, on in enumerate(flags):
        if on:
            bits[i//8] |= 1 << (i % 8)
    return int.from_bytes(bits, "little")


def patterns(kids):
    """Yield (nonzero child mask, bitset of rows with odd dot product)."""
    parity = 0
    for i in range(1, 1 << len(kids)):
        parity ^= kids[(i & -i).bit_length()-1]
        yield i ^ (i >> 1), parity


class Construction:
    def __init__(self, adj, rng=None, *, _radius=None, _extra=0):
        self.adj = adj
        self.n = n = len(adj)
        self.b = b = max(map(len, adj))-1
        if b < 8:
            raise ValueError("large-degree construction requires maximum degree >= 9")
        self.rng = rng if rng is not None else random.SystemRandom()
        self.C, self.m, self.N = C, m, N = b+2, 1 << b, 3 << b
        words, self.twice = age_table(b, self.rng)
        self.ages = list(chain.from_iterable([i]*len(w) for i, w in enumerate(words)))
        self.words = list(chain.from_iterable(words))
        self.slots, start = [], 0
        for w in words:
            self.slots.append(range(start, start+len(w)))
            start += len(w)
        self.age1 = ((1 << m)-1) << m
        self.age2 = ((1 << (m//2))-1) << (2*m)
        self.active = (1 << N)-(1 << m)
        self.kids = [pack((x & (1 << j) for x in self.words), N) for j in range(b)]
        self.sources = []
        for j in range(b):
            groups = [[] for _ in words]
            for r, (i, x) in enumerate(zip(self.ages, self.words)):
                groups[i+1 if (x >> j) & 1 else 0].append(r)
            if list(map(len, groups)) != list(map(len, words)):
                raise ValueError("age conservation failed")
            self.sources.append(groups)

        self.order = rooted(adj)
        # Only the short-window subclass uses _radius and two extra ancestors.
        self.radius = C if _radius is None else _radius
        self.top = n+C+_extra
        self.parent, self.port, self.count = ([0]*(self.top+1) for _ in range(3))
        for v, parent, port, _ in self.order:
            self.parent[v], self.port[v] = (n, 0) if parent < 0 else (parent, port)
            self.count[self.parent[v]] += 1
        for v in range(n, self.top):
            self.parent[v] = v+1
        # Only real children can carry marks. The only virtual p is n.
        self.up = {}
        below = defaultdict(list)
        for p in range(n+1):
            if self.count[p]:
                path = [p]
                for t in range(1, self.radius+1):
                    path.append(self.parent[path[-1]])
                    below[path[-1]].append((p, t))
                self.up[p] = path
        self.groups, self.uses = {}, defaultdict(list)
        def register(key, scope):
            self.groups[key] = tuple(dict.fromkeys(scope))
            for edge in self.groups[key]:
                self.uses[edge].append(key)
        for p, path in self.up.items():
            register((p, None), path[:-1])
            for q, t in below[path[-1]]:
                other = self.up[q][:t]
                if q not in path and path[1] not in other:
                    register((p, q), path[:-1] + other)
        self.maps = {}
        self.resamplings = 0

    def draw(self, edge):
        """Replace the entire matching on one edge, including the age-0 group."""
        fwd, inv = [0]*self.N, [0]*self.N
        for src, slots in zip(self.sources[self.port[edge]], self.slots):
            dst = list(slots)
            self.rng.shuffle(dst)
            for x, y in zip(src, dst):
                fwd[x], inv[y] = y, x
        self.maps[edge] = fwd, inv

    chain_margin = 0
    fork_margin = 0

    def chain_bad(self, p):
        """Check every distance, child mask and assignment of the two mark bits."""
        labels = list(range(self.N))
        blocked = []
        for j, v in enumerate(self.up[p][:-1], 1):
            inv = self.maps[v][1]
            labels = [inv[x] for x in labels]
            if j >= 3:
                blocked.append(pack((x < self.m for x in labels), self.N))
        for h, odd in patterns(self.kids[:self.count[p]]):
            w = [v[h] for v in self.twice]
            for j, y in enumerate(blocked, 3):
                length = min(j-2, 3) if self.b == 8 else 1
                head, tail = sum(w[:length]), sum(map(abs, w[length:]))
                first = y & self.age1
                x1 = min((first & odd).bit_count(), (first & ~odd).bit_count())
                second = y & self.age2
                if (2*(x1+(second & ~odd).bit_count()-self.chain_margin) < tail+head or
                        2*(x1+(second & odd).bit_count()-self.chain_margin) < tail-head):
                    return True
        return False

    def fork_masks(self, p, q):
        """Evaluate both branches in the row coordinates at p."""
        labels = list(range(self.N))
        root = self.up[p][-1]
        for v in self.up[p][:-1]:
            inv = self.maps[v][1]
            labels = [inv[x] for x in labels]
        for v in reversed(self.up[q][:self.up[q].index(root)]):
            fwd = self.maps[v][0]
            labels = [fwd[x] for x in labels]
        q_old = pack((x >= 2*self.m for x in labels), self.N)
        q_first = pack((self.m <= x < 2*self.m for x in labels), self.N)
        q_kids = [pack((self.words[x] & (1 << j) for x in labels), self.N)
                  for j in range(self.count[q])]
        return q_old, q_first, q_kids

    def fork_bad(self, p, q):
        masks = self.fork_masks(p, q)
        return self.exact_fork(p, *masks)

    def exact_fork(self, p, q_old, q_first, q_kids):
        possible = [q_old | (q_first & want)
                    for _, odd in patterns(q_kids) for want in (odd, ~odd)]
        old = self.active ^ self.age1 ^ self.age2
        for _, odd in patterns(self.kids[:self.count[p]]):
            for one in (odd, ~odd):
                for two in (odd, ~odd):
                    keep = old | (self.age1 & one) | (self.age2 & two)
                    if any((keep & g).bit_count() > self.m-self.fork_margin for g in possible):
                        return True
        return False

    def bad(self, key):
        p, q = key
        return self.chain_bad(p) if q is None else self.fork_bad(p, q)

    def solve(self):
        """Start from fresh edge variables. Resample exactly the offending scope."""
        self._repair()
        return make_result(self.adj, "checked-local-events", self.settings())

    def _repair(self, limit=None):
        self.resamplings = 0
        for edge in self.uses:
            self.draw(edge)
        pending = deque(self.groups)
        queued = set(pending)
        while pending:
            key = pending.popleft()
            queued.remove(key)
            if self.bad(key):
                if limit is not None and self.resamplings >= limit:
                    return False
                self.resamplings += 1
                for edge in self.groups[key]:
                    self.draw(edge)
                    for other in self.uses[edge]:
                        if other not in queued:
                            queued.add(other)
                            pending.append(other)
        # Full final scan, independent of the correctness of the queue updates.
        if any(map(self.bad, self.groups)):
            raise RuntimeError("event scan failed")
        return True

    def settings(self):
        # A real leaf below its parent needs only the bit in the parent word.
        # There is no matching to store for it. Virtual ancestors amount to a
        # common permutation, so global indices can start at the real root.
        labels = [0]*self.n
        active = bytearray(self.n)
        for r in range(self.N):
            for v, parent, port, _ in self.order:
                if parent < 0:
                    labels[v] = r
                    active[v] = r >= self.m
                elif self.count[v]:
                    labels[v] = self.maps[v][0][labels[parent]]
                    active[v] = labels[v] >= self.m
                else:
                    active[v] = (self.words[labels[parent]] >> port) & 1
            yield "".join("XY"[sum(active[u] for u in self.adj[v]) % 2] if on else "Z"
                          for v, on in enumerate(active)), 1
