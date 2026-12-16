"""Finite direction templates and locked row allocations for the short-window solver.

The plan and a separating template can be inspected at arbitrary b without
allocating any of the 3*2**b slots. See short.md for the two operating modes.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import comb, isqrt, perm

if __package__:
    from .large import transform
else:
    from large import transform


class Retry(Exception):
    """An optional small-degree attempt failed. Never accept an unchecked draw."""


@dataclass(frozen=True)
class Plan:
    b: int
    period: int
    width: int
    suffix: int
    bits: int
    seeds: int
    t: int
    radius: int
    delta: int
    tail: int

    @classmethod
    def build(cls, b):
        if b < 8:
            raise ValueError("only b >= 8 uses age tables")
        period, width, suffix = 2*b+11, b.bit_length(), b+5
        bits = (period-1).bit_length()+width*suffix
        # Four distinct projections with ordered roles w,a,x,y. The second
        # and fourth phases are respectively one more than the preceding phase.
        seeds = comb(bits, 4)*perm(16, 4)*period**2*b**4
        B = seeds*b*b
        t, R = (1 << b)//B, (1024*B-1).bit_length()
        return cls(b, period, width, suffix, bits, seeds, t, R,
                   isqrt(2*t*b-1)+1 if t else 0, (1 << b) >> (R-1))

    def universal(self):
        # Exact integer guards. The proof shows these for every b >= 1024.
        return (self.b >= 1024 and 6 <= self.radius <= self.b//4
                and self.t >= 1 << (3*self.b//4)
                and 16*self.delta <= self.t and 256*self.tail <= self.t
                and 32*4*self.radius*self.t*self.seeds <= 1 << self.b)

    def colors(self, order, parent, port):
        """Encode phase and last C+3 directions. Zero is the padding symbol."""
        depth, colors = {}, {}
        shift = self.suffix*self.width
        mask = (1 << shift)-1
        for v in order:
            if not depth:
                depth[v] = colors[v] = 0
            else:
                u = parent[v]
                depth[v] = (depth[u]+1) % self.period
                address = ((colors[u] << self.width) | (port[v]+1)) & mask
                colors[v] = (depth[v] << shift) | address
        return depth, colors

    def templates(self):
        """Enumerate exactly the family counted in seeds, no list of vertex pairs."""
        for coords in combinations(range(self.bits), 4):
            for roles in permutations(range(16), 4):
                for a, x in product(range(self.period), repeat=2):
                    for ports in product(range(self.b), repeat=4):
                        yield Template(coords, roles, a, x, ports)

    def separate(self, group, depth, colors, ports):
        """Find a family member for (w,a,x,y,p) without enumerating the family."""
        values = [colors[v] for v in group]
        if len(set(values)) != 5:
            raise ValueError("the five vertices must have distinct colors")
        coords = []
        while len(coords) < 4:
            seen = {}
            for value in values:
                key = project(value, coords)
                if key in seen:
                    diff = seen[key] ^ value
                    coords.append((diff & -diff).bit_length()-1)
                    break
                seen[key] = value
            else:
                coords.extend(i for i in range(4) if i not in coords)
                break
        coords = tuple(sorted(coords[:4]))
        roles = tuple(project(x, coords) for x in values[:4])
        seed = Template(coords, roles, depth[group[0]], depth[group[2]], tuple(ports))
        if [seed.action(self, depth[v], colors[v]) for v in group] != [
                (ports[0], 1), (ports[1], 0), (ports[2], 1), (ports[3], 0), None]:
            raise ValueError("failed to distinguish directions")
        return seed


def project(color, coords):
    return sum(((color >> pos) & 1) << j for j, pos in enumerate(coords))


@dataclass(frozen=True)
class Template:
    coords: tuple
    roles: tuple
    first: int
    third: int
    ports: tuple

    def action(self, plan, depth, color):
        key = project(color, self.coords)
        if key in self.roles:
            j = self.roles.index(key)
            phase = self.first if j < 2 else self.third
            if (phase+(j % 2)) % plan.period == depth:
                return self.ports[j], 1-j % 2
        return None


def balanced(solver, age, slots, delta):
    """Exact checks on one seed in a joint free injection."""
    k = len(slots)
    if k <= 2*delta:
        return True
    if age == 1:
        a = [0]*solver.m
        for slot in slots:
            a[solver.words[slot]] += 1
        transform(a)
        return all(abs(x) <= 2*delta for x in a[1:])
    for j in range(solver.b):
        count = sum((solver.words[q] >> j) & 1 for q in slots)
        if abs(2*count-k) > 2*delta:
            return False
    return True


def inject(solver, ages, actions):
    """Inject all locks of a vertex. Retry a whole age, never just one seed."""
    rng = solver.rng
    groups = defaultdict(list)
    for i, age in enumerate(ages):
        groups[age].append(i)
    out = [-1]*len(ages)
    for age, indices in groups.items():
        pool = list(solver.slots[age])
        if len(indices) > len(pool):
            raise ArithmeticError("age capacity violated")
        if not 1 <= age <= solver.radius:
            rng.shuffle(pool)
            for i, x in zip(indices, pool):
                out[i] = x
            continue
        free, forced = defaultdict(list), []
        for i in indices:
            s = i//solver.t
            if actions[s] is None:
                free[s].append(i)
            else:
                forced.append(i)
        attempts = 0
        while True:
            rng.shuffle(pool)
            pos, ok = 0, True
            for ids in free.values():
                chosen = pool[pos:pos+len(ids)]
                if not balanced(solver, age, chosen, solver.delta):
                    ok = False
                    break
                for i, x in zip(ids, chosen):
                    out[i] = x
                pos += len(ids)
            if ok:
                break
            attempts += 1
            if not solver.universal and attempts >= 4:
                raise Retry("free injection did not balance")
        for i in forced:
            bit, value = actions[i//solver.t]
            for j in range(pos, len(pool)):
                if (solver.words[pool[j]] >> bit) & 1 == value:
                    pool[pos], pool[j] = pool[j], pool[pos]
                    out[i] = pool[pos]
                    pos += 1
                    solver.forced += 1
                    break
            else:
                if solver.universal:
                    raise ArithmeticError("proved capacity bound violated")
                raise Retry("a required slot was unavailable")
    if min(out) < 0 or len(set(out)) != len(out):
        raise ArithmeticError("probe slots are not injective")
    return out
