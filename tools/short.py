"""Short-window construction with locked global rows. See short.md."""
from collections import defaultdict
from math import isqrt

if __package__:
    from .generate import make_result
    from .large import Construction, pack, patterns
    from .probes import Plan, Retry, inject
else:
    from generate import make_result
    from large import Construction, pack, patterns
    from probes import Plan, Retry, inject


class Short(Construction):
    def __init__(self, adj, rng=None):
        b = max(map(len, adj))-1
        self.plan = plan = Plan.build(b)
        self.universal = b >= 1024
        if self.universal and not plan.universal():
            raise ArithmeticError("universal parameter guard failed")
        radius = plan.radius if self.universal else min(b, max(6, (b-1).bit_length()+2))
        super().__init__(adj, rng, _radius=radius, _extra=2)
        self.tail = self.m >> (radius-1)
        # For the finite certificate, adding the entire tail is sufficient.
        self.chain_margin = self.m//32 if self.universal else self.tail
        self.fork_margin = self.m//32 if self.universal else 0
        self.traversal = list(range(self.top, self.n-1, -1))
        self.traversal.extend(v for v, *_ in self.order if self.count[v])
        self.phase, self.colors = plan.colors(self.traversal, self.parent, self.port)
        self.far, self.targets = {}, []
        if self.universal:
            # No enumeration or storage of distant pairs in this branch.
            self.templates = list(plan.templates())
            if len(self.templates) != plan.seeds:
                raise ArithmeticError("incorrect template count")
            self.t, self.delta = plan.t, plan.delta
        else:
            self._finite_targets()
            self.t = max(8, min(64, self.m//32))
            self.delta = isqrt(2*self.t*b-1)+1
        self.locks = {}
        self.forced = 0
        self.min_far = None
        self.far_count = 0
        self.relaxed_passes = 0
        self.exact_calls = 0
        self.probe_count = self.t*len(self.templates)

    def _finite_targets(self):
        """All relevant distant endpoints for the finite-size certificate."""
        below = defaultdict(list)
        paths = {}
        for p in self.up:
            path = [p]
            for _ in range(self.C):
                path.append(self.parent[path[-1]])
                below[path[-1]].append(p)
            paths[p] = path
        fork, chain = [], []
        for p, path in paths.items():
            far_ancestors = path[self.radius+1:]
            distant = []
            for z in below[path[-1]]:
                # Strict descendants of v_R have already been treated.
                if z in path or path[self.radius] in paths[z]:
                    continue
                distant.append(z)
            self.far[p] = far_ancestors + distant
            if distant:
                fork.append((p, distant[0]))
            if p < self.n:
                chain.append((p, far_ancestors[0]))
        # Choose a small subfamily. All remaining obligations, including those
        # these templates might miss, are explicitly checked after resampling.
        self.targets = (fork[:1]+chain[:2])[:2]
        self.templates = []
        for p, z in self.targets:
            u, a, w = paths[p][1:4]
            y = self.parent[z]
            x = self.parent[y]
            group = (w, a, x, y, p)
            ports = [self.port[i] for i in (a, u, y, z)]
            self.templates.append(self.plan.separate(group, self.phase, self.colors, ports))

    def _place(self):
        """Place the same global probe identifiers at every relevant vertex."""
        self.forced = 0
        self.locks = {self.top: list(range(self.probe_count))}
        for v in self.traversal[1:]:
            parent = self.parent[v]
            bit = self.port[v]
            ages = [self.ages[i]+1 if self.words[i] >> bit & 1 else 0
                    for i in self.locks[parent]]
            actions = [s.action(self.plan, self.phase[v], self.colors[v])
                       for s in self.templates]
            self.locks[v] = inject(self, ages, actions)

    def draw(self, edge):
        """Sample each residual age bijection uniformly, keeping all locks."""
        pa = self.parent[edge]
        fixed = dict(zip(self.locks[pa], self.locks[edge]))
        taken = set(fixed.values())
        fwd, inv = [-1]*self.N, [-1]*self.N
        for age, (src, slots) in enumerate(zip(self.sources[self.port[edge]], self.slots)):
            dst = [x for x in slots if x not in taken]
            self.rng.shuffle(dst)
            for x in src:
                y = fixed[x] if x in fixed else dst.pop()
                if self.ages[y] != age or inv[y] != -1:
                    raise ArithmeticError("invalid locked edge")
                fwd[x], inv[y] = y, x
            if dst:
                raise ArithmeticError("residual slot count mismatch")
        self.maps[edge] = fwd, inv

    def fork_bad(self, p, q):
        masks = self.fork_masks(p, q)
        if self.count[p]+self.count[q] >= 7:
            if self.fork_upper(p, *masks) <= self.m-self.fork_margin:
                self.relaxed_passes += 1
                return False
        self.exact_calls += 1
        return self.exact_fork(p, *masks)

    def fork_upper(self, p, q_old, q_first, q_kids):
        """Two one-sided relaxations. A failure here never triggers resampling."""
        p_old = self.active ^ self.age1 ^ self.age2
        def majority(mask, odd):
            k = (mask & odd).bit_count()
            return max(k, mask.bit_count()-k)

        def p_bound(region):
            return (p_old & region).bit_count() + max(
                majority(self.age1 & region, odd) + majority(self.age2 & region, odd)
                for _, odd in patterns(self.kids[:self.count[p]]))

        def q_bound(region):
            return max(majority(q_first & region, odd) for _, odd in patterns(q_kids))

        # In the q-age-one part forget p parity, or in the p-age-one/two
        # part forget q parity. Split into disjoint regions before adding.
        return min(p_bound(q_old)+q_bound(self.active),
                   p_bound(q_old | q_first) - (p_old & q_first).bit_count()
                   + q_bound(p_old))

    def _far_check(self):
        """Independently certify distant endpoints in one global row ordering."""
        labels = {self.top: list(range(self.N))}
        blocked = {}
        for v in self.traversal:
            if v != self.top:
                fwd = self.maps[v][0]
                labels[v] = [fwd[x] for x in labels[self.parent[v]]]
            if labels[v][:self.probe_count] != self.locks[v]:
                raise ArithmeticError("a resampling changed a probe")
            blocked[v] = pack((x < self.m for x in labels[v]), self.N)
        self.far_count = 0
        self.min_far = self.m
        for p, far in self.far.items():
            first = pack((self.m <= x < 2*self.m for x in labels[p]), self.N)
            columns = [pack((self.words[x] & (1 << j) for x in labels[p]), self.N)
                       for j in range(self.count[p])]
            for z in far:
                self.far_count += 1
                common = first & blocked[z]
                size = common.bit_count()
                for _, odd in patterns(columns):
                    count = (common & odd).bit_count()
                    self.min_far = min(self.min_far, count, size-count)
                    if self.min_far < self.tail:
                        return False
        return True

    def solve(self):
        self._place()
        # The virtual prefix is outside all short events. Its only effect is
        # common relabeling. Materialize it for the finite global cross-check.
        for edge in self.traversal[1:]:
            if edge not in self.uses:
                self.draw(edge)
        if not self._repair(None if self.universal else 8):
            raise Retry("local repair budget exhausted")
        if not self.universal and not self._far_check():
            raise Retry("insufficient observed distant rejections")
        label = "short-templates" if self.universal else "short-checked-distances"
        return make_result(self.adj, label, self.settings())

    def report(self):
        return dict(radius=self.radius, full_radius=self.C, locked_rows=self.probe_count,
                    forced_slots=self.forced, near_groups=len(self.groups),
                    resamplings=self.resamplings, direct_far_pairs=self.far_count,
                    min_far=self.min_far, required_far=self.tail, universal=self.universal,
                    bound_only_scans=self.relaxed_passes, exact_fork_scans=self.exact_calls)
