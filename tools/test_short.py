"""Short-window tests. The enormous universal family is checked symbolically."""
from itertools import islice
from math import comb, perm
from pathlib import Path
import random
import unittest
from unittest.mock import patch

if __package__:
    from .generate import adjacency, read_edges, verify
    from .probes import Plan, balanced, project
    from .short import Short
    from .solve import construct, describe
else:
    from generate import adjacency, read_edges, verify
    from probes import Plan, balanced, project
    from short import Short
    from solve import construct, describe


def edges(f):
    return read_edges((Path(__file__).resolve().parents[1]/"examples"/(f+".txt")).read_text().splitlines())


def poison(s, p, j):
    """Keep edge ages and locked rows intact. Bias the h-parity on a cut."""
    def hit(slot):
        v = p
        for _ in range(j):
            slot = s.maps[v][1][slot]
            v = s.parent[v]
        return slot < s.m
    fixed = set(s.locks[p])
    slots = [q for q in s.slots[1] if q not in fixed]
    h = max(range(1,1 << s.count[p]), key=lambda i: sum(abs(a[i]) for a in s.twice))
    fwd, inv = s.maps[p]
    src = [inv[x] for x in sorted(slots, key=hit, reverse=True)]
    dst = sorted(slots, key=lambda x: (s.words[x] & h).bit_count() % 2)
    for x, y in zip(src, dst):
        fwd[x], inv[y] = y, x


class ShortTests(unittest.TestCase):
    def test_plan_without_allocation(self):
        for b in (8, 9, 33, 1023, 1024, 1025, 4096, 8193):
            plan = Plan.build(b)
            self.assertEqual(plan.seeds, comb(plan.bits,4)*perm(16,4)*plan.period**2*b**4)
            self.assertEqual(plan.universal(), b >= 1024)
            self.assertEqual(describe(b+1)["rows"], 3 << b)
            if b >= 1024:
                self.assertLessEqual(plan.radius, b//4)
                self.assertGreaterEqual(plan.t//3, plan.tail)
                self.assertGreaterEqual(plan.t//2-6*plan.tail-plan.delta, plan.t//3)
                self.assertLess(2*(16*plan.seeds*plan.t+32*plan.seeds*plan.delta*(1 << (plan.radius-1))), 1 << b)
        self.assertEqual(describe(1025)["short_radius"], 157)
        self.assertEqual(len(set(islice(Plan.build(1024).templates(), 12))),12)

    def test_sparse_templates(self):
        # Five colors needing four coordinates, and the boundary phase wrap.
        for b in (8, 1024, 4096):
            plan = Plan.build(b)
            phase = [plan.period-1, 0, 10, 11, 6]
            ports = (0, b-1, b-2, 1)
            colors = [1 << j for j in (plan.bits-1,4,3,2)] + [0]
            seed = plan.separate(range(5),phase,colors,ports)
            self.assertEqual(len({project(c,seed.coords) for c in colors}),5)
            self.assertEqual([seed.action(plan,t,c) for t,c in zip(phase,colors)],
                             [(0,1),(b-1,0),(b-2,1),(1,0),None])

    def test_all_endpoints(self):
        s = Short(adjacency(edges("long_fork9")), random.Random(37))
        far = {(p,z) for p in s.far for z in s.far[p]}
        self.assertGreater(len(far), len(s.up)*(s.C-s.radius))
        for p,z in far:
            v = s.up[p]
            y = s.parent[z]
            seed = s.plan.separate((v[3],v[2],s.parent[y],y,p),s.phase,s.colors,
                                   [s.port[u] for u in (v[2],v[1],y,z)])
            self.assertIsNone(seed.action(s.plan,s.phase[p],s.colors[p]))
            self.assertNotIn((p,z), s.groups)
        s.solve()
        self.assertGreaterEqual(s.min_far, s.tail)
        self.assertGreater(s.forced, 0)
        self.assertEqual(s.far_count, len(far))

    def test_forced_repair_and_far_rejection(self):
        class Adversary(Short):
            changed = False

            def bad(self, key):
                p,q = key
                if q is None and self.count[p]==self.b and not self.changed:
                    self.changed = True
                    poison(self,p,3)
                    self.detected = self.chain_bad(p)
                return super().bad(key)
        adj = adjacency(edges("fork9"))
        solver = Adversary(adj, random.Random(37))
        result = solver.solve()
        self.assertTrue(solver.detected)
        self.assertGreater(solver.resamplings,0)
        self.assertIn("16383",verify(adj,result))
        for v,(fwd,inv) in solver.maps.items():
            self.assertEqual([fwd[x] for x in solver.locks[solver.parent[v]]],solver.locks[v])
        poison(solver,1,solver.radius+1)
        self.assertFalse(solver._far_check())

    def test_balance(self):
        s = Short(adjacency(edges("fork9")), random.Random(91))
        self.assertTrue(balanced(s,1,s.slots[1],0))
        self.assertFalse(balanced(s,1,s.slots[1][:90],2))
        self.assertTrue(balanced(s,2,s.slots[2],0))
        self.assertFalse(balanced(s,2,s.slots[2][0:1],0))

    def test_exact_and_retry(self):
        for case in ("fork9","double_star9"):
            src = edges(case)
            result, log = construct(iter(src),method="short",seed=37)
            self.assertEqual(log["mode"],"short-checked-distances")
            self.assertIn("Exact gap",verify(adjacency(src),result))
        src = edges("fork9")
        with patch.object(Short, "_far_check", return_value=False):
            with self.assertRaisesRegex(ValueError,"short certificate failed"):
                construct(src,"short",37)
            out, report = construct(src,"auto",37)
            self.assertEqual(report["mode"],"classic")
            self.assertEqual(len(report["rejected"]),2)
            self.assertIn("Exact gap",verify(adjacency(src),out))
        small, _ = construct(iter([(0,1)]))
        self.assertEqual(len(small["settings"]),3)

    def test_fork_relaxation_is_an_upper_bound(self):
        # Unequal depths, four and three children. Siblings need no fork test.
        src = [(0,1),(1,2),(1,3)]+[(1,i) for i in range(4,10)]
        src += [(2,10)]+[(10,i) for i in range(11,15)]+[(3,i) for i in range(15,18)]
        adj = adjacency(src)
        s = Short(adj, random.Random(119))
        out = s.solve()
        self.assertGreater(s.relaxed_passes,0)
        self.assertIn("Exact gap",verify(adj,out))
        p,q = 10,3
        for _ in range(6):
            s.draw(q)
            masks = s.fork_masks(p,q)
            cap = s.fork_upper(p,*masks)
            s.fork_margin = s.m-cap
            self.assertFalse(s.exact_fork(p,*masks))


if __name__ == "__main__":
    unittest.main()
