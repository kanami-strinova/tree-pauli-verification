"""End-to-end tests for the high-degree constructor, including a forced failure."""
from pathlib import Path
import random
import unittest

if __package__:
    from .generate import adjacency, read_edges, verify
    from .large import Construction, age_table, patterns
else:
    from generate import adjacency, read_edges, verify
    from large import Construction, age_table, patterns


ROOT = Path(__file__).resolve().parents[1]


def example(name):
    return adjacency(read_edges((ROOT/"examples"/(name+".txt")).read_text().splitlines()))


class HighDegreeTests(unittest.TestCase):
    def test_walsh(self):
        for b, bound in zip(range(8, 14), [30, 36, 68, 106, 158, None]):
            words, twice = age_table(b, random.Random(b))
            m = 1 << b
            self.assertEqual(sorted(x for row in words[2:] for x in row), list(range(m)))
            worst = max(sum(abs(row[h]) for row in twice) for h in range(1, m))
            if bound is None:
                self.assertLessEqual(7*worst, m)
            else:
                self.assertEqual(worst, 2*bound)
            for h in (1, 3, m-1, m//2+7):
                for i, row in enumerate(words[2:]):
                    self.assertEqual(twice[i][h], sum((-1)**((x & h).bit_count()) for x in row))

    def test_gray(self):
        for k in range(1, 10):
            self.assertEqual(dict(patterns([1 << x for x in range(k)])),
                             {x: x for x in range(1, 1 << k)})

    def test_double_star9(self):
        adj = example("double_star9")
        solver = Construction(adj, random.Random(37))
        result = solver.solve()
        self.assertEqual(len(result["settings"]), 768)
        self.assertEqual(result["denominator"], 768)
        self.assertIn("262143", verify(adj, result))

    def test_fork(self):
        adj = example("fork9")
        for seed in [9, 731]:
            solver = Construction(adj, random.Random(seed))
            self.assertIn((3, 6), solver.groups)
            self.assertIn((6, 3), solver.groups)
            self.assertIn("16383", verify(adj, solver.solve()))
            for v, (forward, backward) in solver.maps.items():
                for r, s in enumerate(forward):
                    self.assertEqual(backward[s], r)
                    bit = (solver.words[r] >> solver.port[v]) & 1
                    self.assertEqual(solver.ages[s], bit*(solver.ages[r]+1))

    def test_degrees_10_and_14(self):
        # Includes a freshly generated local table for b=13.
        for d in [10, 14]:
            adj = adjacency([(0, i) for i in range(1, d+1)])
            result = Construction(adj, random.Random(d)).solve()
            self.assertEqual(len(result["settings"]), 2**d+1)
            self.assertIn("Exact gap", verify(adj, result))

    def test_long_tree(self):
        adj = adjacency([(0, i) for i in range(1, 10)]+[(i, i+1) for i in range(9, 45)])
        solver = Construction(adj, random.Random(42))
        self.assertIn("Local checks", verify(adj, solver.solve()))
        self.assertFalse(any(map(solver.bad, solver.groups)))

    def test_forced_bad_chain_and_repair(self):
        # At p=1 arrange that all rows with v3 blocked and p of age one
        # have odd first child bit. Then X1=X2=0 for the even test at j=3.
        adj = example("fork9")
        class AdversarialFirstDraw(Construction):
            injected = False

            def bad(self, key):
                if key == (1, None) and not self.injected:
                    p, u = self.up[1][:2]
                    inverse_u = self.maps[u][1]
                    inputs = sorted(range(self.m), key=lambda r: self.ages[inverse_u[r]] != 1)
                    outputs = sorted(self.slots[1], key=lambda r: self.words[r] % 2 == 0)
                    fwd, inv = self.maps[p]
                    for x, y in zip(inputs, outputs):
                        fwd[x], inv[y] = y, x
                    self.injected = True
                    self.found = self.chain_bad(p)
                return super().bad(key)
        solver = AdversarialFirstDraw(adj, random.Random(61))
        result = solver.solve()
        self.assertTrue(solver.injected and solver.found)
        self.assertGreaterEqual(solver.resamplings, 1)
        self.assertIn("Exact gap", verify(adj, result))


if __name__ == "__main__":
    unittest.main()
