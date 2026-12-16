"""Run from the repository root with python -B tools/test_generate.py."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from . import generate as gen
else:
    import generate as gen


def double_star(degree):
    return ([(0, 1)] + [(0, v) for v in range(2, degree + 1)] +
            [(1, v) for v in range(degree + 1, 2 * degree)])


class ProtocolTests(unittest.TestCase):
    def test_exact_double_stars(self):
        for d in range(1, 9):
            with self.subTest(degree=d):
                edges = double_star(d)
                result = gen.generate(edges)
                self.assertEqual(result["maximum_degree"], d)
                status = gen.verify(gen.adjacency(edges), result)
                self.assertIn("Exact gap 2/3", status)
                if d == 3:
                    self.assertLessEqual(len(result["settings"]), 16)
                    self.assertEqual(result["denominator"], 24)
                else:
                    self.assertEqual(len(result["settings"]), 3 * (1 << (d - 1)))
                    self.assertEqual({s["numerator"] for s in result["settings"]}, {1})

    def test_small_trees(self):
        # Every increasing tree on the given vertex labels.
        for n in range(2, 7):
            for parents in product(*(range(i) for i in range(1, n))):
                edges = list(enumerate(parents, 1))
                result = gen.generate(edges)
                self.assertIn("Exact gap", gen.verify(gen.adjacency(edges), result))

    def test_deep_path(self):
        edges = [(v, v + 1) for v in range(1200)]
        result = gen.generate(edges)
        self.assertEqual(len(result["settings"]), 6)
        self.assertIn("not recomputed", gen.verify(gen.adjacency(edges), result))

    def test_order_and_labels(self):
        edges = double_star(4)
        other = [(v, u) for u, v in reversed(edges)]
        self.assertEqual(gen.generate(edges), gen.generate(other))
        self.assertEqual(gen.rooted(gen.adjacency(edges))[0], (2, -1, -1, 0))

    def test_merge_and_corruption(self):
        adj = gen.adjacency([(0, 1)])
        result = gen.make_result(adj, "test", [("XZ", 1), ("ZX", 2), ("YY", 2), ("XZ", 1)])
        self.assertEqual(result["denominator"], 6)
        self.assertEqual(len(result["settings"]), 3)
        self.assertIn("Exact gap", gen.verify(adj, result))
        result["settings"][0]["numerator"] = 1
        with self.assertRaises(ValueError):
            gen.verify(adj, result)

    def test_local_checks_do_not_imply_the_gap(self):
        adj = gen.adjacency([(v, v + 1) for v in range(6)])
        words = []
        for colors in ("0120120", "0101010"):
            for z in "012":
                word = "".join("Z" if c == z else
                               "XY"[sum(colors[u] != z for u in adj[v]) % 2]
                               for v, c in enumerate(colors))
                words.append((word, 1))
        # The two endpoints together pass at least three of the six rows.
        with self.assertRaisesRegex(ValueError, "exact gap"):
            gen.verify(adj, gen.make_result(adj, "bad path", words))

    def test_invalid_input(self):
        cases = [[], [(0, 0)], [(0, 2)], [(0, -1)], [(0, 1), (1, 0)],
                 [(0, 1), (1, 2), (2, 0)], [(0, i) for i in range(1, 10)]]
        for edges in cases:
            with self.subTest(edges=edges), self.assertRaises(ValueError):
                gen.generate(edges)
        for line in ["X 1", "0", "1 2 3"]:
            with self.assertRaisesRegex(ValueError, "line 1"):
                gen.read_edges([line])

    def test_cli(self):
        cmd = [sys.executable, "-B", str(Path(gen.__file__)), "--check"]
        p = subprocess.run(cmd, input="# path\n0 1\n1 2 # last\n", text=True,
                           capture_output=True, check=True)
        self.assertEqual(json.loads(p.stdout), gen.generate([(0, 1), (1, 2)]))
        self.assertIn("7 nonzero syndromes", p.stderr)


if __name__ == "__main__":
    unittest.main()
