"""Exhaust the centered shapes, allowing several centers for the same tree."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from .generate import adjacency, verify
    from .radius_two import center, minimum, optimal
    from .solve import construct
else:
    from generate import adjacency, verify
    from radius_two import center, minimum, optimal
    from solve import construct


def partitions(size, cap):
    if size == 0:
        yield ()
    for n in range(1, min(cap,size)+1):
        for tail in partitions(size-n, n):
            yield (n,) + tail


def fixture(degrees):
    edges = [(0,i+1) for i in range(len(degrees))]
    for i,d in enumerate(degrees,1):
        for _ in range(d-1):
            edges.append((i,len(edges)+1))
    return edges


class RadiusTwoTests(unittest.TestCase):
    def test_shapes(self):
        tested = 0
        for size in range(1,12):
            for f in partitions(size,size):
                adj = adjacency(fixture(f))
                d = len(f)
                required = 1 << (f[0]-1)
                for k in range(d+1):
                    for active in combinations(f,k):
                        required += 1 << (max((d,)+active)-d)
                self.assertEqual(minimum(adj,center(adj)),required)
                result = optimal(adj,0)
                self.assertEqual(len(result["settings"]),required)
                self.assertIn("Exact gap",verify(adj,result))
                for i,nb in enumerate(adj):
                    counts = Counter()
                    for row in result["settings"]:
                        word = row["pauli"]
                        if word[i] != "Z":
                            counts[tuple(word[j]!="Z" for j in nb)] += row["numerator"]
                    self.assertEqual(len(counts),1 << len(nb))
                    self.assertEqual(len(set(counts.values())),1)
                tested += 1
        self.assertEqual(tested,194)

    def test_seven(self):
        r,stats = construct(fixture([3,3]))
        self.assertEqual(stats["minimum"],11)
        self.assertEqual(sorted(s["numerator"] for s in r["settings"]),[1]*10+[2])

    def test_path_boundary(self):
        self.assertIsNotNone(center(adjacency([(i,i+1) for i in range(4)])))
        self.assertIsNone(center(adjacency([(i,i+1) for i in range(5)])))


if __name__ == "__main__":
    unittest.main()
