"""Small and adversarial cases for the exact diameter-five generator."""
import random
import unittest

if __package__:
    from . import diameter_five as d5
    from .check_five import check, fixture, profiles, direct_cost
    from .generate import adjacency, verify
    from .solve import construct
else:
    import diameter_five as d5
    from check_five import check, fixture, profiles, direct_cost
    from generate import adjacency, verify
    from solve import construct


class DiameterFiveTests(unittest.TestCase):
    def test_small_trees(self):
        self.assertEqual(sum(bool(check(a,b)) for a,b in profiles(11)),114)

    def test_counts_and_symmetry(self):
        for left,right,n in [((1,), (1,), 6), ((1,), (2,), 10),
                             ((3,), (1,), 18), ((2,), (2,), 11),
                             ((3,), (2,), 19), ((3,1), (2,1), 20)]:
            self.assertEqual(sum(d5.costs(left,right)), n)
            self.assertEqual(sum(d5.costs(right,left)), n)
            self.assertEqual(check(left,right),len(fixture(left,right))+1)

    def test_permuted_labels_and_both_orientations(self):
        rng=random.Random(41)
        for L,R in [((0,2,1), (2,0)), ((1,), (3,)), ((0,1), (2,)),
                    ((1,1), (0,0,2)), ((3,), (4,))]:
            raw=fixture(L,R)
            labels=list(range(len(raw)+1))
            rng.shuffle(labels)
            edges=[(labels[i],labels[j]) for i,j in raw]
            adj=adjacency(edges)
            e=d5.middle_edge(adj)
            self.assertEqual(set(e),set(labels[:2]))
            for edge in (e,e[::-1]):
                protocol=d5.optimal(adj,edge)
                self.assertEqual(len(protocol["settings"]),direct_cost(L,R))
                self.assertIn("Exact gap",verify(adj,protocol))

    def test_boundary(self):
        for n in range(2,12):
            path=[(i,i+1) for i in range(n-1)]
            self.assertEqual(d5.middle_edge(adjacency(path)) is not None,n==6)
            self.assertEqual(construct(path)[1]["mode"]=="exact-diameter-five",n==6)

    def test_analytic_only(self):
        # The count works without allocating the exponentially long protocol.
        self.assertEqual(sum(d5.costs([500],[1])), (1<<501)+2)
        with self.assertRaises(ValueError):
            d5.costs([0],[1])

    def test_table_examples(self):
        # Vertex labels in DHZ Table I, decreased by one.
        for edges, number in [
            ([(0,1),(1,2),(1,5),(2,3),(3,4)],10),
            ([(0,6),(1,6),(2,6),(3,4),(4,5),(5,6)],18),
            ([(0,6),(1,6),(2,4),(3,4),(4,5),(5,6)],11)]:
            result,info=construct(edges)
            self.assertEqual(len(result["settings"]),number)
            self.assertEqual(info["minimum"],number)
            self.assertIn("Exact gap",verify(adjacency(edges),result))


if __name__=="__main__":
    unittest.main()
