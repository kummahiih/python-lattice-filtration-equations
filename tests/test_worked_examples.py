import unittest
from fractions import Fraction
from lattice_filtration_equations import canonical_filtration, context_equal, lattice_candidates
from lattice_filtration_equations.examples import (
    CoordinateLattice, orthogonal_filtration, sheared_blocks,
    equal_slope_diamond, terminated_diamond, subtract_shortcut,
    inclusion_fan, compare_modes,
)


class WorkedLatticeTests(unittest.TestCase):
    def test_equal_slopes_are_one_canonical_block(self):
        stages, lattices, quotients = orthogonal_filtration()
        self.assertEqual([x.rank for x in stages], [0,1,3,4])
        self.assertEqual([q.rank for q in quotients], [1,2,1])
        self.assertEqual([q.det_squared for q in quotients], [1,16,16])
        self.assertEqual([s.quotient_det_squared for s in stages[1:]],
                         [Fraction(1),Fraction(16),Fraction(16)])
        self.assertTrue(all(a.compare_slope(b) == -1
                            for a,b in zip(quotients,quotients[1:])))
        e = equal_slope_diamond()
        self.assertEqual(e.nodes["A"], lattices[1])
        self.assertEqual(e.nodes["B"], lattices[2])
        self.assertEqual(e.nodes["L"], lattices[3])
        for name in ("P","Q"):
            lower = e.nodes[name].quotient(e.nodes["A"])
            upper = e.nodes["B"].quotient(e.nodes[name])
            self.assertEqual(lower.compare_slope(upper), 0)
            self.assertEqual(lower.compare_slope(quotients[1]), 0)

    def test_diamond_and_termination(self):
        e = equal_slope_diamond()
        self.assertTrue(e.verify())
        self.assertEqual(e.compact.sinks, {"A"})
        self.assertEqual(e.compact.sources, {"B"})
        self.assertEqual({(x.source,x.sink) for x in e.compact.operations},
                         {("A","P"),("A","Q"),("P","B"),("Q","B"),("A","B")})
        t = terminated_diamond()
        self.assertTrue(t.verify())
        self.assertEqual(t.compact.sources, set())
        self.assertEqual(t.compact.sinks, {"A"})
        self.assertEqual(len(t.compact.operations), 5)

    def test_subtraction_and_interface_repair(self):
        e = subtract_shortcut()
        self.assertTrue(e.verify())
        self.assertEqual(len(e.compact.operations), 4)
        self.assertEqual(e.expanded.sinks, {"A"})
        self.assertEqual(e.expanded.sources, {"B"})
        self.assertNotIn(("A","B"), {(x.source,x.sink) for x in e.expanded.operations})
        self.assertFalse(e.check_inclusions(e.C("B")*e.C("A")))

    def test_rank_two_noncoordinate_and_semistability(self):
        stages = canonical_filtration([[5,6],[6,8]])
        self.assertEqual(stages[1].basis, ((1,-1),))
        self.assertEqual(stages[1].det_squared, 1)
        self.assertEqual(stages[2].quotient_det_squared, Fraction(4))
        self.assertEqual([s.rank for s in canonical_filtration([[2,1],[1,2]])], [0,2])

    def test_explicit_rank_four_basis_change(self):
        g, basis, transformed, stages, coords = sheared_blocks()
        self.assertEqual(transformed, ((1,0,0,0),(0,4,0,0),(0,0,4,0),(0,0,0,16)))
        for k in (0,2):
            self.assertEqual(abs(basis[k][k]*basis[k+1][k+1]
                                 -basis[k][k+1]*basis[k+1][k]),1)
        self.assertEqual([s.rank for s in stages],[0,1,3,4])
        self.assertEqual(coords[1], ((1,-1,0,0),))
        self.assertEqual(coords[2], basis[:3])
        self.assertEqual([s.det_squared for s in stages],[1,1,16,256])

    def test_same_filtration_graph_different_geometry(self):
        a, _, aq = orthogonal_filtration((1,4,4,16))
        b, _, bq = orthogonal_filtration((1,9,9,25))
        self.assertEqual([s.rank for s in a],[s.rank for s in b])
        self.assertNotEqual([q.det_squared for q in aq],
                            [q.det_squared for q in bq])

    def test_fan_is_actual_inclusions_and_geometry_guides(self):
        e = inclusion_fan()
        self.assertTrue(e.verify())
        candidate, = lattice_candidates(e.expanded)
        self.assertEqual(candidate.gram, ((8,6),(6,8)))
        self.assertTrue(context_equal(candidate.expression,e.compact))
        self.assertTrue(e.check_inclusions(candidate.expression))

    def test_all_modes_on_all_examples(self):
        for factory in (equal_slope_diamond, terminated_diamond,
                        subtract_shortcut, inclusion_fan):
            e = factory()
            self.assertTrue(e.verify())
            for mode, r, seconds in compare_modes(e):
                self.assertTrue(r.verify())
                self.assertLessEqual(r.cost,r.original_cost)
                self.assertGreaterEqual(seconds,0)
                self.assertTrue(e.check_inclusions(r.expression))

    def test_invalid_quotient(self):
        a = CoordinateLattice((1,4),frozenset({1}))
        b = CoordinateLattice((1,4),frozenset({2}))
        with self.assertRaises(ValueError):
            a.quotient(b)
        with self.assertRaises(ValueError):
            a.compare_slope(CoordinateLattice((1,4),frozenset()))


if __name__ == "__main__":
    unittest.main()
