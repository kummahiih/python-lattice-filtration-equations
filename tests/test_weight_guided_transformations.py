from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.weight_guided_transformations import (
    fixed_basis_guide, search_weighted, worked_example,
)
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class WeightGuidedTests(unittest.TestCase):
    def test_signed_tensor_and_exact_optimality(self):
        c = worked_example()
        g = c.guide
        self.assertTrue(g.verify())
        self.assertEqual(g.terms, (((0, 0), F(1)), ((1, 1), F(-2))))
        self.assertEqual(g.weights, ((0, 2, 0), (2, 0, 0)))
        self.assertEqual(g.point, (1, 1, 0))
        self.assertEqual(g.norm_squared, 2)
        self.assertEqual(g.pairings, (2, 2))
        # Independently solve the norm along the segment: 4*t^2+4*(1-t)^2.
        for i in range(101):
            t = F(i, 100)
            self.assertEqual(4*t*t+4*(1-t)**2-2, 8*(t-F(1, 2))**2)
        self.assertFalse(replace(g, point=(2, 0, 0)).verify())
        with self.assertRaises(ValueError):
            fixed_basis_guide(g.lattice, g.terms, (1, 0))

    def test_distinct_words_with_same_weight_do_not_cancel(self):
        l = worked_example().guide.lattice
        g = fixed_basis_guide(l, (((0, 1), 1), ((1, 0), -1)), (1,))
        self.assertEqual(len(g.terms), 2)
        self.assertEqual(g.weights, ((1, 1, 0),))
        self.assertTrue(g.verify())
        with self.assertRaises(ValueError):
            fixed_basis_guide(l, (((0, 1), 1), ((0, 1), -1)), (1,))

    def test_matched_search_and_independent_controls(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.scores, (1, 1, 0))
        self.assertEqual(c.ranked_indices, (2, 0, 1))
        self.assertEqual(c.baseline.attempted, (0, 1, 2))
        self.assertEqual(c.guided.attempted, (2,))
        self.assertEqual(c.baseline.certificate, c.guided.certificate)
        self.assertTrue(c.guided.certificate.verify())
        r = Matrix(c.reference)
        g = Matrix(c.candidates[0].target.gram)
        for e, score in zip(c.candidates, c.scores):
            d = r-Matrix(e.matrix)
            q = d.T*g*d
            self.assertEqual(score, sum(c.guide.point[j]*q[j,j] for j in range(3)))
        for x, y in product(range(-4, 5), repeat=2):
            v = Matrix([x, y, 0])
            self.assertEqual(r*v, Matrix(c.candidates[2].matrix)*v)
        self.assertFalse(replace(c, scores=(0, 0, 0)).verify())

    def test_zero_score_can_fail_and_guidance_can_be_worse(self):
        c = worked_example()
        # This guide overlooks the second axis. Zero score is not a proof.
        guide = fixed_basis_guide(c.guide.lattice, (((0, 0), 1),), (1,))
        a = search_weighted(guide, c.reference, c.candidates, c.later)
        self.assertEqual(a.scores, (2, 0, 0))
        self.assertEqual(a.guided.attempted, (1, 2))
        self.assertEqual(a.guided.winner, 2)
        # Another guide prefers both wrong maps to the valid one.
        guide = fixed_basis_guide(c.guide.lattice, (((2, 2), 1),), (1,))
        candidates = (c.candidates[2], c.candidates[0], c.candidates[1])
        a = search_weighted(guide, c.reference, candidates, c.later)
        self.assertEqual(a.baseline.attempted, (0,))
        self.assertEqual(a.guided.attempted, (1, 2, 0))
        self.assertEqual(a.guided.winner, 0)
        self.assertTrue(a.verify())

    def test_exact_guide_and_search_replay(self):
        c = worked_example()
        g = c.guide
        for bad in (replace(g, point=(1.0, 1, 0)),
                    replace(g, norm_squared=2.0),
                    replace(g, weights=((0, 2, False), (2, 0, 0))),
                    replace(g, pairings=(2, 2.0))):
            self.assertFalse(bad.verify())
            with self.assertRaises(ValueError):
                search_weighted(bad, c.reference, c.candidates, c.later)
        for bad in (replace(c, scores=(1.0, 1, 0)),
                    replace(c, ranked_indices=(2, False, 1)),
                    replace(c, reference=tuple(
                        tuple(float(x) for x in row) for row in c.reference)),
                    replace(c, guided=replace(c.guided, attempted=(2.0,))),
                    replace(c, guided=replace(c.guided, certificate=replace(
                        c.guided.certificate, reference=tuple(
                            tuple(float(x) for x in row)
                            for row in c.guided.certificate.reference))))):
            self.assertFalse(bad.verify())
        self.assertTrue(c.verify())

    def test_no_success_and_bad_domains(self):
        c = worked_example()
        a = search_weighted(c.guide, c.reference, c.candidates[:2], c.later)
        self.assertIsNone(a.guided.winner)
        self.assertIsNone(a.baseline.certificate)
        self.assertEqual(len(a.guided.attempted), 2)
        l = c.guide.lattice
        for terms, coeff in (
            ((((0,), 1.0),), (1,)),
            ((((True,), 1),), (1,)),
            ((((3,), 1),), (1,)),
            ((((0,), 1), ((0, 0), 1)), (1,)),
            ((((0,), 1),), (True,)),
            ((((0,), 1),), (F(1, 2),)),
            ((((0,), 1),), (1.0,)),
        ):
            with self.assertRaises(ValueError):
                fixed_basis_guide(l, terms, coeff)
        with self.assertRaises(ValueError):
            search_weighted(c.guide, c.reference, (), c.later)
        with self.assertRaises(ValueError):
            search_weighted(c.guide, c.reference, c.candidates+(LatticeMap.identity(l),),
                            c.later)
        zero = LatticeMap(l, c.later.target, ((0, 0, 0),))
        with self.assertRaises(ValueError):
            search_weighted(c.guide, c.reference, c.candidates, zero)
        with self.assertRaises(ValueError):
            search_weighted(replace(c.guide, point=(0, 0, 0)), c.reference,
                            c.candidates, c.later)


if __name__ == "__main__":
    unittest.main()
