from dataclasses import replace
from fractions import Fraction as F
import unittest

from sympy import Matrix

from lattice_filtration_equations.concentration_guided_guards import (
    GuardCandidate, GuardWitness, select_guard, worked_example,
)
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class ConcentrationGuidedGuardTests(unittest.TestCase):
    def setUp(self):
        self.r, self.candidates = worked_example()
        self.options = dict(max_rank=3, norm_squared_bound=1)

    def test_exact_moments_and_independent_restricted_matrix(self):
        result = select_guard(self.r, self.candidates, **self.options)
        self.assertEqual(result.ranks, (1, 3, 3))
        self.assertEqual(result.mean_shares, (F(1,25), F(9,25), F(9,25)))
        self.assertEqual(result.variance_shares, (F(1,289), F(33,289), F(33,289)))
        self.assertEqual(result.order, (1, 2, 0))
        self.assertEqual(result.attempts, ((1, "ordered-kernel"), (2, "accepted")))
        self.assertEqual(result.winner, 2)
        self.assertTrue(result.witness.verify())
        c = result.witness.agreement
        j = Matrix(c.inclusion.matrix)
        e = Matrix(c.replacement.matrix)
        self.assertEqual(Matrix(self.r)*j, e*j)
        self.assertEqual(Matrix(c.later.matrix)*j, Matrix.zeros(1, 3))
        self.assertEqual((e*j).T*Matrix(c.replacement.target.gram)*(e*j),
                         Matrix(c.inclusion.source.gram))
        self.assertEqual(result.witness.injection.saturation_index, 1)
        self.assertNotEqual(c.reference, c.replacement.matrix)
        self.assertFalse(GuardWitness(c, replace(result.witness.injection,
                                                 saturation_index=2)).verify())

    def test_exhaustive_matched_selection_and_ties(self):
        from itertools import permutations
        for candidates in permutations(self.candidates):
            guided = select_guard(self.r, candidates, **self.options)
            exhaustive = [(i, select_guard(self.r, (c,), **self.options))
                          for i, c in enumerate(candidates)]
            feasible = [(i, x.mean_shares[0]) for i, x in exhaustive
                        if x.witness is not None]
            expected = max(feasible, key=lambda v: (v[1], -v[0]))[0]
            self.assertEqual(guided.winner, expected)
        baseline = select_guard(self.r, self.candidates, guided=False, **self.options)
        self.assertEqual(baseline.winner, 0)
        self.assertEqual(baseline.attempts, ((0, "accepted"),))
        tied = select_guard(self.r, (self.candidates[2],)*2, **self.options)
        self.assertEqual(tied.winner, 0)

    def test_rank_norm_index_and_noninjective(self):
        small = select_guard(self.r, self.candidates, max_rank=1, norm_squared_bound=1)
        self.assertEqual(small.winner, 0)
        self.assertIn((2, "rank-budget"), small.attempts)
        for extra in (dict(norm_squared_bound=F(1,2)), dict(minimum_index=2)):
            options = self.options | extra
            none = select_guard(self.r, self.candidates, **options)
            self.assertIsNone(none.winner)
            self.assertEqual(len(none.attempts), 3)
        c = self.candidates[2]
        zero = ((0,)*4,)*4
        singular = replace(c, replacement=LatticeMap(c.replacement.source,
                                                    c.replacement.target, zero))
        none = select_guard(zero, (singular,), **self.options)
        self.assertEqual(none.attempts, ((0, "noninjective"),))

    def test_invalid_stage_and_bad_detector(self):
        c = self.candidates[2]
        for stage in (0, 3, True, 2.0):
            with self.assertRaises(ValueError):
                select_guard(self.r, (replace(c, stage_index=stage),), **self.options)
        none = select_guard(self.r, (replace(c, detector=self.candidates[0].detector),),
                            **self.options)
        self.assertEqual(none.attempts, ((0, "ordered-kernel"),))
        for extra in (dict(max_entries=15), dict(max_rank=True),
                      dict(norm_squared_bound=1.0), dict(minimum_index=True)):
            with self.assertRaises(ValueError):
                select_guard(self.r, self.candidates, **(self.options | extra))


if __name__ == "__main__":
    unittest.main()
