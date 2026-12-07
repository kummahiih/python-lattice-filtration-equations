from dataclasses import replace
from fractions import Fraction as F
import unittest

from sympy import Matrix
from lattice_filtration_equations.block_union_guards import (
    BlockCandidate, certify_block_guard, select_block_guard, worked_example,
)
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class BlockUnionGuardTests(unittest.TestCase):
    def setUp(self):
        self.r, self.candidates = worked_example()

    def select(self, objective, candidates=None, **kw):
        options = dict(max_rank=2, norm_squared_bound=1)
        options.update(kw)
        return select_block_guard(self.r, self.candidates if candidates is None else candidates,
                                  objective=objective, **options)

    def test_equal_rank_reversed_objectives(self):
        m, v = self.select("mean"), self.select("variance")
        self.assertEqual(m.ranks, (2, 2))
        self.assertEqual(m.mean_shares, (F(10,21), F(11,21)))
        self.assertEqual(m.variance_shares, (F(82,143), F(61,143)))
        self.assertEqual((m.winner, v.winner), (1, 0))
        for report in (m, v):
            w = report.witness
            self.assertTrue(w.verify())
            J, B, E = map(Matrix, (w.inclusion.matrix, w.detector.matrix,
                                   w.candidate.replacement.matrix))
            self.assertEqual(B*J, Matrix.zeros(2, 2))
            self.assertEqual(B.rank(), 2)
            self.assertEqual(E*J, Matrix(self.r)*J)
            self.assertNotEqual(E, Matrix(self.r))
            self.assertEqual(w.injection.saturation_index, 1)
            self.assertFalse(replace(w, detector=w.inclusion).verify())

    def test_invalid_high_score_falls_back_and_budgets(self):
        a,b = self.candidates
        invalid = BlockCandidate(b.blocks, a.replacement)
        result = self.select("mean", (a, invalid))
        self.assertEqual(result.attempted, (1,0))
        self.assertEqual(result.winner, 0)
        self.assertIsNone(self.select("mean", max_rank=1).winner)
        self.assertIsNone(self.select("variance", minimum_index=2).winner)
        self.assertIsNone(self.select("mean", norm_squared_bound=F(1,2)).winner)
        for blocks in ((), (0,0), (3,0), (True,), (4,), (0,1,2,3)):
            with self.assertRaises(ValueError):
                self.select("mean", (replace(a, blocks=blocks),))

    def test_whole_tied_block_and_nonorthogonal_rejection(self):
        l = Lattice("L", ((4,0,0),(0,1,0),(0,0,4)))
        t = Lattice("T", l.gram)
        identity = ((1,0,0),(0,1,0),(0,0,1))
        c = BlockCandidate((1,), LatticeMap(l,t,identity))
        w = certify_block_guard(identity,c,norm_squared_bound=1)
        self.assertEqual(w.inclusion.matrix, ((1,0),(0,0),(0,1)))
        self.assertTrue(w.verify())
        skew = Lattice("K", ((2,1),(1,2)))
        with self.assertRaises(ValueError):
            certify_block_guard(((1,0),(0,1)),
                BlockCandidate((0,),LatticeMap.identity(skew)),norm_squared_bound=1)

    def test_rational_reference_only_restricted_integral(self):
        c = self.candidates[0]
        r = tuple(tuple(F(1,2) if i == j == 1 else x for j,x in enumerate(row))
                  for i,row in enumerate(self.r))
        self.assertTrue(certify_block_guard(r,c,norm_squared_bound=1).verify())
        with self.assertRaises(ValueError):
            certify_block_guard(r,self.candidates[1],norm_squared_bound=1)


if __name__ == "__main__":
    unittest.main()
