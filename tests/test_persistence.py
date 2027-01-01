"""Arithmetic certificates on supplied canonical filtrations."""
from dataclasses import replace
from fractions import Fraction as F
import unittest

from lattice_filtration_equations import (
    PersistenceBoundary, StagePersistence, canonical_filtration,
    canonical_small_filtration, stage_persistence,
)
from lattice_filtration_equations.coupled_examples import units
from lattice_filtration_equations.general_flag_control import certify_general_flag
from lattice_filtration_equations.transformations import Lattice


def diagonal(*entries):
    gram = tuple(tuple(a if j == i else 0 for j in range(len(entries)))
                 for i, a in enumerate(entries))
    return canonical_filtration(gram)


class PersistenceTests(unittest.TestCase):
    def test_composite_modulus_and_cumulative_ranks(self):
        stages = diagonal(1, 1, 16, 16, 16, 324)
        cert = stage_persistence(iter(stages), modulus=4)
        self.assertTrue(cert.verify(stages, modulus=4))
        self.assertEqual(cert.rank, 6)
        self.assertEqual(cert.guaranteed_ranks, (5,))
        self.assertEqual(cert.vulnerable_ranks, (2,))
        self.assertEqual(cert.block_ranks, (5, 1))
        self.assertFalse(cert.all_stages_preserved)
        self.assertEqual(cert.max_guaranteed_modulus, 3)
        first, second = cert.boundaries
        self.assertIsInstance(first, PersistenceBoundary)
        self.assertEqual((first.ratio, first.power), (4**12, 12))
        self.assertTrue(first.at_equality)
        self.assertEqual(second.ratio, F(9, 2)**6)
        self.assertEqual(second.max_guaranteed_modulus, 4)
        self.assertEqual(stage_persistence(stages, modulus=5).block_ranks, (6,))
        self.assertEqual(stage_persistence(stages, modulus=1).block_ranks, (2, 3, 1))

    def test_vulnerable_span_can_survive_or_disappear(self):
        old = diagonal(1, 4)
        self.assertEqual(stage_persistence(old, modulus=2).vulnerable_ranks, (1,))
        # Two actual index-two modifications. Doubling the first basis
        # vector ties the lengths. Doubling the second retains the old line.
        self.assertEqual([x.rank for x in diagonal(4, 4)], [0, 2])
        self.assertEqual(diagonal(1, 16)[1], old[1])

    def test_no_proper_spans_or_new_spans(self):
        old = diagonal(1, 1)
        for stages, blocks in ((old, (2,)), (old[:1], ())):
            cert = stage_persistence(stages, modulus=10**30)
            self.assertTrue(cert.all_stages_preserved)
            self.assertIsNone(cert.max_guaranteed_modulus)
            self.assertEqual(cert.block_ranks, blocks)
            self.assertTrue(cert.verify(stages, modulus=10**30))
        self.assertEqual([x.rank for x in diagonal(1, 4)], [0, 1, 2])

    def test_rational_projected_metrics_and_independent_certificate(self):
        gram = ((2, 1, 0), (1, 2, 0), (0, 0, 9))
        flag = certify_general_flag(Lattice("example", gram), units(3), (0, 2, 3))
        self.assertTrue(flag.verify())
        cert = StagePersistence.from_quotients(
            ((q.rank, q.det_squared) for q in flag.quotients), modulus=2)
        self.assertEqual(cert.quotients, ((2, 3), (1, 9)))
        self.assertEqual(cert.max_guaranteed_modulus, 2)
        self.assertTrue(cert.verify(canonical_small_filtration(gram).stages, modulus=2))
        scaled = tuple(tuple(F(x, 7) for x in row) for row in gram)
        small = canonical_small_filtration(scaled)
        self.assertTrue(small.verify())
        rational = stage_persistence(small.stages, modulus=2)
        self.assertEqual(rational.quotients, ((2, F(3, 49)), (1, F(9, 7))))
        self.assertEqual(rational.guaranteed_ranks, cert.guaranteed_ranks)
        self.assertTrue(rational.verify(small.stages, modulus=2))
        # The second projected squared length is 17/2, not the Gram entry 9.
        sheared = canonical_filtration(((2, 1), (1, 9)))
        self.assertEqual(stage_persistence(sheared, modulus=2).quotients,
                         ((1, 2), (1, F(17, 2))))

    def test_strict_root_with_exact_rational_neighbors(self):
        m = 10**80
        for offset in (-1, 0, 1):
            b = m*m + F(offset, 10**120)
            cert = StagePersistence.from_quotients(((1, 1), (1, b)), modulus=m)
            self.assertEqual(cert.max_guaranteed_modulus, m if offset > 0 else m-1)
            self.assertEqual(cert.all_stages_preserved, offset > 0)
            self.assertEqual(cert.boundaries[0].at_equality, offset == 0)

    def test_supplied_large_grades_homothety_and_dual(self):
        # Each entry gives the rank and common squared length in an
        # orthogonal grade. The two length ratios are six and eight.
        data = ((11, 1), (7, 36), (5, 36 * 64))
        for scale in (1, F(2, 7)):
            grades = [(r, (F(length) * scale)**r) for r, length in data]
            cert = StagePersistence.from_quotients(grades, modulus=6)
            self.assertEqual(cert.guaranteed_ranks, (18,))
            self.assertEqual(cert.max_guaranteed_modulus, 5)
            dual = StagePersistence.from_quotients(
                ((r, 1/a) for r, a in reversed(grades)), modulus=6)
            self.assertEqual(dual.guaranteed_ranks, (5,))
            self.assertEqual(dual.block_ranks, cert.block_ranks[::-1])

    def test_invalid_profiles_and_replay(self):
        stages = diagonal(1, 9)
        cert = stage_persistence(stages, modulus=2)
        self.assertFalse(cert.verify(stages, modulus=1))
        self.assertFalse(cert.verify(diagonal(1, 8), modulus=2))
        self.assertFalse(replace(cert, modulus=3).verify(stages, modulus=2))
        for bad in (False, True, 0, -1, 2.0, F(2), "2"):
            with self.assertRaises(ValueError):
                stage_persistence(stages, modulus=bad)
        zero, middle, last = stages
        for invalid in (
            (), stages[1:], (replace(zero, quotient_rank=False),),
            (zero, replace(middle, quotient_det_squared=True)),
            (zero, replace(middle, det_squared=1.0)),
            (zero, replace(middle, quotient_rank=2)),
            (zero, middle, replace(last, quotient_det_squared=8)),
        ):
            self.assertFalse(cert.verify(invalid, modulus=2))
            with self.assertRaises(ValueError):
                stage_persistence(invalid, modulus=2)
        for grades in (((1, 2), (2, 4)), ((2, 5), (1, 2)), ((0, 2),),
                       ((1, 0),), ((1, -2),), ((1, 2.0),), ((True, 1),)):
            with self.assertRaises(ValueError):
                StagePersistence.from_quotients(grades, modulus=1)


if __name__ == "__main__":
    unittest.main()
