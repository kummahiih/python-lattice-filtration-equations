"""Independent checks for projected discovery and integral reassembly."""
from fractions import Fraction
import unittest

from lattice_filtration_equations.coupled_examples import units
from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.dual_examples import determinant, restricted_gram
from lattice_filtration_equations.persistent_sections import (
    refine_small_sections, worked_example,
)
from lattice_filtration_equations.transformations import Lattice


class PersistentSectionsTests(unittest.TestCase):
    def test_strict_refinement_and_original_rows(self):
        proof, flag, lifts = worked_example()
        self.assertTrue(proof.all_stages_preserved)
        self.assertEqual(proof.block_ranks, (2, 2))
        self.assertEqual(flag.ranks, (0, 1, 2, 3, 4))
        self.assertEqual(tuple(q.det_squared for q in flag.quotients), (1, 4, 16, 64))
        self.assertEqual(flag.lattice.gram[2][2], 17)  # before projection
        self.assertEqual(abs(determinant(lifts)), 4)
        self.assertTrue(all(x == z == w == 0 for x, _, z, w in lifts[:1]))
        self.assertTrue(all(z == w == 0 for _, _, z, w in lifts[:2]))
        self.assertTrue(all(w == 0 for _, _, _, w in lifts[:3]))
        self.assertTrue(all((x-z) % 2 == w % 2 == 0 for x, _, z, w in lifts))
        self.assertTrue(flag.verify())

    def test_nonidentity_frame_against_unsplit_solver(self):
        gram = ((2, 1, 0), (1, 2, 0), (0, 0, Fraction(25, 2)))
        perm = (units(3)[2], units(3)[0], units(3)[1])
        new = Lattice("permuted", restricted_gram(gram, perm))
        rows = ((0, 1, 1), (0, 0, 1), (1, 3, 0))
        flag = refine_small_sections(new, rows, (0, 2, 3))
        direct = canonical_small_filtration(new.gram)
        self.assertEqual(flag.ranks, direct.vertices)
        self.assertEqual(flag.cumulative_det_squared, tuple(s.det_squared for s in direct.stages))
        self.assertTrue(all(row[0] == 0 for row in flag.basis[:2]))
        self.assertTrue(flag.verify())

    def test_reject_bad_cuts_and_frames(self):
        square = Lattice("square", units(2))
        with self.assertRaisesRegex(ValueError, "strictly increasing"):
            refine_small_sections(square, units(2), (0, 1, 2))
        with self.assertRaisesRegex(ValueError, "unimodular"):
            refine_small_sections(square, ((2, 0), (0, 1)), (0, 2))
        with self.assertRaises(ValueError):
            refine_small_sections(square, units(2), (0, 2), max_candidates=1)
        with self.assertRaises(NotImplementedError):
            refine_small_sections(Lattice("cube", units(4)), units(4), (0, 4))


if __name__ == "__main__":
    unittest.main()
