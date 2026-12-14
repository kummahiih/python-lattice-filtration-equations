from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

from lattice_filtration_equations.theta_cosets import coset_shell_counts
from lattice_filtration_equations.theta_fibers import fiber_shell_counts, first_fiber_obstruction
from lattice_filtration_equations.transformations import Lattice, change_basis


class ThetaFiberTests(unittest.TestCase):
    def test_sheared_rank_four_against_physical_box(self):
        diagonal = Lattice("physical", ((1, 0, 0, 0), (0, F(3, 2), 0, 0),
                                       (0, 0, 2, 0), (0, 0, 0, 1)))
        chart = change_basis(diagonal, ((1, 1, 0, 1), (0, 1, 1, 0),
                                        (0, 0, 1, 1), (0, 0, 0, 1)), "adapted")
        shift = (F(1, 2), F(-1, 3), 0, F(1, 4))
        physical_shift = (F(5, 12), F(-1, 3), F(1, 4), F(1, 4))
        expected = Counter()
        # At radius squared 3, |z_i+s_i| <= sqrt(3), with |s_i| <= 1/2.
        for point in product(range(-2, 3), repeat=4):
            norm = sum(diagonal.gram[i][i] * (z + physical_shift[i])**2
                       for i, z in enumerate(point))
            if norm <= 3:
                expected[norm] += 1
        self.assertTrue(expected)
        for k in range(5):
            with self.subTest(k=k):
                self.assertEqual(fiber_shell_counts(chart.source, k, shift, 3), expected)

    def test_nonsplit_shift_and_inclusive_boundary(self):
        lattice = Lattice("extension", ((4, 1), (1, 5)))
        self.assertEqual(fiber_shell_counts(lattice, 1, (0, 0), F(19, 4)),
                         {0: 1, 4: 2})
        self.assertEqual(fiber_shell_counts(lattice, 1, (0, 0), 5),
                         {0: 1, 4: 2, 5: 2})
        shift = (F(1, 3), F(1, 2))
        for bound in (0, F(19, 16), F(99, 16), 10):
            self.assertEqual(fiber_shell_counts(lattice, 1, shift, bound),
                             coset_shell_counts(lattice, shift, bound))

    def test_complement_change_transports_shift(self):
        lattice = Lattice("L", ((4, 1), (1, 5)))
        chart = change_basis(lattice, ((1, 3), (0, 1)), "alternate section")
        expected = fiber_shell_counts(lattice, 1, (F(1, 4), F(1, 2)), 8)
        self.assertEqual(fiber_shell_counts(chart.source, 1, (F(-5, 4), F(1, 2)), 8),
                         expected)

    def test_combined_budget_and_empty_fibers(self):
        lattice = Lattice("Z2", ((1, 0), (0, 1)))
        # Three quotient candidates. Inner boxes have sizes 1, 3 and 1.
        with self.assertRaisesRegex(ValueError, "budget"):
            fiber_shell_counts(lattice, 1, (0, 0), 1, max_candidates=7)
        self.assertEqual(fiber_shell_counts(lattice, 1, (0, 0), 1, max_candidates=8),
                         {0: 1, 1: 4})
        for shift in ((0, F(1, 2)), (F(1, 2), 0)):
            self.assertEqual(fiber_shell_counts(lattice, 1, shift, 0, max_candidates=1), {})

    def test_invalid_split_coordinates_and_bound(self):
        lattice = Lattice("Z", ((1,),))
        for k, shift, bound in ((-1, (0,), 1), (2, (0,), 1), (True, (0,), 1),
                                (0, (), 1), (1, (0.25,), 1), (1, (0,), -1)):
            with self.assertRaises(ValueError):
                fiber_shell_counts(lattice, k, shift, bound)
        for k in (0, 1):
            with self.assertRaises(ValueError):
                fiber_shell_counts(lattice, k, (0,), 0, max_candidates=0)

    def test_first_discrepancy_can_precede_every_bad_basis_vector(self):
        # Coupling is (1/2, 0), quotient Gram is ((5,4),(4,5)).
        # (1,-1) and its negative have norm 2, below the basis bound 5.
        lattice = Lattice("glued", ((4, 2, 0), (2, 6, 4), (0, 4, 5)))
        self.assertEqual(first_fiber_obstruction(lattice, 1), (2, 2))
        split = Lattice("split", ((4, 0, 0), (0, 5, 4), (0, 4, 5)))
        actual = coset_shell_counts(lattice, (0, 0, 0), 2)
        product = coset_shell_counts(split, (0, 0, 0), 2)
        self.assertEqual(product, {0: 1, 2: 2})
        self.assertEqual(actual, {0: 1})
        with self.assertRaisesRegex(ValueError, "budget"):
            first_fiber_obstruction(lattice, 1, max_candidates=1)

    def test_integral_shear_splits_even_with_nonzero_cross_term(self):
        lattice = Lattice("sheared", ((2, 6), (6, 25)))
        for k in (0, 1, 2):
            self.assertIsNone(first_fiber_obstruction(lattice, k))
        self.assertEqual(first_fiber_obstruction(Lattice("binary", ((4, 1), (1, 5))), 1),
                         (F(19, 4), 2))

    def test_quarter_shift_masks_a_nonsplit_extension(self):
        actual = Lattice("glued", ((2, 1), (1, 2)))
        split = Lattice("orthogonal", ((2, 0), (0, F(3, 2))))
        self.assertEqual(first_fiber_obstruction(actual, 1), (F(3, 2), 2))
        shift = (F(1, 4), 0)
        self.assertEqual(fiber_shell_counts(actual, 1, shift, 30),
                         coset_shell_counts(split, shift, 30))
