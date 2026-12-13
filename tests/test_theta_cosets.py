from collections import Counter
from fractions import Fraction as F
import unittest

from lattice_filtration_equations.shell_counts import orthogonal_shell_counts
from lattice_filtration_equations.theta_cosets import coset_shell_counts
from lattice_filtration_equations.transformations import Lattice


class CosetThetaTests(unittest.TestCase):
    def test_partition_by_parity(self):
        even = Lattice("2Z", ((4,),))
        for bound in (0, F(3, 4), 1, 9):
            counts = Counter(coset_shell_counts(even, (0,), bound))
            counts.update(coset_shell_counts(even, (F(1, 2),), bound))
            full = orthogonal_shell_counts(Lattice("Z", ((1,),)), bound)
            self.assertEqual(counts, {F(i): c for i, c in enumerate(full.counts) if c})

    def test_skew_rational_coset_independent_shear(self):
        # (u,v) -> (u+2v,v) is unimodular. Physical shift is (1/2,1/3).
        skew = Lattice("skew", ((1, 2), (2, 5)))
        bound = F(73, 36)
        expected = Counter()
        for i in range(-2, 3):
            for j in range(-2, 3):
                norm = (i + F(1, 2))**2 + (j + F(1, 3))**2
                if norm <= bound:
                    expected[norm] += 1
        self.assertIn(bound, expected)
        for shift in ((F(-1, 6), F(1, 3)), (F(5, 6), F(-2, 3))):
            self.assertEqual(coset_shell_counts(skew, shift, bound), expected)

    def test_same_prefix_different_lattices(self):
        self.assertEqual(coset_shell_counts(Lattice("A", ((2,),)), (0,), 1),
                         coset_shell_counts(Lattice("B", ((3,),)), (0,), 1))

    def test_input_and_budget(self):
        line = Lattice("Z", ((1,),))
        self.assertEqual(coset_shell_counts(line, (F(1, 2),), 0), {})
        self.assertEqual(coset_shell_counts(line, (0,), 1, max_candidates=3),
                         {0: 1, 1: 2})
        for shift, bound, budget in [((0,), 1, 2), ((True,), 0, 3),
                                     ((0, 0), 0, 3), ((0,), -1, 3),
                                     ((0,), 1.0, 3), ((0,), 0, False)]:
            with self.assertRaises(ValueError):
                coset_shell_counts(line, shift, bound, max_candidates=budget)

    def test_projected_quotient_product_can_fail(self):
        gram = ((4, 1), (1, 5))
        bound = F(19, 4)
        counts = coset_shell_counts(Lattice("extension", gram), (0, 0), bound)
        self.assertEqual(counts, {0: 1, 4: 2})
        product = orthogonal_shell_counts(Lattice("split", ((4, 0), (0, bound))), bound)
        self.assertEqual(product.shell_count(bound), 2)
