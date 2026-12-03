import unittest
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

from lattice_filtration_equations.slope_successive_determinants import normalized_product, skew_chain_control


class SuccessiveDeterminantsTests(unittest.TestCase):
    def test_tied_slots_keep_rank_but_add_no_factor(self):
        p = normalized_product((1, 4, 4, 16), 4)
        self.assertEqual((p.cutoff_rank, p.closed_slots, p.maximizing_ranks), (3, (0, 1, 2), (1, 2, 3)))
        self.assertEqual((p.maximum_sq, p.determinant_sq), (4, 256))
        self.assertEqual(p.dual_sq, (F(1, 16), F(1, 4), F(1, 4), 1))

    def test_all_prefixes_against_direct_power_products(self):
        for nd in combinations_with_replacement((F(1, 4), 1, 4), 3):
            for u in (F(1, 16), F(1, 4), 1, 4, 16):
                p = normalized_product(nd, u)
                self.assertEqual(p.maximum_sq, max(F(u)**i/prod(nd[:i]) for i in range(4)))
                self.assertEqual(normalized_product(p.dual_sq, 1/F(u)).dual_sq, nd)

    def test_projected_gram_and_exact_domains(self):
        self.assertEqual(skew_chain_control(), ((5, F(4, 5)), (1, 4)))
        for d in ((), (1.0,), (2, 1), (0,)):
            with self.assertRaises(ValueError):
                normalized_product(d, 1)
