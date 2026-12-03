import unittest

from lattice_filtration_equations.tensor_power_filtration import (
    agreement_on_ordered_term, lexicographic_composition,
)


class TensorPowerFiltrationTests(unittest.TestCase):
    def test_all_later_pairs_vanish_before_agreement(self):
        for index in range(4):
            vector = tuple(k + 1 if k <= index else 0 for k in range(4))
            self.assertTrue(agreement_on_ordered_term(vector, index))

    def test_later_outer_block_requires_all_inner_rows(self):
        projected, elementary = lexicographic_composition((1, 0, 0, 5))
        self.assertEqual(projected[2], 0)  # first later-outer row alone passes
        self.assertNotEqual(projected[0], elementary[0])
        with self.assertRaises(ValueError):
            agreement_on_ordered_term((1, 0, 0, 5), 0)
