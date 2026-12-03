import unittest

from lattice_filtration_equations.semistandard_basis import exact_example, row_basis_example


class SemistandardBasisTests(unittest.TestCase):
    def test_equal_weight_rows_have_opposite_wedge_signs(self):
        positive, negative, repeated = exact_example()
        self.assertEqual(positive, {(2, (1, 3)): 1, (1, (2, 3)): 1})
        self.assertEqual(negative, {(3, (1, 2)): 1, (1, (2, 3)): -1})
        self.assertEqual(repeated, {(1, (1, 2)): 1})

    def test_repeated_entry_in_a_column_kills_the_swapped_tensor(self):
        self.assertEqual(row_basis_example((1, 2), 2), {(2, (1, 2)): 1})
