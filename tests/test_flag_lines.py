from fractions import Fraction as F
import unittest

from lattice_filtration_equations.flag_lines import flag_line_witness, flag_product_control


class FlagLineTests(unittest.TestCase):
    def test_graph_columns_and_exact_degree_encoding(self):
        self.assertEqual(flag_line_witness(),
                         (((1, ("column:0",)), (2, ("column:1",))), F(1, 4), 4))

    def test_unrelated_flag_product_and_symmetric_power(self):
        self.assertEqual(flag_product_control(), (False, True, 2))
