import unittest

from lattice_filtration_equations.prime_two import prime_two_witness


class PrimeTwoTests(unittest.TestCase):
    def test_exact_norm_and_quotient_control(self):
        self.assertEqual(prime_two_witness(),
                         ((1, 0, -2), 2, (2, 4), (0, 1), (True, True)))
