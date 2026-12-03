import unittest

from lattice_filtration_equations.normalized_covolume import (
    normalized_covolume_witness, place_support_witness
)


class NormalizedCovolumeTests(unittest.TestCase):
    def test_exact_covolume_and_line_comparisons(self):
        self.assertEqual(normalized_covolume_witness(), ((4, 16, 4), (2, 4, 16)))

    def test_zero_place_retains_denominator(self):
        self.assertEqual(place_support_witness(), (("input:plus",), 2, 4))
