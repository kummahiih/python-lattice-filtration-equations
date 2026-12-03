import unittest

from lattice_filtration_equations.weyl_weights import exact_example, weight_with_occurrences


class WeylWeightTests(unittest.TestCase):
    def test_fixed_shape_ambient_and_irreducible_dimensions(self):
        ambient, weyl, highest, lower_prefix, top_prefix = exact_example()
        self.assertEqual((ambient, weyl), (9, 8))
        self.assertEqual(highest, (((1,), (1, 2)),))
        self.assertEqual((lower_prefix, top_prefix), ((1, 1, 3), (2, 3, 3)))

    def test_repeated_entry_requires_two_slots(self):
        self.assertEqual(weight_with_occurrences(((1,), (1, 2))), (2, 1, 0))
        self.assertEqual(weight_with_occurrences(((3,), (1, 3))), (1, 0, 2))

    def test_exact_place_transport_and_same_support_control(self):
        from lattice_filtration_equations.weyl_weights import place_transport_example
        self.assertEqual(place_transport_example(), (True, True, True, False, False))
