from fractions import Fraction
import unittest

from lattice_filtration_equations.module_intersection import exact_example


class ModuleIntersectionTests(unittest.TestCase):
    def test_exact_images_and_index_in_both_ranks(self):
        for zero_kernel in (False, True):
            with self.subTest(zero_kernel=zero_kernel):
                c = exact_example(zero_kernel=zero_kernel)
                self.assertEqual(c.kernel_module_rank, 0 if zero_kernel else 1)
                self.assertEqual((c.kernel_det_squared, c.source_det_squared,
                                  c.quotient_det_squared, c.image_det_squared,
                                  c.target_det_squared), (1, 25, 25, 16, 1))
                self.assertEqual(c.image_index, 4)
                self.assertEqual(c.squared_norm_ratio, Fraction(4, 5))
                self.assertTrue(c.category_routes)
                self.assertFalse(c.wrong_routes)
                self.assertTrue(c.composed)
                self.assertFalse(c.wrong_composite)
