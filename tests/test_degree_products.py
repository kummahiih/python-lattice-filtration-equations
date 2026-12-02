from fractions import Fraction as F
import unittest

from lattice_filtration_equations.degree_products import (
    exterior_certificate, scaling_certificate, tensor_certificate, wedge_incidence,
)


class DegreeProductTests(unittest.TestCase):
    def test_tensor_unequal_ranks_and_nondiagonal_metric(self):
        G, H = ((2, 1), (1, 3)), ((2, 0, 0), (0, 3, 0), (0, 0, 4))
        self.assertEqual(tensor_certificate(G, H), (6, 5**3*24**2, 5**3*24**2))

    def test_wedge_exponent_is_not_grade(self):
        G = ((2, 1, 0, 0), (1, 3, 0, 0), (0, 0, 4, 0), (0, 0, 0, 2))
        self.assertEqual(exterior_certificate(G, 2), (6, 64000, (3, 3, 3, 3)))
        self.assertNotEqual(exterior_certificate(G, 2)[1], 40**2)
        self.assertEqual(exterior_certificate(G, 4), (1, 40, (1, 1, 1, 1)))

    def test_incidence_all_grades(self):
        for r in range(1, 6):
            for g in range(1, r+1):
                with self.subTest(rank=r, grade=g):
                    supports, counts = wedge_incidence(r, g)
                    self.assertEqual(sum(counts), g*len(supports))
        with self.assertRaises(ValueError):
            wedge_incidence(2, 0)

    def test_weighted_scale_and_wrong_unweighted_control(self):
        G, H = ((2, 1), (1, 3)), ((2, 0), (0, 3))
        self.assertEqual(scaling_certificate((G, H), (4, 64), (1, 2)),
                         (2, 16384, 16384**2))
        self.assertNotEqual(scaling_certificate((G, H), (4, 64), (1, 1))[2],
                            16384**2)
        self.assertEqual(scaling_certificate((G,), (F(1, 3),), (1,)),
                         (2, F(1, 3), F(1, 9)))

    def test_invalid_scaling_inputs(self):
        G = ((1,),)
        with self.assertRaises(ValueError):
            scaling_certificate((G,), (0,), (1,))
        with self.assertRaises(ValueError):
            scaling_certificate((G,), (1,), (3,))
        with self.assertRaises(ValueError):
            scaling_certificate((G, ((1, 0), (0, 1))), (1, 1), (1, 2))
