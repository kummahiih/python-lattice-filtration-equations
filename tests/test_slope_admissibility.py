from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.orthogonal_components import same_target_example, tensor_example
from lattice_filtration_equations.slope_admissibility import (
    slope_admission, certify_injection, certify_component_injection, worked_example,
)
from lattice_filtration_equations.transformations import Lattice, LatticeMap


def diagonal(name, entries):
    return Lattice(name, tuple(tuple(g if i == j else 0
                                     for j in range(len(entries)))
                               for i, g in enumerate(entries)))


class SlopeAdmissibilityTests(unittest.TestCase):
    def test_rank_specific_polygon_and_finite_index(self):
        rejected, accepted = worked_example()
        self.assertTrue(rejected.verify())
        self.assertFalse(rejected.possible)
        self.assertEqual(rejected.polygon_power, 4)
        self.assertEqual(rejected.polygon_degree, 1)
        self.assertTrue(accepted.verify())
        self.assertEqual(accepted.saturation_index, 6)
        self.assertEqual(accepted.image_det_squared, 144)
        self.assertEqual(accepted.saturation_det_squared, 4)
        self.assertEqual(accepted.admission.volume_budget_squared, 4)
        # Independent maximal minors (small rank two fixture).
        a = Matrix(accepted.mapping.matrix)
        from math import gcd
        self.assertEqual(gcd(*(abs(int(a[[i,j], :].det()))
                               for i,j in ((0,1),(0,2),(1,2)))), 6)
        self.assertEqual((a.T*Matrix(accepted.mapping.target.gram)*a).det(), 144)
        self.assertFalse(slope_admission(accepted.mapping.source,
                                         accepted.mapping.target, 1,
                                         minimum_index=7).possible)
        self.assertFalse(replace(accepted, saturation_index=1).verify())

    def test_fractional_polygon_segment_and_necessary_not_sufficient(self):
        h = Lattice("hexagonal", ((2, 1), (1, 2)))
        s = diagonal("line", (F(7, 4),))
        a = slope_admission(s, h, 1)
        self.assertEqual((a.polygon_power, a.polygon_degree), (3, 2))
        self.assertTrue(a.possible)
        # Every nonzero integral vector has squared length at least 2:
        # x^2+xy+y^2 is a positive integer by the positive Gram.
        for x,y in product(range(-4, 5), repeat=2):
            if x or y:
                self.assertGreaterEqual(2*(x*x+x*y+y*y), 2)
        with self.assertRaisesRegex(ValueError, "norm"):
            certify_injection(LatticeMap(s, h, ((1,), (0,))), 1)
        t = diagonal("ties", (1, 4, 4, 9))
        b = slope_admission(diagonal("S", (1, 4)), t, 1)
        self.assertEqual((b.polygon_power, b.polygon_degree), (16, 2))
        self.assertTrue(b.possible)

    def test_norm_rank_and_actual_index_checks(self):
        l = diagonal("Z2", (1, 1))
        mapping = LatticeMap(l, l, ((2, 0), (0, 1)))
        self.assertTrue(slope_admission(l, l, 2).possible)
        with self.assertRaisesRegex(ValueError, "norm"):
            certify_injection(mapping, 2)
        zero = LatticeMap(l, l, ((0, 0), (0, 0)))
        with self.assertRaisesRegex(ValueError, "injective"):
            certify_injection(zero, 1)
        with self.assertRaisesRegex(ValueError, "index"):
            certify_injection(LatticeMap.identity(l), 2, minimum_index=2)
        # Off-diagonal residual with zero diagonal is not PSD.
        shear = LatticeMap(l, l, ((1, 1), (0, 1)))
        with self.assertRaisesRegex(ValueError, "norm"):
            certify_injection(shear, 2)
        self.assertTrue(certify_injection(shear, 3).verify())

    def test_component_certificates_and_restricted_norms(self):
        c, j = same_target_example()
        result = certify_component_injection(c, 0, j)
        self.assertEqual(result.admission.norm_squared_bound, F(1, 2))
        self.assertEqual(result.saturation_det_squared, 1)
        self.assertTrue(result.verify())
        wrong_metric = LatticeMap(diagonal("wrong", (1,)), j.target, j.matrix)
        with self.assertRaisesRegex(ValueError, "isometric"):
            certify_component_injection(c, 0, wrong_metric)
        with self.assertRaisesRegex(ValueError, "injective"):
            certify_component_injection(c, 1, j)
        c, j = tensor_example()
        result = certify_component_injection(c, 0, j)
        self.assertEqual(result.admission.norm_squared_bound, 1)
        self.assertEqual(result.image_det_squared, 2)
        self.assertTrue(result.verify())

    def test_exact_stored_polygon_and_volume_fields(self):
        rejected, accepted = worked_example()
        for bad in (replace(rejected, polygon_degree=True),
                    replace(rejected, polygon_degree=1.0),
                    replace(rejected, polygon_power=4.0)):
            self.assertFalse(bad.verify())
        for bad in (replace(accepted, saturation_index=6.0),
                    replace(accepted, image_det_squared=144.0),
                    replace(accepted, saturation_det_squared=4.0),
                    replace(accepted, admission=replace(
                        accepted.admission, polygon_degree=True))):
            self.assertFalse(bad.verify())
        self.assertTrue(rejected.verify())
        self.assertTrue(accepted.verify())

    def test_invalid_inputs_and_unsupported_chart(self):
        l = diagonal("L", (1,))
        for c in (0, -1, True, 1.0):
            with self.assertRaises(ValueError):
                slope_admission(l, l, c)
        for q in (0, -1, True, F(1)):
            with self.assertRaises(ValueError):
                slope_admission(l, l, 1, minimum_index=q)
        t = diagonal("T", (1, 2))
        with self.assertRaises(ValueError):
            slope_admission(t, l, 1)
        with self.assertRaises(ValueError):
            slope_admission(l, t, 1, max_entries=3)
        with self.assertRaises(NotImplementedError):
            slope_admission(l, Lattice("oblique3", ((2,1,0),(1,2,0),(0,0,9))), 1)
        a = slope_admission(l, t, 1)
        self.assertFalse(replace(a, polygon_power=F(0)).verify())


if __name__ == "__main__":
    unittest.main()
