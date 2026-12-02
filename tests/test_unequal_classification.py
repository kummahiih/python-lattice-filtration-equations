import unittest
from fractions import Fraction as F

from lattice_filtration_equations.unequal_classification import (
    classify_unequal, verify_universal_identities,
)
from lattice_filtration_equations.equal_classification import classify_equal
from lattice_filtration_equations.semantics import context_equal


class UnequalClassificationTests(unittest.TestCase):
    def test_symbolic(self):
        self.assertTrue(verify_universal_identities())

    def test_unequal_weak_and_wall(self):
        for params in ((3,2,4),(1,-2,5),(1,2,5)):
            case = classify_unequal(*params)
            self.assertEqual(case.canonical_ranks,(0,4))
            self.assertIsNone(case.canonical_flag)

    def test_mixed_and_scaling(self):
        for sign in (-1,1):
            case = classify_unequal(4,sign*8,17)
            self.assertEqual(case.basis[:2],((2,0,-sign,0),(0,2,0,-sign)))
            self.assertTrue(case.canonical_flag.canonical)
            self.assertEqual(case.quotient_determinants,(3,48))
            scaled = classify_unequal(F(4,3),F(sign*8,3),F(17,3))
            self.assertEqual(scaled.basis,case.basis)
            self.assertEqual(scaled.quotient_determinants,(F(1,3),F(16,3)))

    def test_equal_region_regression(self):
        for b in (F(-3,4),F(-3,5),F(0),F(1,2),F(3,5),F(3,4)):
            case = classify_unequal(1,b,1)
            old = classify_equal(1,b)
            self.assertEqual(case.canonical_ranks,old.canonical_ranks)
            self.assertTrue(context_equal(*case.diagram()))

    def test_coordinate_strict(self):
        case = classify_unequal(1,0,4)
        self.assertEqual(case.canonical_ranks,(0,2,4))
        self.assertEqual(case.quotient_determinants,(3,48))

    def test_invalid(self):
        for params in ((0,0,1),(1,2,4),(1,2,3),(1.0,0,2),(True,0,2)):
            with self.assertRaises(ValueError):
                classify_unequal(*params)


if __name__=="__main__":
    unittest.main()
