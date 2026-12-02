import unittest
from fractions import Fraction as F

from lattice_filtration_equations.equal_classification import (
    classify_equal, verify_universal_identities,
)
from lattice_filtration_equations.parametric import equal_components
from lattice_filtration_equations.discovery import discover_block_flag
from lattice_filtration_equations.semantics import context_equal


class EqualClassificationTests(unittest.TestCase):
    def test_universal_identities(self):
        self.assertTrue(verify_universal_identities())

    def test_complete_domain_and_sign(self):
        for a in (F(1,3),F(2),F(17,5)):
            for ratio in (F(0),F(1,100),F(1,2),F(599,1000),
                          F(3,5),F(601,1000),F(3,4),F(99,100)):
                for sign in (-1,1):
                    b = sign*a*ratio
                    c = classify_equal(a,b)
                    self.assertTrue(c.verify())
                    expected = -sign if ratio>F(3,5) else 0
                    self.assertEqual(c.selected_sign,expected)
                    self.assertEqual(c.canonical_ranks,(0,2,4) if expected else (0,4))
                    self.assertEqual(c.det_squared,9*(a*a-b*b)**2)
                    self.assertEqual(c.candidate_det_squared,
                                     (12*(a+b)**2,12*(a-b)**2))
                    if expected:
                        self.assertTrue(c.canonical_flag.canonical)
                        self.assertEqual(c.canonical_flag.basis[0],(1,0,expected,0))
                    else:
                        self.assertIsNone(c.canonical_flag)
                    expr,target = c.diagram()
                    self.assertTrue(context_equal(expr,target))
                    self.assertEqual(len(target.operations),len(c.canonical_ranks)-1)

    def test_wall_and_ties(self):
        self.assertEqual(classify_equal(5,3).slope_comparisons,(1,0))
        self.assertEqual(classify_equal(5,-3).slope_comparisons,(0,1))
        self.assertEqual(classify_equal(1,0).slope_comparisons,(1,1))
        self.assertEqual(classify_equal(1,F(1,2)).slope_comparisons,(1,1))

    def test_preserve_restricted_api(self):
        old = equal_components().specialize(1,F(1,2))
        self.assertIsNone(old.canonical_ranks)
        self.assertEqual(classify_equal(1,F(1,2)).canonical_ranks,(0,4))
        for b in (F(-3,4),F(3,4)):
            sign = 1 if b>0 else -1
            old = equal_components(sign).specialize(1,abs(b))
            self.assertEqual(classify_equal(1,b).canonical_flag,old.flag)

    def test_bounded_control(self):
        for b in (F(0),F(1,2),F(3,5)):
            case = classify_equal(1,b)
            self.assertFalse(discover_block_flag(case.gram,max_candidates=1000).found)
            self.assertEqual(case.canonical_ranks,(0,4))
        case = classify_equal(1,F(3,4))
        control = discover_block_flag(case.gram,max_candidates=1000)
        self.assertTrue(control.found)
        self.assertEqual(control.certificate.ranks,case.canonical_ranks)

    def test_invalid_domain(self):
        for a,b in ((0,0),(-1,0),(1,1),(1,-1),(1,2),(1,0.5),(True,0)):
            with self.subTest(a=a,b=b),self.assertRaises(ValueError):
                classify_equal(a,b)


if __name__=="__main__":
    unittest.main()
