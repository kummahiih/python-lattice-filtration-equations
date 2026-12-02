import unittest
from fractions import Fraction as F

from lattice_filtration_equations.parametric import equal_components, collective_components, H
from lattice_filtration_equations.collective import COLLECTIVE_K
from lattice_filtration_equations.coupled_examples import block_gram
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.discovery import discover_block_flag


class ParametricTests(unittest.TestCase):
    def test_equal_symbolic_identities_and_signs(self):
        for sign in (-1,1):
            family = equal_components(sign)
            self.assertTrue(family.verify_identities())
            for a in (F(1,3),F(2),F(17,5)):
                for ratio in (F(0),F(1,2),F(3,5),F(2,3),F(99,100)):
                    case = family.specialize(a,a*ratio)
                    self.assertEqual(case.flag.canonical,ratio>F(3,5))
                    ranks = (0,2,4) if ratio>F(3,5) else (
                        (0,4) if ratio==F(3,5) else None)
                    self.assertEqual(case.canonical_ranks,ranks)
                    self.assertEqual(case.flag.basis[0],(1,0,-sign,0))
                    self.assertTrue(all(q.semistable for q in case.flag.quotients))
                    f,g,metric = case.typed_pullback()
                    self.assertTrue(prove_equal(f,g))
                    self.assertTrue(metric.verify())

    def test_equal_domain(self):
        for values in ((0,0),(-1,0),(1,-1),(1,1),(1,2),(1,0.5),(True,0),(1,)):
            with self.subTest(values=values),self.assertRaises(ValueError):
                equal_components().specialize(*values)
        for sign in (0,2,True,1.0):
            with self.assertRaises(ValueError):
                equal_components(sign)

    def test_collective_baseline(self):
        family = collective_components()
        self.assertTrue(family.verify_identities())
        case = family.specialize(1,4,F(39,4),1,0,F(1,4))
        self.assertEqual(case.flag.gram,block_gram(COLLECTIVE_K))
        self.assertEqual(case.canonical_ranks,(0,2,4,6))
        self.assertEqual(tuple(q.det_squared for q in case.flag.quotients),
                         (3,48,F(4563,16)))
        f,g,metric = case.typed_pullback()
        self.assertTrue(prove_equal(f,g))
        self.assertEqual(metric.multiples_of(H),((16,5,10),(-10,-22,2),1))
        self.assertTrue(case.selection().verify())
        pair = discover_block_flag(case.flag.gram,max_candidates=1000,max_support=2)
        collective = discover_block_flag(case.flag.gram,max_candidates=1000,max_support=3)
        self.assertFalse(pair.found)
        self.assertTrue(collective.found)
        self.assertEqual((pair.examined,collective.examined),(54,18))

    def test_collective_ties_and_decreasing(self):
        family = collective_components()
        for pivots,ranks in (
            ((1,2,3),(0,2,4,6)), ((1,1,3),(0,4,6)),
            ((1,2,2),(0,2,6)), ((2,2,2),(0,6)),
            ((2,1,3),None), ((1,3,2),None)):
            for shear in ((0,0,0),(F(-2,3),F(4,5),F(-1,7))):
                case = family.specialize(*pivots,*shear)
                self.assertEqual(case.canonical_ranks,ranks)
                self.assertEqual(case.flag.canonical,ranks==(0,2,4,6))
                self.assertTrue(case.typed_pullback()[2].verify())
                if ranks is None:
                    with self.assertRaises(ValueError):
                        case.chain()
                else:
                    self.assertEqual(len(case.chain().operations),len(ranks)-1)

    def test_collective_domain(self):
        for values in ((0,1,2,0,0,0),(1,-1,2,0,0,0),(1,2,0,0,0,0),
                       (1,2,3,0,0,0.1)):
            with self.assertRaises(ValueError):
                collective_components().specialize(*values)

    def test_tied_and_uncertified_selection_rejected(self):
        for t in (F(1,2),F(3,5)):
            with self.assertRaises(ValueError):
                equal_components().specialize(1,t).selection()


if __name__ == "__main__":
    unittest.main()
