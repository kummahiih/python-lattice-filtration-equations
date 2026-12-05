import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from io import StringIO
from contextlib import redirect_stdout
from category_equations import from_operator
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.euclidean_minima import successive_minima
from lattice_filtration_equations.lightweight_svp import (
    FirstMinimumCertificate,first_minimum_certificate,lightweight_shortest_vector,main,
)


class LightweightTests(unittest.TestCase):
    def test_grid_and_psd_branches(self):
        for G,v,expected,scale in (
            (((5,6),(6,8)),(1,-1),1,None),
            (((2,1),(1,2)),(1,0),2,None),
            (((101,100),(100,101)),(1,-1),2,F(1)),
            (((F(1,3),0),(0,F(4,3))),(1,0),F(1,3),None),
            (((1,),),(1,),1,None)):
            L = Lattice("L",G)
            c = first_minimum_certificate(L,v)
            self.assertEqual(c.check(),(expected,expected))
            self.assertEqual(c.scale,scale)
            self.assertTrue(c.verify() and c.exact)
            self.assertEqual(successive_minima(L).squared_minima[0],expected)

    def test_independent_small_metrics(self):
        for a,b,c in product(range(1,5),range(-2,3),range(1,5)):
            if a*c<=b*b:
                continue
            L = Lattice("toy",((a,b),(b,c)))
            true = successive_minima(L).squared_minima[0]
            for v in ((1,0),(0,1),(1,-1),(1,1)):
                proof = first_minimum_certificate(L,v)
                lo,hi = proof.check()
                self.assertLessEqual(lo,true)
                self.assertLessEqual(true,hi)
                self.assertTrue(proof.verify())

    def test_incomplete_and_tampered(self):
        L = Lattice("L",((5,13),(13,34)))
        c = first_minimum_certificate(L,(1,0))
        self.assertEqual(c.check(),(1,5))
        self.assertFalse(c.exact)
        for t in (F(5),-1,True,0.5):
            self.assertFalse(replace(c,scale=t).verify())
        self.assertFalse(c.verify(max_entries=1))
        with self.assertRaises(ValueError): FirstMinimumCertificate(L,(0,0))
        with self.assertRaises(ValueError): first_minimum_certificate(L,(F(1,2),1))
        with self.assertRaises(ValueError): first_minimum_certificate(L,(1,0),max_entries=1)

    def test_symbolic_same_proposals_and_cli(self):
        _,_,C = from_operator(lambda a,b:None)
        L = Lattice("shared",((11,10),(10,11)))
        term = C("+a")*C("a")+C("+b")*C("b")+C("+a","-b")*C("difference")
        result = lightweight_shortest_vector(L,("a","b"),term)
        self.assertEqual(result.check(),(2,2))
        self.assertEqual(result.vector,(1,-1))
        self.assertTrue(result.exact and result.verify())
        self.assertFalse(replace(result,vector=(1,0)).verify())
        self.assertFalse(replace(result,certificate=first_minimum_certificate(L,(1,0))).verify())
        incomplete = lightweight_shortest_vector(L,("a","b"),C("+a")*C("a"))
        self.assertFalse(incomplete.exact)
        self.assertTrue(incomplete.verify())
        out = StringIO()
        with redirect_stdout(out):
            main()
        self.assertIn("first squared minimum interval: 2 2 exact: True",out.getvalue())


if __name__=="__main__":
    unittest.main()
