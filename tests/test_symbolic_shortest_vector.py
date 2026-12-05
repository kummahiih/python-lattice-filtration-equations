"""Every illustrated SVP result is independently checked in unit discovery."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from xml.etree import ElementTree as ET
from contextlib import redirect_stdout
from io import StringIO
import unittest
from category_equations import from_operator
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.euclidean_minima import successive_minima
from lattice_filtration_equations.symbolic_shortest_vector import (
    symbolic_vector_candidates,symbolic_shortest_vector,vector_examples,main,
)


class SymbolicVectorTests(unittest.TestCase):
    def test_examples_and_global_minimum(self):
        for result,expected in zip(vector_examples(),(1,2)):
            self.assertTrue(result.verify())
            self.assertTrue(result.exact)
            self.assertEqual(result.check(),(expected,expected))
            self.assertEqual(result.squared_length,expected)
            self.assertEqual(successive_minima(result.lattice).squared_minima[0],expected)
            G = result.lattice.gram
            q = lambda x,y:G[0][0]*x*x+2*G[0][1]*x*y+G[1][1]*y*y
            self.assertEqual(min(q(x,y) for x,y in product(range(-4,5),repeat=2) if x or y),expected)
            self.assertFalse(replace(result,vector=(0,0)).verify())
            self.assertFalse(replace(result,selected="unknown").verify())
            self.assertFalse(replace(result,lattice=Lattice("other",G)).verify())
        self.assertEqual(vector_examples()[0].vector,(1,-1))

    def test_missing_short_vector_and_sign_semantics(self):
        I,O,C = from_operator(lambda a,b:None)
        L = Lattice("oblique",((5,6),(6,8)))
        term = C("+a")*C("a")+C("+b")*C("b")
        result = symbolic_shortest_vector(L,("a","b"),term)
        self.assertEqual(result.check(),(1,5))
        self.assertFalse(result.exact)
        self.assertTrue(result.verify())
        self.assertEqual(symbolic_vector_candidates(L,("a","b"),C("+a","-b")*C("x")),
                         (("x",(1,-1)),))
        # Repeated category connections are a set, not multiplicities.
        self.assertEqual(symbolic_vector_candidates(L,("a","b"),C("+a")*C("x")+C("+a")*C("x")),
                         (("x",(1,0)),))
        for bad in (I,O,C("+a","-a")*C("x"),C("a")*C("x"),C("+a")*C("-b")):
            with self.assertRaises(ValueError): symbolic_vector_candidates(L,("a","b"),bad)
        with self.assertRaises(ValueError): symbolic_vector_candidates(L,("a","a"),term)

    def test_rational_metric_and_budget(self):
        _,_,C = from_operator(lambda a,b:None)
        L = Lattice("rational",((F(1,2),0),(0,F(3,2))))
        result = symbolic_shortest_vector(L,("a","b"),C("+a")*C("a")+C("+b")*C("b"))
        self.assertEqual(result.check(),(F(1,2),F(1,2)))
        self.assertFalse(result.verify(max_entries=1))
        with self.assertRaises(ValueError):
            symbolic_shortest_vector(L,("a","b"),C("+a")*C("a"),max_entries=1)

    def test_picture_data_and_cli(self):
        root = Path(__file__).resolve().parents[1]/"doc"/"images"
        ns = {"s":"http://www.w3.org/2000/svg"}
        for result,filename in zip(vector_examples(),("shortest-vector-oblique.svg","shortest-vector-hexagonal.svg")):
            svg = ET.parse(root/filename)
            shown = {x.attrib["data-name"]:(int(x.attrib["data-a"]),int(x.attrib["data-b"]))
                     for x in svg.findall(".//s:line[@data-name]",ns)}
            self.assertEqual(shown,dict(result.candidates))
            for line in svg.findall(".//s:line[@data-name]",ns):
                self.assertEqual(F(line.attrib["data-square"]),
                    sum(a*b*result.lattice.gram[i][j]
                        for i,a in enumerate(shown[line.attrib["data-name"]])
                        for j,b in enumerate(shown[line.attrib["data-name"]])))
        out = StringIO()
        with redirect_stdout(out):
            main()
        self.assertIn("oblique difference (1, -1) squared interval: 1 1 exact: True",out.getvalue())
        self.assertIn("hexagonal a (1, 0) squared interval: 2 2 exact: True",out.getvalue())


if __name__=="__main__":
    unittest.main()
