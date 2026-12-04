"""Crystal operations: exact labels, affine transformations and repetition."""
import unittest
from sympy import pi, Rational, symbols, sqrt
from lattice_filtration_equations import (
    geometric_from_operator, t, s, d, f, l, p, Site, Vector,
    generator_labels, generator_vectors, geometric_lattice, simplify_geometry)


class CrystalTests(unittest.TestCase):
    def setUp(self):
        self.I, self.O, self.C = geometric_from_operator(2)

    def test_labels_are_not_coordinates(self):
        a = self.C((0,0))
        x, y = l(a,"A"), l(a,"B")
        self.assertNotEqual(x,y)
        self.assertEqual(len(generator_labels(x+y)), 2)
        self.assertEqual(generator_vectors(x+y), ((0,0),))
        self.assertEqual(l(x+y,"A"), x)
        self.assertEqual(l(x,"A"), x)
        self.assertNotEqual(l(x-y,"A"), l(x,"A")-l(y,"A"))
        self.assertEqual(simplify_geometry(l(x,"B")), y)
        self.assertEqual(str(simplify_geometry(l(x,"B"))), str(y))
        with self.assertRaises(ValueError):
            geometric_lattice(x)
        with self.assertRaises(ValueError):
            l(a,"")

    def test_affine_operations_and_connections(self):
        a,b = self.C((1,2)), self.C((3,4))
        term = l(a,"A")*l(b,"B")
        moved = d(term,(2,-1))
        self.assertEqual({(e.source,e.sink) for e in moved.operations},
                         {(Site("A",(3,1)), Site("B",(5,3)))})
        self.assertEqual(generator_labels(f(term,(1,0))),
                         (Site("A",(-1,2)),Site("B",(-3,4))))
        self.assertEqual(f(f(term,(1,1)),(1,1)), term)
        self.assertEqual(generator_labels(s(t(term,pi/2),2)),
                         (Site("A",(-4,2)),Site("B",(-8,6))))
        self.assertNotEqual(d(t(a,pi/2),(1,0)), t(d(a,(1,0)),pi/2))
        self.assertEqual(t(d(a,(1,0)),pi/2), d(t(a,pi/2),(0,1)))
        self.assertIs(d(self.I,(1,2)), self.I)
        self.assertIs(l(self.O,"A"), self.O)

    def test_simplifier_rules(self):
        a,b = self.C((1,2)), self.C((0,1))
        x = symbols("x", real=True)
        for original, expected in (
                (d(d(a,(x,2)),(1,-2)),d(a,(x+1,0))),
                (d(a,(0,0)),a),
                (f(f(a,(1,1)),(1,1)),a),
                (l(l(a,"A"),"B"),l(a,"B")),
                (t(d(a,(1,0)),pi/2),d(t(a,pi/2),(0,1))),
                (s(d(a,(1,2)),2),d(s(a,2),(2,4))),
                (f(d(a,(1,2)),(1,0)),d(f(a,(1,0)),(-1,2))),
                (d(l(a,"A"),(2,0)),l(d(a,(2,0)),"A")),
                (d(a,(1,0))*d(b,(1,0)),d(a*b,(1,0))),
                (f(a,(1,0))-f(b,(1,0)),f(a-b,(1,0))),
                (l(a,"A")+l(b,"A"),l(a+b,"A"))):
            result=simplify_geometry(original)
            self.assertEqual(result,original)
            self.assertEqual(str(result),str(expected))
            self.assertEqual(str(simplify_geometry(result)),str(result))
        collision=l(l(a,"A"),"C")-l(l(a,"B"),"C")
        self.assertEqual(simplify_geometry(collision), self.O)

    def test_periodic_motif_and_cells(self):
        h=Rational(1,2)
        a=self.C((0,0))
        motif=l(a,"A")+l(d(a,(h,h)),"B")
        X=p(motif,((1,0),(0,1)))
        self.assertEqual((X.rank,X.dimension),(2,2))
        self.assertEqual(len(generator_labels(X.patch(1))),18)
        self.assertEqual(len(generator_labels(X.patch_ranges(range(2),range(3)))),12)
        self.assertEqual(generator_labels(X.cell((2,-1))),
                         (Site("A",(2,-1)),Site("B",(2+h,-1+h))))
        self.assertEqual(generator_labels(X.patch_ranges(range(0),range(2))),())
        Y=t(X,pi/2)
        self.assertEqual(Y.periods,((0,1),(-1,0)))
        self.assertEqual(Y.patch(1),t(X.patch(1),pi/2))
        self.assertEqual(d(X,(2,3)).periods,X.periods)
        self.assertEqual(d(X,(2,3)).patch(1),d(X.patch(1),(2,3)))
        self.assertEqual(s(X,2).patch(1),s(X.patch(1),2))
        self.assertEqual(f(X,(1,0)).patch(1),f(X.patch(1),(1,0)))
        self.assertEqual(l(X,"C").patch(1),l(X.patch(1),"C"))
        self.assertEqual((X+X).patch(1),X.patch(1))
        self.assertEqual(simplify_geometry(X).patch(1),X.patch(1))
        with self.assertRaises(ValueError):
            s(X,0)
        with self.assertRaises(ValueError):
            p(motif,((1,0),(2,0)))
        with self.assertRaises(ValueError):
            X+Y

    def test_periodic_edges_and_defects(self):
        a=self.C((0,0))
        bond=l(a,"A")*l(d(a,(1,0)),"B")
        X=p(bond,((1,0),))
        patch=X.patch(1)
        self.assertEqual(len(patch.operations),3)
        self.assertEqual(len(generator_labels(patch)),6)
        self.assertEqual(len((patch-X.cell((0,))).operations),2)

    def test_arbitrary_dimension_and_validation(self):
        _,_,C=geometric_from_operator(5)
        a=C((0,1,2,3,4))
        X=p(l(a,"site"),((1,0,0,0,0),(0,1,0,0,0)))
        self.assertEqual(t(X,pi/2,plane=(1,5)).dimension,5)
        self.assertEqual(generator_labels(f(a,(0,0,0,0,1))),
                         ((0,1,2,3,-4),))
        for bad in ((0,0,0,0,0),(1,2)):
            with self.assertRaises(ValueError):
                f(a,bad)
        with self.assertRaises(ValueError):
            d(a,(1,2))
        with self.assertRaises(TypeError):
            d(a,(1.0,0,0,0,0))

    def test_crystal_illustration(self):
        from pathlib import Path
        from xml.etree import ElementTree
        from lattice_filtration_equations.crystal_examples import examples, render_svg
        cscl, graphene = examples()
        self.assertEqual(len(generator_labels(cscl.patch(1))),54)
        self.assertEqual(len(generator_labels(graphene.patch(1))),18)
        actual = render_svg()
        root = Path(__file__).resolve().parents[1]
        self.assertEqual(actual, (root / "doc/images/crystal-motifs.svg").read_text(encoding="utf-8"))
        self.assertEqual(len(ElementTree.fromstring(actual).findall(".//{http://www.w3.org/2000/svg}circle")),30)


if __name__ == "__main__":
    unittest.main()
