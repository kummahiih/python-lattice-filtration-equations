"""Turning and scaling preserve the upstream connection semantics."""
import unittest
from fractions import Fraction
from sympy import Matrix, Rational, pi, sqrt, symbols, cos, simplify
from lattice_filtration_equations.geometry import (
    Vector, geometric_from_operator, t, s, l, generator_labels, generator_vectors, generator_gram,
    geometric_lattice, TransformedTerm)
from lattice_filtration_equations.geometric_analysis import simplify_geometry


class GeometryTests(unittest.TestCase):
    def setUp(self):
        self.I, self.O, self.C = geometric_from_operator(2)

    def test_turn_before_product(self):
        C = self.C
        a, b = C((1, 0)), C((0, 1))
        term = t(a, pi/3)*b
        edges = {(e.source, e.sink) for e in term.operations}
        self.assertEqual(edges, {((Rational(1,2), sqrt(3)/2), (0, 1))})
        self.assertNotEqual(term, t(a*b, pi/3))
        self.assertEqual(t(a*b, pi/3), t(a, pi/3)*t(b, pi/3))
        self.assertNotEqual(a*b, b*a)

    def test_square_triangle_and_scale(self):
        a = self.C((1,0))
        square = geometric_lattice(a*t(a, pi/2))
        triangle = geometric_lattice(a*t(a, pi/3))
        rectangle = geometric_lattice(a*s(t(a, pi/2), 2))
        self.assertEqual(square.gram, Matrix.eye(2))
        self.assertEqual(triangle.gram, Matrix([[1, Fraction(1,2)],[Fraction(1,2),1]]))
        self.assertEqual(triangle.determinant, Fraction(3,4))
        self.assertEqual(rectangle.determinant, 4)
        self.assertEqual(len(set(square.points(1))), 9)
        self.assertEqual(set(square.points(1, axes=(1,))), {(-1,), (0,), (1,)})

    def test_gram_uses_distinct_coordinates(self):
        v = self.C((1,2))
        pair = l(v,"one")+l(v,"two")
        self.assertEqual(len(generator_labels(pair)),2)
        self.assertEqual(generator_vectors(pair),((1,2),))
        self.assertEqual(generator_gram(pair),Matrix([[5]]))
        # A bare copy also shares the row. A distinct multiple keeps its own.
        term = pair+v+l(self.C((2,4)),"first")
        self.assertEqual(generator_vectors(term),((1,2),(2,4)))
        self.assertEqual(generator_gram(term),Matrix([[5,10],[10,20]]))

    def test_arbitrary_dimension_and_noncommuting_planes(self):
        _, _, C = geometric_from_operator(8)
        a = C((1,)+(0,)*7)
        term = a
        for j in range(2,9):
            term *= t(a, pi/2, plane=(1,j))
        L = geometric_lattice(term)
        self.assertEqual((L.dimension, L.rank), (8,8))
        self.assertEqual(L.gram, Matrix.eye(8))
        self.assertNotEqual(t(t(a, pi/2, plane=(1,2)), pi/2, plane=(2,3)),
                            t(t(a, pi/2, plane=(2,3)), pi/2, plane=(1,2)))
        self.assertEqual(t(a, pi/2, plane=(2,1)), t(a, -pi/2, plane=(1,2)))

    def test_symbolic_rules(self):
        a = self.C((1,0))
        x,y,r,q = symbols("x y r q", real=True)
        for original, expected in (
                (t(t(a,x),y), t(a,x+y)),
                (s(s(a,r),q), s(a,r*q)),
                (t(s(a,r),x), s(t(a,x),r)),
                (t(t(a,x),-x), a),
                (s(a,1), a), (t(a,2*pi), a)):
            result = simplify_geometry(original)
            self.assertEqual(result, original)
            self.assertEqual(str(result), str(expected))
            self.assertEqual(str(simplify_geometry(result)), str(result))
        gram = generator_gram(a*t(a,x))
        self.assertEqual(simplify(gram[0,1]-cos(x)), 0)

    def test_factoring_and_difference(self):
        a,b = self.C((1,0)), self.C((0,1))
        for term, expected in (
                (t(a,pi/3)*t(b,pi/3), t(a*b,pi/3)),
                (s(a,2)+s(b,2), s(a+b,2)),
                (s(a,2)-s(b,2), s(a-b,2))):
            result = simplify_geometry(term)
            self.assertEqual(str(result), str(expected))
            self.assertEqual(result, term)
        self.assertNotEqual(s(a,0)-s(b,0), s(a-b,0))
        collapsed = simplify_geometry(s(a,0)-s(b,0))
        self.assertFalse(isinstance(collapsed, TransformedTerm))
        self.assertEqual(collapsed, self.O)

    def test_interfaces_and_connector(self):
        calls = []
        _, _, C = geometric_from_operator(2, lambda a,b: calls.append((a,b)))
        a,b,c = C((1,0)), C((0,1)), C((2,0))
        term = t(a*b+c*b, pi/2)
        self.assertEqual(calls, [])
        term.evaluate()
        self.assertEqual(set(calls), {((0,1),(-1,0)), ((0,2),(-1,0))})
        self.assertIs(t(self.I,pi/2), self.I)
        self.assertIs(s(self.O,0), self.O)
        self.assertEqual(t(a*b, pi/2).sinks, {Vector((0,1)),})
        self.assertEqual(t(a*b, pi/2).sources, {Vector((-1,0)),})
        self.assertEqual(t(self.C((1,0))*self.O,pi/2), t(self.C((1,0)),pi/2)*self.O)

    def test_reject_unsafe_and_degenerate(self):
        a = self.C((1,0))
        for bad in (0.1, "pi/2"):
            with self.assertRaises(TypeError):
                t(a,bad)
        with self.assertRaises(ValueError):
            t(a,pi/2,plane=(1,3))
        with self.assertRaises(ValueError):
            t(a,pi/2,plane=(1,1))
        with self.assertRaises(ValueError):
            self.C((1,0,0))
        with self.assertRaises(ValueError):
            geometric_lattice(a*s(a,2))
        with self.assertRaises(ValueError):
            geometric_lattice(s(a,0))
        with self.assertRaises(ValueError):
            geometric_lattice(a*t(a,symbols("x", real=True)))

    def test_illustration(self):
        from pathlib import Path
        from xml.etree import ElementTree
        from lattice_filtration_equations.geometric_examples import render_svg
        actual = render_svg()
        root = Path(__file__).resolve().parents[1]
        stored = (root / "doc/images/geometric-lattices.svg").read_text(encoding="utf-8")
        self.assertEqual(actual, stored)
        tree = ElementTree.fromstring(actual)
        ns = {"s": "http://www.w3.org/2000/svg"}
        # Four samples (49,49,25,27) plus one origin marker per panel.
        self.assertEqual(len(tree.findall(".//s:circle", ns)), 154)


if __name__ == "__main__":
    unittest.main()
