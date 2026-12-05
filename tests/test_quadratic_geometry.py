"""Independent exact embedding and quadratic-filtration controls."""
import unittest
from fractions import Fraction as F
from itertools import product
from sympy import Matrix, Rational, simplify
from lattice_filtration_equations.quadratic_geometry import QuadraticGeometry


class QuadraticGeometryTests(unittest.TestCase):
    def test_embedding_and_discriminant(self):
        for d in (2,3,5,13,-1,-2,-3,-7,-11):
            q = QuadraticGeometry(d)
            b = q.integral_basis
            E = Matrix.hstack(*(Matrix(q.embedding(x)) for x in b))
            self.assertEqual((E.T*E).applyfunc(simplify), Matrix(q.gram()))
            self.assertEqual(Matrix(q.trace_matrix()).det(), q.discriminant)
            self.assertEqual(q.lattice().det_squared, abs(q.discriminant))

    def test_principal_fractional_and_arbitrary_basis(self):
        for d in (2,5,-3,-7):
            q = QuadraticGeometry(d)
            b = q.principal_basis((F(1,3),F(2,5)))
            self.assertEqual(q.lattice(b).det_squared,
                             abs(q.discriminant)*q.norm((F(1,3),F(2,5)))**2)
            for x in (b, ((2,1),(3,-1))):
                dual = q.trace_dual_basis(x)
                self.assertEqual(Matrix([[q.trace(q.multiply(u,v)) for v in x]
                                         for u in dual]), Matrix.eye(2))
                metric_dual = q.metric_dual_basis(x)
                self.assertEqual(Matrix(q.gram(metric_dual)), Matrix(q.gram(x)).inv())

    def test_weighted_real(self):
        for d in (2,5,13):
            q = QuadraticGeometry(d)
            w = (4,1)
            E = Matrix.hstack(*(Matrix(q.embedding(x)) for x in q.integral_basis))
            W = Matrix.diag(*q.embedding(w))
            self.assertEqual((E.T*W*E).applyfunc(simplify), Matrix(q.gram(weight=w)))
            self.assertEqual(q.lattice(weight=w).det_squared,
                             abs(q.discriminant)*q.norm(w))
            self.assertEqual(Matrix(q.gram(q.metric_dual_basis(weight=w),weight=w)),
                             Matrix(q.gram(weight=w)).inv())

    def test_imaginary_bilinear_is_not_euclidean(self):
        q = QuadraticGeometry(-1)
        self.assertEqual(q.trace_matrix(), ((2,0),(0,-2)))
        self.assertEqual(q.gram(), ((2,0),(0,2)))
        self.assertNotEqual(q.trace_dual_basis(),q.metric_dual_basis())
        self.assertEqual(q.lattice(weight=(3,0)).det_squared,36)
        self.assertEqual(Matrix(q.gram(q.metric_dual_basis(weight=(3,0)),weight=(3,0))),
                         Matrix(q.gram(weight=(3,0))).inv())

    def test_filtration_formula(self):
        # Exhaustive finite norm cross-check plus independent exact rank-two solver.
        from lattice_filtration_equations import canonical_filtration
        for d in (2,3,5,6,13,17,-1,-2,-3,-7,-11):
            q = QuadraticGeometry(d)
            G = q.gram()
            norms = [sum(x[i]*G[i][j]*x[j] for i,j in product(range(2),repeat=2))
                     for x in product(range(-4,5),repeat=2) if any(x)]
            self.assertEqual(min(norms),2)
            stages = canonical_filtration([[int(v) for v in row] for row in G])
            self.assertEqual(tuple(len(s.basis) for s in stages), q.canonical_integral_ranks())

    def test_invalid_inputs(self):
        for d in (0,1,4,12,-4,True,1000001):
            with self.assertRaises(ValueError):
                QuadraticGeometry(d)
        q = QuadraticGeometry(2)
        for w in ((1,1),(0,0),(-2,0),(2.0,0)):
            with self.assertRaises(ValueError):
                q.gram(weight=w)
        with self.assertRaises(ValueError):
            QuadraticGeometry(-1).gram(weight=(2,1))
        with self.assertRaises(ValueError):
            q.gram(((1,1),(2,2)))
        with self.assertRaises(ValueError):
            q.principal_basis((0,0))
        with self.assertRaises(ValueError):
            q.embedding((1.0,0))


if __name__ == "__main__":
    unittest.main()
