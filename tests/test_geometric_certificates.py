"""XCVII: independent exact form comparisons and certificate controls."""
import unittest
from fractions import Fraction as F
from itertools import product,combinations
from sympy import Matrix
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.geometric_certificates import (
    form_order, degree_compare, IntegralFormWitness, verify_integral_form, certify_polygon,
)


def identity(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


class GeometricCertificateTests(unittest.TestCase):
    def test_psd_independent_principal_minors(self):
        zero = ((0,0,0),)*3
        idx = [(i,j) for i in range(3) for j in range(i,3)]
        supports = [s for k in range(1,4) for s in combinations(range(3),k)]
        for vals in product((-1,0,1),repeat=6):
            a = Matrix.zeros(3)
            for (i,j),v in zip(idx,vals):
                a[i,j] = a[j,i] = v
            rows = tuple(tuple(int(x) for x in row) for row in a.tolist())
            self.assertEqual(form_order(zero,rows),
                             all(a.extract(s,s).det() >= 0 for s in supports))
        self.assertTrue(form_order(((0,0),(0,0)),((0,0),(0,2))))
        self.assertFalse(form_order(((0,0),(0,0)),((0,1),(1,2))))
        with self.assertRaises(ValueError): form_order(((0,1),(0,0)),identity(2))

    def test_integral_form_and_negative_controls(self):
        L = Lattice("line-plane",((F(1,4),0),(0,4)))
        good = IntegralFormWitness(1,1,4,identity(2))
        a = verify_integral_form(L,good)
        self.assertEqual(a.determinant_power_lower,F(1,4))
        for bad in (IntegralFormWitness(1,1,1,L.gram),
                    IntegralFormWitness(1,1,3,identity(2)),
                    IntegralFormWitness(1,1,4,((1,0),(0,0))),
                    IntegralFormWitness(1,1,4,((1,1),(0,1))),
                    IntegralFormWitness(1,1,4,((1,2),(2,1))),
                    IntegralFormWitness(1,1,4,((True,0),(0,1)))):
            with self.assertRaises(ValueError): verify_integral_form(L,bad)
        with self.assertRaises(ValueError):
            verify_integral_form(L,IntegralFormWitness(1,5,4,identity(2)),max_entries=16)

    def test_exact_polygon_and_independent_solver(self):
        L = Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
        I = identity(3)
        w = (IntegralFormWitness(1,1,1,I),IntegralFormWitness(2,1,F(1,4),I))
        c = certify_polygon(L,I,(0,1,2,3),w)
        direct = canonical_small_filtration(L.gram)
        self.assertTrue(c.exact)
        self.assertEqual(c.ranks,direct.vertices)
        self.assertEqual(c.determinants,tuple(s.det_squared for s in direct.stages))
        self.assertEqual(c.determinants,(1,1,4,36))
        # Change coordinates integrally; the supplied flag is no longer coordinate-aligned.
        U = Matrix([[1,1,0],[0,1,0],[0,0,1]])
        G = U*Matrix(L.gram)*U.T
        N = Lattice("changed",tuple(tuple(int(v) for v in row) for row in G.tolist()))
        B = tuple(tuple(int(v) for v in row) for row in U.inv().tolist())
        E = Matrix(ExteriorReference(U))
        form1 = U*U.T
        form2 = E*E.T
        ws = (IntegralFormWitness(1,1,1,tuple(tuple(int(v) for v in row) for row in form1.tolist())),
              IntegralFormWitness(2,1,F(1,4),tuple(tuple(int(v) for v in row) for row in form2.tolist())))
        self.assertEqual(certify_polygon(N,B,(0,1,2,3),ws).determinants,c.determinants)

    def test_approximate_polygon_and_tensor_exponent(self):
        L = Lattice("oblique-free",((1,0),(0,4)))
        I = identity(2)
        w = (IntegralFormWitness(1,2,1,identity(4)),)
        c = certify_polygon(L,I,(0,2),w,slack_factor=2)
        self.assertFalse(c.exact)
        self.assertEqual(c.forms[0].tensor_rank,4)
        self.assertEqual(c.determinants,(1,4))
        with self.assertRaises(ValueError): certify_polygon(L,I,(0,2),w)
        with self.assertRaises(ValueError): certify_polygon(L,I,(0,2),w,slack_factor=F(19,10))
        with self.assertRaises(ValueError): certify_polygon(L,I,(0,2),())
        with self.assertRaises(ValueError): certify_polygon(L,((2,0),(0,1)),(0,2),w,slack_factor=2)
        with self.assertRaises(ValueError): certify_polygon(L,((0,1),(1,0)),(0,1,2),w,slack_factor=2)
        with self.assertRaises(ValueError): certify_polygon(L,I,(0,1,2),w,max_bits=1)

    def test_semistable_exact_and_redundant_vertex(self):
        L = Lattice("square",((2,0),(0,2)))
        w = (IntegralFormWitness(1,1,F(1,2),identity(2)),)
        self.assertTrue(certify_polygon(L,identity(2),(0,2),w).exact)
        with self.assertRaises(ValueError): certify_polygon(L,identity(2),(0,1,2),w)

    def test_degree_compare(self):
        self.assertEqual(degree_compare(((4,1),(2,-2))),0)
        self.assertEqual(degree_compare(((4,-1),),F(1,2)),1)
        self.assertEqual(degree_compare(((4,1),),2),-1)
        with self.assertRaises(ValueError): degree_compare(((0,1),))
        with self.assertRaises(ValueError): degree_compare(((2,True),))
        with self.assertRaises(ValueError): degree_compare(((2,100),),max_bits=10)


def ExteriorReference(U):
    s = list(combinations(range(U.rows),2))
    return [[U.extract(i,j).det() for j in s] for i in s]


if __name__ == "__main__":
    unittest.main()
