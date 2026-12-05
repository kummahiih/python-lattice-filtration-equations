"""Factored witness controls independent of the lazy implementation."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations,product
from sympy import Matrix,kronecker_product
from lattice_filtration_equations.transformations import Lattice,LatticeMap,change_basis
from lattice_filtration_equations.geometric_certificates import verify_integral_form,certify_polygon
from lattice_filtration_equations.factored_certificates import FactoredForm,certify_factored_polygon


def I(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


class FactoredCertificateTests(unittest.TestCase):
    def test_dense_equivalence_both_modes(self):
        L = Lattice("L",((2,1,0),(1,3,0),(0,0,4)))
        P = ((2,1,0),(1,2,0),(0,0,1))
        supports = list(combinations(range(3),2))
        G = Matrix(L.gram)
        K = Matrix([[G.extract(i,j).det() for j in supports] for i in supports])
        for ambient in (False,True):
            w = FactoredForm(L,2,2,2,P,ambient)
            phi = Matrix(P)
            if ambient:
                phi = Matrix([[phi.extract(i,j).det() for j in supports] for i in supports])
            full = kronecker_product(phi,phi)
            metric = kronecker_product(K,K)
            d = w.materialize()
            self.assertEqual(Matrix(d.form),full)
            self.assertEqual(w.verify(),verify_integral_form(L,d))
            self.assertEqual(w.determinant_factors[0][0]**w.determinant_factors[0][1],full.det())
            addresses = list(product(supports,repeat=2))
            for i,a in enumerate(addresses):
                for j,b in enumerate(addresses):
                    self.assertEqual(w.entry(a,b),full[i,j])
                    self.assertEqual(w.metric_entry(a,b),metric[i,j])

    def test_transport_composition_and_entries(self):
        L = Lattice("L",((1,0,0),(0,4,0),(0,0,9)))
        a = change_basis(L,((1,1,0),(0,1,1),(0,0,-1)),"N").inverse()
        b = change_basis(a.target,((1,0,0),(1,1,0),(0,0,1)),"P").inverse()
        U = Matrix(a.inverse().matrix)
        S = list(combinations(range(3),2))
        E = Matrix([[U.extract(i,j).det() for j in S] for i in S])
        T = kronecker_product(E,E)
        for ambient in (False,True):
            w = FactoredForm(L,2,2,1,I(3),ambient)
            z = w.transport(a)
            self.assertEqual(Matrix(z.materialize().form),T.T*T)
            self.assertEqual(z.transport(a.inverse()),w)
            self.assertEqual(z.transport(b),w.transport(a.then(b)))
            self.assertEqual(z.verify(),w.verify())
            addresses = list(product(S,repeat=2))
            for i,x in enumerate(addresses):
                for j,y in enumerate(addresses):
                    self.assertEqual(w.inverse_map_entry(a,x,y),T[i,j])

    def test_large_tensor_and_polygon(self):
        L = Lattice("L",((1,0),(0,4)))
        w = FactoredForm(L,1,40,1,I(2),True)
        self.assertEqual(w.rank,2**40)
        self.assertEqual(w.stored_entries,4)
        self.assertEqual(w.verify().bound,1)
        c = certify_factored_polygon(L,I(2),(0,1,2),(w,))
        self.assertTrue(c.exact)
        self.assertEqual(c.determinants,(1,1,4))
        a = change_basis(L,((1,1),(0,1)),"N").inverse()
        z = w.transport(a)
        self.assertEqual(z.entry(((1,),)*40,((1,),)*40),2**40)
        self.assertEqual(z.metric_entry(((1,),)*40,((1,),)*40),5**40)
        self.assertEqual(w.inverse_map_entry(a,((0,),)*40,((1,),)*40),1)
        with self.assertRaises(ValueError): w.materialize()
        with self.assertRaises(ValueError): z.metric_entry(((1,),)*40,((1,),)*40,max_bits=5)

    def test_large_exterior_ambient_factor(self):
        n = 20
        L = Lattice("L",tuple(tuple(2 if i==j else 0 for j in range(n)) for i in range(n)))
        w = FactoredForm(L,10,3,F(1,2),I(n),True)
        self.assertEqual(w.exterior_rank,184756)
        self.assertEqual(w.rank,184756**3)
        self.assertEqual(w.verify().bound,F(1,2**30))
        s = (tuple(range(10)),)*3
        self.assertEqual(w.entry(s,s),1)
        self.assertEqual(w.metric_entry(s,s),2**30)
        self.assertEqual(w.stored_entries,400)
        with self.assertRaises(ValueError): w.materialize()

    def test_polygon_adapter_and_negative_controls(self):
        L = Lattice("L",((1,0,0),(0,4,0),(0,0,9)))
        w = (FactoredForm(L,1,2,1,I(3)),FactoredForm(L,2,2,F(1,4),I(3)))
        self.assertEqual(certify_factored_polygon(L,I(3),(0,1,2,3),w),
                         certify_polygon(L,I(3),(0,1,2,3),tuple(x.materialize() for x in w)))
        for bad in (replace(w[0],bound=F(1,2)),replace(w[0],factor=((1,0,0),(0,0,0),(0,0,1))),
                    replace(w[0],factor=((F(1,2),0,0),(0,1,0),(0,0,1)))):
            with self.assertRaises(ValueError): bad.verify()
        with self.assertRaises(ValueError): w[0].verify(max_entries=1)
        with self.assertRaises(ValueError): w[1].verify(max_bits=1)
        with self.assertRaises(ValueError): w[0].entry(((0,),),((0,),))
        with self.assertRaises(ValueError): w[0].transport(LatticeMap(L,L,((1,1,0),(0,1,0),(0,0,1))))
        other = Lattice("other",L.gram)
        with self.assertRaises(ValueError): certify_factored_polygon(other,I(3),(0,1,2,3),w)
        with self.assertRaises(ValueError): certify_factored_polygon(L,I(3),(0,1,2,3),w[:1])


if __name__ == "__main__":
    unittest.main()
