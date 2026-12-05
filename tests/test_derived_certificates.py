"""Independent geometric and arithmetic controls for the derivation tape."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from sympy import Matrix
from lattice_filtration_equations.transformations import Lattice,LatticeMap,change_basis,identity_matrix
from lattice_filtration_equations.geometric_certificates import IntegralFormWitness
from lattice_filtration_equations.factored_certificates import FactoredForm
from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.derived_certificates import PolygonProof,RankBound,subquotient_geometry


def example(*,factored=False,approximate=False):
    L = Lattice("L",((1,0,0),(0,4,0),(0,0,9)))
    I = identity_matrix(3)
    if factored:
        forms = (FactoredForm(L,1,40,1,I),FactoredForm(L,2,40,F(1,4),I))
    else:
        forms = (IntegralFormWitness(1,1,1,I),IntegralFormWitness(2,1,F(1,4),I))
    return PolygonProof(L,I,(0,1,3) if approximate else (0,1,2,3),forms,
                        F(3,2) if approximate else F(1))


class DerivedCertificateTests(unittest.TestCase):
    def assert_canonical(self,p):
        direct = canonical_small_filtration(p.lattice.gram)
        self.assertEqual(p.ranks,direct.vertices)
        self.assertEqual(p.determinants,tuple(s.det_squared for s in direct.stages))

    def test_exact_dual(self):
        p = example()
        q = p.dual().check()
        self.assertEqual(q.determinants,(1,F(1,9),F(1,36),F(1,36)))
        self.assertEqual(tuple(w.bound for w in q.bounds),(9,36))
        self.assertTrue(q.exact)
        self.assert_canonical(q)
        self.assertEqual(q.density_squared,36)
        z = p.dual().dual().check()
        original = p.check()
        self.assertEqual(z.lattice.gram,original.lattice.gram)
        self.assertEqual(z.adapted_rows,original.adapted_rows)
        self.assertEqual(z.bounds,original.bounds)
        self.assertEqual(z.determinants,original.determinants)
        # Named bidual is intentionally not identical to the original object.
        self.assertNotEqual(z.lattice,original.lattice)

    def test_quotient_and_dual_composition(self):
        p = example()
        q = p.subquotient(1,3).check()
        self.assertEqual(q.lattice.gram,((4,0),(0,9)))
        self.assertEqual(q.determinants,(1,4,36))
        self.assertEqual(q.bounds,(RankBound(1,1,F(1,4)),))
        self.assert_canonical(q)
        a = p.subquotient(1,3).dual().check()
        b = p.dual().subquotient(0,2).check()
        self.assertEqual(a.determinants,b.determinants)
        self.assertEqual(a.bounds,b.bounds)
        self.assertEqual(a.density_squared,b.density_squared)
        z = p.subquotient(1,3).subquotient(1,2).check()
        direct = p.subquotient(2,3).check()
        self.assertEqual(z.lattice.gram,direct.lattice.gram)
        self.assertEqual(z.determinants,(1,9))
        self.assertEqual(z.bounds,())
        self.assertEqual(z.ranks,(0,1))
        self.assertTrue(z.exact)
        self.assertEqual(p.subquotient(2,3).dual().check().determinants,(1,F(1,9)))

    def test_nonorthogonal_quotient(self):
        # This adapted flag need not be canonical to test the typed geometry.
        L = Lattice("oblique",((5,2,1),(2,6,3),(1,3,7)))
        B = ((1,1,0),(0,1,1),(0,0,1))
        x = subquotient_geometry(L,B,1,3)
        G = Matrix(B)*Matrix(L.gram)*Matrix(B).T
        Q = G[1:,1:]-G[1:,:1]*G[:1,:1].inv()*G[:1,1:]
        self.assertEqual(Matrix(x.lattice.gram),Q)
        self.assertEqual(Matrix(x.quotient.lift).T*G*Matrix(x.quotient.lift),Q)
        self.assertTrue(x.inclusion.is_isometric_embedding)
        self.assertTrue(x.quotient.verify())
        self.assertEqual(subquotient_geometry(L,B,0,2).lattice.gram,
                         tuple(tuple(F(int(v)) for v in row) for row in G[:2,:2].tolist()))
        with self.assertRaises(ValueError): subquotient_geometry(L,((2,0,0),(0,1,0),(0,0,1)),1,3)

    def test_factored_large_and_isometry(self):
        p = example(factored=True)
        a = change_basis(p.lattice,((1,1,0),(0,1,1),(0,0,1)),"changed").inverse()
        q = p.transport(a).dual().subquotient(0,2).check()
        direct = p.dual().subquotient(0,2).check()
        self.assertEqual(q.determinants,direct.determinants)
        self.assertEqual(q.bounds,direct.bounds)
        self.assertEqual(q.bounds[0].exponent,40)
        self.assertEqual(q.bounds[0].bound,9**40)
        self.assert_canonical(q)

    def test_approximate_and_invalid_proofs(self):
        p = example(approximate=True)
        for proof in (p,p.dual(),p.subquotient(1,3),p.subquotient(0,1)):
            q = proof.check()
            self.assertEqual(q.slack_factor,F(3,2))
            self.assertFalse(q.exact)
        with self.assertRaises(ValueError): p.subquotient(0,2).check()
        with self.assertRaises(ValueError): p.subquotient(3,3).check()
        with self.assertRaises(ValueError): p.transport(LatticeMap(p.lattice,p.lattice,((2,0,0),(0,1,0),(0,0,1)))).check()
        with self.assertRaises(ValueError): replace(p,forms=p.check().bounds)
        with self.assertRaises(ValueError): replace(p,slack_factor=F(1)).dual().check()
        bad = replace(p,forms=(IntegralFormWitness(1,1,F(1,2),identity_matrix(3)),p.forms[1]))
        with self.assertRaises(ValueError): bad.dual().check()
        with self.assertRaises(ValueError): replace(p,steps=(("invent-bound",),))
        with self.assertRaises(ValueError): replace(p,steps=(("dual",),)*65)
        with self.assertRaises(ValueError): p.dual().check(max_bits=1)


if __name__ == "__main__":
    unittest.main()
