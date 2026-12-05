import unittest
from dataclasses import replace
from fractions import Fraction as F
from math import comb,prod
from lattice_filtration_equations.transformations import Lattice,identity_matrix,change_basis
from lattice_filtration_equations.geometric_certificates import IntegralFormWitness
from lattice_filtration_equations.factored_certificates import FactoredForm
from lattice_filtration_equations.derived_certificates import PolygonProof
from lattice_filtration_equations.euclidean_minima import successive_minima
from lattice_filtration_equations.filtration_length_bounds import (
    certify_filtration_lengths,LengthLower,FiltrationLengthCertificate,
)


def diagonal(values,*,factored=False,ranks=None,slack=1):
    n = len(values)
    L = Lattice("diagonal",tuple(tuple(v if i==j else 0 for j in range(n))
                                 for i,v in enumerate(values)))
    forms = []
    for k in range(1,n):
        C = F(1,prod(values[:k]))
        I = identity_matrix(comb(n,k))
        forms.append(FactoredForm(L,k,40,C,I) if factored else IntegralFormWitness(k,1,C,I))
    return PolygonProof(L,identity_matrix(n),tuple(range(n+1)) if ranks is None else ranks,
                        tuple(forms),slack)


class FiltrationLengthTests(unittest.TestCase):
    def assert_bounds(self,p):
        c = certify_filtration_lengths(p)
        ledger = c.check()
        actual = successive_minima(ledger.lattice).squared_minima
        for v,item in zip(actual,ledger.intervals):
            self.assertLessEqual(item.lower.compare(v),0)
            self.assertLessEqual(v,item.upper)
            if item.exact:
                self.assertEqual(v,item.upper)
        for w in ledger.windows:
            self.assertGreaterEqual(prod(actual[w.a:w.j])**w.exponent,w.lower)
        self.assertTrue(c.verify())
        return ledger

    def test_exact_diagonal_and_large_factored(self):
        p = diagonal((1,4,9),factored=True)
        a = self.assert_bounds(p)
        self.assertTrue(a.exact)
        self.assertEqual(a.squared_minima,(1,4,9))
        # Rank 5 is outside the CII enumeration API.
        p = diagonal((1,4,9,16,25),factored=True)
        self.assertEqual(certify_filtration_lengths(p).check().squared_minima,(1,4,9,16,25))
        self.assertEqual(certify_filtration_lengths(p.dual()).check().squared_minima,
                         (F(1,25),F(1,16),F(1,9),F(1,4),F(1)))
        self.assertEqual(certify_filtration_lengths(p.subquotient(2,5)).check().squared_minima,(9,16,25))

    def test_positive_slack_and_isometry(self):
        p = diagonal((1,4,9),ranks=(0,1,3),slack=F(3,2))
        self.assertEqual(self.assert_bounds(p).squared_minima,(1,4,9))
        a = change_basis(p.lattice,((1,1,0),(0,1,1),(0,0,1)),"changed").inverse()
        self.assertEqual(self.assert_bounds(p.transport(a)).squared_minima,(1,4,9))
        self.assertEqual(self.assert_bounds(p.dual()).squared_minima,(F(1,9),F(1,4),1))

    def test_nondiagonal_bounds_not_claimed_exact(self):
        L = Lattice("hexagonal",((2,1),(1,2)))
        I = identity_matrix(2)
        # 1*I <= G; slack sqrt(3) is safely covered by factor 2.
        p = PolygonProof(L,I,(0,2),(IntegralFormWitness(1,1,1,I),),F(2))
        a = self.assert_bounds(p)
        self.assertFalse(a.exact)
        self.assertEqual(a.intervals[0].lower.compare(1),0)
        self.assertEqual(a.intervals[1].lower.compare(F(3,2)),1)
        self.assertEqual(a.intervals[1].lower.compare(2),-1)
        with self.assertRaises(ValueError): a.squared_minima

    def test_optional_independent_family_tightens_upper(self):
        # A poor adapted basis of a square lattice, with exact coarse polygon.
        L = Lattice("square",((1,0),(0,1)))
        p = PolygonProof(L,((1,3),(0,1)),(0,2),
                         (IntegralFormWitness(1,1,1,identity_matrix(2)),))
        a = certify_filtration_lengths(p).check()
        self.assertEqual(tuple(x.upper for x in a.intervals),(1,10))
        self.assertFalse(a.exact)
        b = certify_filtration_lengths(p,((1,0),(0,1))).check()
        self.assertEqual(b.squared_minima,(1,1))
        # Independent need not be unimodular; no assertion of a basis.
        c = certify_filtration_lengths(p,((2,0),(0,2))).check()
        self.assertEqual(tuple(x.upper for x in c.intervals),(1,4))
        for bad in (((1,0),(2,0)),((1,0),),((True,0),(0,1)),((1,0),(0,F(1,2)))):
            with self.assertRaises(ValueError): certify_filtration_lengths(p,bad)

    def test_rank_one_and_invalid_premises(self):
        p = diagonal((1,4))
        self.assertEqual(certify_filtration_lengths(p.subquotient(1,2)).check().squared_minima,(4,))
        bad = replace(p,forms=(IntegralFormWitness(1,1,F(1,2),identity_matrix(2)),))
        self.assertFalse(FiltrationLengthCertificate(bad).verify())
        with self.assertRaises(TypeError): certify_filtration_lengths(p.check())
        with self.assertRaises(ValueError): certify_filtration_lengths(p,max_bits=1)
        a = LengthLower(2,0,"test",2,F(3))
        b = LengthLower(2,0,"test",4,F(9))
        self.assertEqual(a.compare_bound(b),0)
        self.assertEqual(a.compare(F(3,2)),1)
        self.assertEqual(a.compare(2),-1)


if __name__ == "__main__":
    unittest.main()
