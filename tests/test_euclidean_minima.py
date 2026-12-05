import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from sympy import Matrix
from lattice_filtration_equations.transformations import Lattice,identity_matrix,change_basis
from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.geometric_certificates import IntegralFormWitness
from lattice_filtration_equations.derived_certificates import PolygonProof
from lattice_filtration_equations.euclidean_minima import (
    distance_squared,successive_minima,closest_point,certify_shortest,certify_unique_closest,
)


def diagonal_proof():
    L = Lattice("L",((1,0),(0,4)))
    I = identity_matrix(2)
    return PolygonProof(L,I,(0,1,2),(IntegralFormWitness(1,1,1,I),))


class EuclideanMinimaTests(unittest.TestCase):
    def test_minima_independent_rank_thresholds(self):
        for G in (((5,6),(6,8)),((2,1),(1,2)),((3,1,0),(1,2,1),(0,1,3)),
                  ((F(1,2),0),(0,F(3,2)))):
            L = Lattice("L",G)
            m = successive_minima(L)
            n = L.rank
            A = Matrix(G)
            points = [(x,(Matrix(x).T*A*Matrix(x))[0])
                      for x in product(range(-4,5),repeat=n) if any(x)]
            values = sorted({q for _,q in points})
            # Independent rank criterion on the set of all vectors at each radius.
            expected = []
            for q in values:
                rank = Matrix([x for x,v in points if v<=q]).rank()
                expected.extend([q]*(rank-len(expected)))
                if rank==n:
                    break
            self.assertEqual(m.squared_minima,tuple(expected))
            self.assertEqual(m.squared_minima[0],canonical_small_filtration(G).rank_minima[1])
            self.assertTrue(m.verify())
            self.assertFalse(replace(m,squared_minima=(F(0),)*n).verify())
        self.assertEqual(successive_minima(Lattice("oblique",((5,6),(6,8)))).squared_minima,(1,4))

    def test_closest_independent_and_ties(self):
        L = Lattice("L",((5,6),(6,8)))
        for t in ((F(1,2),F(1,2)),(F(2,3),F(-1,4)),(F(-7,5),F(9,7)),(2,-3)):
            c = closest_point(L,t)
            G = Matrix(L.gram)
            q = lambda x: (Matrix(x)-Matrix(t)).dot(G*(Matrix(x)-Matrix(t)))
            vals = sorted((q(x),x) for x in product(range(-8,9),repeat=2))
            self.assertEqual((c.distance_squared,c.point),vals[0])
            self.assertEqual(c.multiplicity,sum(v==vals[0][0] for v,x in vals))
            self.assertTrue(c.verify())
        square = Lattice("square",((1,0),(0,1)))
        c = closest_point(square,(F(1,2),F(1,2)))
        self.assertEqual((c.point,c.distance_squared,c.multiplicity),((0,0),F(1,2),4))
        self.assertFalse(c.unique)
        self.assertFalse(replace(c,multiplicity=1).verify())
        self.assertEqual(closest_point(square,(-2,3)).distance_squared,0)

    def test_basis_change(self):
        L = Lattice("L",((2,1),(1,2)))
        b = change_basis(L,((1,2),(0,1)),"changed")
        self.assertEqual(successive_minima(b.source).squared_minima,successive_minima(L).squared_minima)
        t = (F(2,5),F(-3,7))
        u = tuple(sum(a*x for a,x in zip(row,t)) for row in b.inverse().matrix)
        c,d = closest_point(L,t),closest_point(b.source,u)
        self.assertEqual(c.distance_squared,d.distance_squared)
        self.assertEqual(c.multiplicity,d.multiplicity)

    def test_polygon_bound_replay(self):
        p = diagonal_proof()
        c = certify_shortest(p,(1,0))
        self.assertEqual(c.check(),1)
        self.assertTrue(c.verify())
        self.assertFalse(replace(c,point=(0,1)).verify())
        self.assertFalse(replace(c,point=(0,0)).verify())
        z = certify_unique_closest(p,(F(1,5),F(1,10)),(0,0))
        self.assertEqual(z.check(),F(2,25))
        self.assertTrue(z.verify())
        self.assertEqual(closest_point(p.lattice,z.target).point,z.point)
        self.assertFalse(replace(z,point=(1,0)).verify())
        with self.assertRaises(ValueError): certify_unique_closest(p,(F(1,2),0),(0,0))
        self.assertEqual(certify_shortest(p.dual(),(0,1)).check(),F(1,4))
        self.assertEqual(certify_shortest(p.subquotient(1,2),(1,)).check(),4)

    def test_limits_and_exact_inputs(self):
        L = Lattice("L",((1,0),(0,1)))
        with self.assertRaises(ValueError): successive_minima(L,max_candidates=1)
        with self.assertRaises(ValueError): closest_point(L,(F(1,2),F(1,2)),max_candidates=1)
        with self.assertRaises(ValueError): closest_point(L,(0.5,0))
        with self.assertRaises(ValueError): distance_squared(L,(True,0),(0,0))
        with self.assertRaises(ValueError): successive_minima(Lattice("rank5",identity_matrix(5)))
        with self.assertRaises(ValueError): certify_shortest(diagonal_proof(),(1,0),max_bits=1)


if __name__ == "__main__":
    unittest.main()
