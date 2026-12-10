"""Exact controls for classical finite level structures."""
import unittest
from itertools import product
from collections import Counter
from fractions import Fraction as F
from sympy import Matrix
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.level_geometry import LevelStructure
from lattice_filtration_equations.geometry import generator_labels


class LevelTests(unittest.TestCase):
    def setUp(self):
        self.square = Lattice("square",((1,0),(0,1)))

    def test_skew_kernel_and_independent_membership(self):
        # Non-diagonal quotient, including negative coefficients.
        B = ((2,1),(0,2))
        q = LevelStructure(self.square,B)
        self.assertEqual(q.order,4)
        self.assertEqual(q.label((0,2)),(1,0))
        self.assertEqual(q.add((0,1),(0,1)),(1,0))
        self.assertEqual(q.add((1,0),(1,0)),(0,0))
        inv = Matrix(B).inv()
        for x in product(range(-4,5),repeat=2):
            for y in product(range(-2,3),repeat=2):
                direct = all(v.q == 1 for v in inv*Matrix([a-b for a,b in zip(x,y)]))
                self.assertEqual(q.equivalent(x,y),direct)
        self.assertEqual(len(set(q.representatives())),4)
        self.assertEqual(q,LevelStructure(self.square,((1,2),(2,0))))
        self.assertEqual(q.kernel_lattice().det_squared,16)

    def test_isometry_and_label_actions(self):
        q = LevelStructure(self.square,((2,1),(0,2)))
        reflect = q.induced_isometry(((-1,0),(0,1)))
        # The reflection is identity on this quotient, despite not being identity on L.
        self.assertTrue(reflect.is_identity)
        negative = q.induced_isometry(((-1,0),(0,-1)))
        self.assertFalse(negative.is_identity)
        self.assertEqual(negative.apply((0,1)),(1,1))
        self.assertTrue(negative.then(negative).is_identity)
        with self.assertRaises(ValueError):
            q.induced_isometry(((0,-1),(1,0)))  # does not preserve kernel
        with self.assertRaises(ValueError):
            q.induced_isometry(((1,1),(0,1)))  # unimodular, not isometric
        self.assertEqual(q.automorphism(((3,0),(0,3))),negative)
        with self.assertRaises(ValueError):
            q.automorphism(((2,0),(0,2)))  # not onto

    def test_composite_action_without_unimodular_lift(self):
        q = LevelStructure(self.square,((4,0),(0,6)))
        a = q.automorphism(((3,0),(0,5)))
        labels = tuple(q.representatives())
        self.assertEqual({a.apply(x) for x in labels},set(labels))
        self.assertTrue(a.then(a).is_identity)
        for x in labels:
            for y in labels:
                self.assertEqual(a.apply(q.add(x,y)),q.add(a.apply(x),a.apply(y)))

    def test_rational_metric_and_rank_three(self):
        G = Lattice("rational",((F(1,2),0,0),(0,2,0),(0,0,3)))
        q = LevelStructure(G,((2,1,1),(0,3,2),(0,0,5)))
        self.assertEqual(q.order,30)
        self.assertEqual(q.kernel_lattice().det_squared,G.det_squared*30**2)
        self.assertEqual(len(tuple(q.representatives())),30)

    def test_skew_rank_four_complete_transversal(self):
        # The determinant annihilates the finite quotient, so the full
        # coefficient box modulo the determinant maps onto every coset.
        h = ((2,1,1,0),(0,1,0,0),(0,0,3,2),(0,0,0,1))
        l = Lattice("rank-four",tuple(tuple(int(i==j) for j in range(4))
                                     for i in range(4)))
        q = LevelStructure(l,h)
        self.assertEqual(q.order,6)
        inv = Matrix(h).inv()
        inv = tuple(tuple(F(int(v.p),int(v.q)) for v in row)
                    for row in inv.tolist())
        labels = tuple(q.representatives())
        self.assertEqual(len(set(labels)),6)
        self.assertTrue(all(q.label(x)==x for x in labels))
        seen = Counter()
        for x in product(range(q.order),repeat=4):
            # Also exercise floor reduction on negative coordinates.
            x = tuple(v-3*q.order if i%2 else v for i,v in enumerate(x))
            y = q.label(x)
            seen[y] += 1
            delta = tuple(a-b for a,b in zip(x,y))
            self.assertTrue(all(sum(a*b for a,b in zip(row,delta)).denominator==1
                                for row in inv))
        self.assertEqual(set(seen),set(labels))
        self.assertEqual(set(seen.values()),{q.order**3})
        # Distinct bounded labels cannot differ by a kernel vector.
        for x in labels:
            for y in labels:
                delta = tuple(a-b for a,b in zip(x,y))
                member = all(sum(a*b for a,b in zip(row,delta)).denominator==1
                             for row in inv)
                self.assertEqual(member,x==y)

    def test_coefficient_crystal(self):
        q = LevelStructure(self.square,((2,1),(0,2)))
        c = q.coefficient_crystal()
        self.assertEqual(c.periods,((2,0),(1,2)))
        self.assertEqual(len(generator_labels(c.motif)),4)
        for site in generator_labels(c.cell((2,-3))):
            self.assertEqual(site.label,"level:"+",".join(map(str,q.label(map(int,site.coordinates)))))

    def test_large_index_and_rejections(self):
        q = LevelStructure(self.square,((10**20,0),(0,10**20)))
        self.assertEqual(q.order,10**40)
        self.assertEqual(q.label((-1,10**20)),(10**20-1,0))
        with self.assertRaises(ValueError):
            q.representatives()
        with self.assertRaises(ValueError):
            q.coefficient_crystal()
        for b in (((1,0),(0,0)),((True,0),(0,1)),((1.0,0),(0,1))):
            with self.assertRaises(ValueError):
                LevelStructure(self.square,b)
        with self.assertRaises(ValueError):
            q.label((1,2,3))
        with self.assertRaises(ValueError):
            q.label((1.0,2))


if __name__ == "__main__":
    unittest.main()
