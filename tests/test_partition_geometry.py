"""Independent exact controls for the classical §16.1–16.3 slice."""
import unittest
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from math import comb
from lattice_filtration_equations.partition_geometry import (
    Partition, prefix_sums, dominated_by, dominance_certificate,
    evaluate_profile, reduced_gap, paired_shape, paired_loss,
    rectangle_partitions, degree_polygon_concave, incidence_equation,
)


class PartitionGeometryTests(unittest.TestCase):
    def test_order_and_abel(self):
        x,y = (1,1,2),(2,1,1)
        self.assertTrue(dominated_by(x,y))
        self.assertFalse(dominated_by(y,x))
        self.assertFalse(dominated_by((0,0,0),y))
        self.assertEqual(prefix_sums(y),(0,2,3,4))
        u = (0,F(5,2),4,4)
        c = dominance_certificate(x,y,u)
        self.assertEqual(c.gaps,(0,1,1,0))
        self.assertEqual(c.curvatures,(1,F(3,2)))
        self.assertEqual(c.difference,F(5,2))
        self.assertTrue(c.monotone)
        c = dominance_certificate(x,y,(0,1,4,9))
        self.assertTrue(c.dominated)
        self.assertFalse(c.concave)
        self.assertEqual(c.difference,-4)
        c = dominance_certificate((0,0),(1,2),(0,3,4))
        self.assertEqual(c.difference,5)
        self.assertFalse(c.dominated)

    def test_independent_column_arithmetic(self):
        for n in range(1,6):
            for inc in combinations_with_replacement(range(5),n):
                p = Partition(tuple(reversed(inc)))
                heights = [sum(x > j for x in p.rows) for j in range(p.width)]
                self.assertEqual(p.multiplicities,tuple(heights.count(g) for g in range(1,n+1)))
                self.assertEqual(Partition.from_multiplicities(p.multiplicities),p)
                self.assertEqual(p.f,sum(h*(n-h) for h in heights))
                self.assertEqual(p.reduced.f,p.f)
                self.assertEqual(p.size,sum(heights))
                u = tuple(F(g*(n-g),3) for g in range(n+1))
                self.assertEqual(p.evaluate(u),sum((u[h] for h in heights),F(0)))
                self.assertEqual(p.f,sum((n+1-2*i)*x for i,x in enumerate(p.rows,1)))

    def test_reduced_gap_exhaustive_small(self):
        checked = 0
        for n in range(2,5):
            candidates = [Partition(tuple(reversed(inc))) for inc in
                          combinations_with_replacement(range(5),n)]
            for nu in candidates:
                if not nu.is_reduced or nu.width > 2:
                    continue
                for mu in candidates:
                    if mu.dominated_by(nu.scale(2)):
                        self.assertLessEqual(mu.f,2*nu.f)
                        if mu.reduced.width <= nu.width:
                            a,b = reduced_gap(nu,mu)
                            self.assertGreaterEqual(a,b)
                            checked += 1
        self.assertGreater(checked,20)
        with self.assertRaises(ValueError):
            reduced_gap(Partition((2,0)),Partition((4,0)))

    def test_paired_equation_exhaustive(self):
        for n in range(2,8):
            for g in range(1,n):
                for m in range(4):
                    family = tuple(rectangle_partitions(n,g,m))
                    self.assertEqual(len(family),comb(m+min(g,n-g),min(g,n-g)))
                    outputs = set()
                    for a in family:
                        p = paired_shape(a,g,m)
                        c = [sum(x > j for x in a.rows) for j in range(a.width)]
                        heights = [g]*(2*(m-a.width))+[h for x in c for h in (g-x,g+x)]
                        direct = tuple(sum(h > i for h in heights) for i in range(n))
                        self.assertEqual(p.rows,direct)
                        self.assertEqual(p.size,2*m*g)
                        self.assertTrue(p.dominated_by(Partition.rectangle(n,g,2*m)))
                        self.assertEqual(paired_loss(a,g,m),2*sum(x*x for x in c))
                        self.assertEqual(sum(p.rows[:g]),2*m*g-a.size)
                        outputs.add(p)
                    self.assertEqual(len(outputs),len(family))
                    self.assertEqual(set(rectangle_partitions(n,g,m,even_nonzero=True)),
                                     {a for a in family if a.size and a.size%2 == 0})

    def test_determinants_and_incidence(self):
        a,b = Partition((1,1,0,0)),Partition((2,0,0,0))
        V = (1,1,2,8,64)
        self.assertTrue(a.dominated_by(b))
        self.assertTrue(degree_polygon_concave(V))
        self.assertEqual(a.determinant_product(V),2)
        self.assertEqual(b.determinant_product(V),1)
        self.assertFalse(degree_polygon_concave((1,4,1)))
        for p in (a,b,Partition((4,2,1,0)),Partition((2,2)),Partition((0,0))):
            self.assertEqual(incidence_equation(p),p.rows)
        with self.assertRaises(ValueError): incidence_equation(b,max_pairs=1)

    def test_huge_width_and_validation(self):
        p = Partition((10**30,10**20,0,0))
        self.assertEqual(p.reduced,p)
        self.assertEqual(Partition.from_multiplicities(p.multiplicities),p)
        self.assertEqual(paired_loss(p,2,10**30),2*(10**30+3*10**20))
        with self.assertRaises(ValueError): p.determinant_product((1,2,3,4,5))
        with self.assertRaises(ValueError): tuple(rectangle_partitions(10,5,10**10))
        for rows in ((),(0,1),(1,-1),(True,0),(1.0,0)):
            with self.assertRaises(ValueError): Partition(rows)
        with self.assertRaises(ValueError): dominated_by((1,2),(1,))
        with self.assertRaises(ValueError): evaluate_profile((1,2),(1,2,3))
        with self.assertRaises(ValueError): paired_shape(Partition((2,1,0)),1,2)
        with self.assertRaises(ValueError): paired_shape(Partition((2,0,0)),1,1)
        with self.assertRaises(ValueError): degree_polygon_concave((1,0))


if __name__ == "__main__":
    unittest.main()
