from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import unittest

from sympy import Matrix

from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.stability_certificates import (
    certify_root_stability, decide_stability, middle_rank_example,
    primitive_exterior_kernel, root_gram, stable_restriction,
)
from lattice_filtration_equations.transformations import Lattice


def independent_rank_four(lattice):
    """Independent small-box control using the classical bivector relation.

    Verify the small box [-2,2] is complete from inverse compound minors.
    In four dimensions a nonzero bivector is decomposable precisely when
    p12*p34-p13*p24+p14*p23=0. Grade three has no such obstruction.
    """
    g = Matrix(lattice.gram)
    D = g.det()
    result = []
    for k in (1,2,3):
        s = tuple(combinations(range(4),k))
        metric = Matrix([[g.extract(i,j).det() for j in s] for i in s])
        inv = metric.inv()
        # A coordinate of magnitude >= 3 would exceed the threshold.
        assert all(9**4>D**k*inv[i,i]**4 for i in range(len(s)))
        strict,tie = False,False
        # Independently use a tighter box of [-1,1] if valid.
        r = 1 if all(4**4>D**k*inv[i,i]**4 for i in range(len(s))) else 2
        for w in product(range(-r,r+1),repeat=len(s)):
            if gcd(*w)!=1 or next(x for x in w if x)<0:
                continue
            if k==2 and w[0]*w[5]-w[1]*w[4]+w[2]*w[3]:
                continue
            z = Matrix(w)
            q = (z.T*metric*z)[0]**4
            strict |= bool(q<D**k)
            tie |= bool(q==D**k)
        result.append((strict,tie))
    return tuple(result)


class StabilityTests(unittest.TestCase):
    def test_root_certificates_and_construction(self):
        for n in range(1,9):
            l = Lattice("A",root_gram(n))
            c = certify_root_stability(l,1)
            self.assertTrue(c.verify())
            self.assertFalse(replace(c,lower=True).verify())
            self.assertFalse(replace(c,lower=2).verify())
        for g in (((4,2,0),(2,2,1),(0,1,2)),
                  ((F(2,7),F(1,7)),(F(1,7),F(8,3))),
                  ((4,0,0,0),(0,1,0,0),(0,0,9,0),(0,0,0,16))):
            l = Lattice("L",g)
            c = stable_restriction(l)
            self.assertTrue(c.verify())
            self.assertEqual(c.inclusion.target,l)
            self.assertEqual(c.inclusion.source.det_squared,
                             c.index**2*l.det_squared)
            decision = decide_stability(c.inclusion.source)
            self.assertTrue(decision.verify())
            self.assertEqual(decision.status,"strictly_stable")
        with self.assertRaises(ValueError):
            stable_restriction(Lattice("thin",((1,0),(0,10000))),max_precision=1)

    def test_root_minor_support_and_volume_identity(self):
        # Independent zero-sum embedding of A_n into Z^(n+1).
        # Test all proper grades with dense integral columns, also after
        # a nonunimodular rescaling of one column.
        for n in range(2,7):
            a = Matrix(n,n,lambda i,j: (int(i==j) +
                        (i+1)*(j+1) if i<=j else 0))
            gram = Matrix(root_gram(n))
            for k in range(1,n):
                for multiplier in (1,3):
                    x = a[:,:k].copy()
                    x[:,0] = multiplier*x[:,0]
                    e = x.col_join(Matrix([[-sum(x[:,j]) for j in range(k)]]))
                    minors = [e.extract(s,range(k)).det()
                              for s in combinations(range(n+1),k)]
                    self.assertGreaterEqual(sum(v!=0 for v in minors),k+1)
                    self.assertEqual(sum(v*v for v in minors),(x.T*gram*x).det())
                    self.assertGreaterEqual(sum(v*v for v in minors),k+1)

    def test_psd_boundary_and_sufficient_not_complete(self):
        l = Lattice("rounded-A4",tuple(tuple(10+9*int(i==j) for j in range(4))
                                        for i in range(4)))
        self.assertEqual(l.det_squared,35721)
        self.assertTrue(certify_root_stability(l,9).verify())
        self.assertFalse(replace(certify_root_stability(l,9),lower=F(10)).verify())
        cube = Lattice("Z3",((1,0,0),(0,1,0),(0,0,1)))
        with self.assertRaises(ValueError):
            certify_root_stability(cube,F(1,4))
        c = decide_stability(cube)
        self.assertTrue(c.verify() and c.semistable)
        self.assertEqual(c.status,"semistable")
        self.assertEqual(c.witness.det_squared**3,cube.det_squared**c.witness.grade)

    def test_primitive_decomposable_and_non_decomposable(self):
        l = Lattice("A4",root_gram(4))
        self.assertIsNone(primitive_exterior_kernel(l,2,(1,0,0,0,0,1)))
        k = primitive_exterior_kernel(l,2,(1,1,0,0,0,0))
        self.assertTrue(k.verify())
        self.assertEqual(k.rank,2)
        for x in ((1,0,0,0),(0,1,1,0)):
            y = k.coordinates(x)
            self.assertEqual(tuple(sum(a*b for a,b in zip(row,y))
                                   for row in k.columns),x)
        with self.assertRaises(ValueError):
            k.coordinates((0,1,0,0))
        with self.assertRaises(ValueError):
            primitive_exterior_kernel(l,2,(2,0,0,0,0,0))

    def test_exterior_coordinate_iterators_are_bounded(self):
        l = Lattice("A4",root_gram(4))
        coordinates = (1,1,0,0,0,0)
        self.assertEqual(primitive_exterior_kernel(l,2,iter(coordinates)),
                         primitive_exterior_kernel(l,2,coordinates))
        consumed = []
        def too_many():
            for i in range(7):
                consumed.append(i)
                yield 1 if i==0 else 0
            self.fail("Exterior coordinates consumed past the first excess entry")
        with self.assertRaisesRegex(ValueError,"primitive integral exterior"):
            primitive_exterior_kernel(l,2,too_many())
        self.assertEqual(len(consumed),7)
        with self.assertRaises(ValueError):
            primitive_exterior_kernel(l,2,iter(coordinates[:5]))

    def test_middle_rank_instability(self):
        l = middle_rank_example()
        c = decide_stability(l)
        self.assertTrue(c.verify())
        self.assertEqual((c.status,c.witness.grade,c.witness.det_squared),("unstable",2,F(3)))
        self.assertFalse(c.semistable)
        self.assertEqual(independent_rank_four(l),((False,False),(True,False),(False,False)))
        self.assertEqual(independent_rank_four(Lattice("A4",root_gram(4))),
                         ((False,False),)*3)
        dual = decide_stability(l.dual())
        self.assertEqual((dual.status,dual.witness.grade),("unstable",2))
        self.assertFalse(replace(c,status="semistable").verify())
        self.assertFalse(replace(c,witness=replace(c.witness,det_squared=F(4))).verify())

    def test_planar_exact_crosscheck(self):
        for a,b,c in product(range(1,5),range(-2,3),range(1,5)):
            if a*c<=b*b:
                continue
            l = Lattice("plane",((a,b),(b,c)))
            x = decide_stability(l)
            self.assertEqual(x.semistable,len(rational_filtration(l.gram))==2)
            self.assertTrue(x.verify())
        a = Lattice("A4",root_gram(4))
        with self.assertRaises(ValueError):
            decide_stability(a,max_candidates=1)
        with self.assertRaises(ValueError):
            decide_stability(a,max_entries=1)
        self.assertFalse(decide_stability(a).verify(max_candidates=1))
        self.assertEqual(decide_stability(Lattice("line",((1,),))).status,"strictly_stable")


if __name__=="__main__":
    unittest.main()
