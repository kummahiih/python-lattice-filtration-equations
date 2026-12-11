"""Exterior geometry: independent exact matrix controls and negative cases."""
import unittest
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from dataclasses import replace
from sympy import Matrix
from lattice_filtration_equations.transformations import Lattice,LatticeMap
from lattice_filtration_equations.exterior_geometry import ExteriorPower,exterior_map,filtration_volumes
from lattice_filtration_equations.dual_examples import rational_filtration


class ExteriorGeometryTests(unittest.TestCase):
    def setUp(self):
        self.L = Lattice("oblique",((2,1,0),(1,3,0),(0,0,4)))

    def test_compound_and_determinant(self):
        G = Matrix(self.L.gram)
        for k in range(4):
            p = ExteriorPower(self.L,k)
            s = list(combinations(range(3),k))
            C = Matrix([[G.extract(i,j).det() for j in s] for i in s])
            self.assertEqual(Matrix(p.materialize().gram),C)
            self.assertEqual(p.det_squared(),C.det())
            self.assertEqual(Matrix(p.dual().materialize().gram),C.inv())
        p = ExteriorPower(self.L,2)
        self.assertEqual(p.gram_entry((0,2),(1,2)),4)
        self.assertEqual(p.det_squared(),400)

    def test_compound_inverse_and_volume_all_supported_grades(self):
        # Dense rational SPD Grams and independent exact minors. This
        # exercises higher grades as well as grade two, with rectangular
        # row matrices and dependent rows (zero exterior volume).
        for n in range(2,7):
            a = Matrix(n,n,lambda i,j: (i+2)*(j+1)*(-1)**(i+j)
                       if i<j else int(i==j))
            G = a.T*Matrix.diag(*range(2,n+2))*a/7
            gram = tuple(tuple(F(int(v.p),int(v.q)) for v in row)
                         for row in G.tolist())
            lattice = Lattice("dense",gram)
            for k in range(1,n):
                with self.subTest(n=n,k=k):
                    p = ExteriorPower(lattice,k)
                    C = Matrix(p.materialize().gram)
                    inv = Matrix(p.dual().materialize().gram)
                    self.assertEqual(C*inv,Matrix.eye(p.rank))
                    rows = tuple(tuple(int(v) for v in row)
                                 for row in a[:k,:].tolist())
                    R = Matrix(rows)
                    self.assertEqual(p.norm_squared(p.wedge(rows)),
                                     (R*G*R.T).det())
                    if k>1:
                        dependent = rows[:-1]+(rows[0],)
                        self.assertEqual(p.wedge(dependent),{})
                        self.assertEqual(p.volume_squared(dependent),0)

    def test_orientation_area_and_complement(self):
        p = ExteriorPower(self.L,2)
        rows = ((1,1,0),(0,1,1))
        w = p.wedge(rows)
        self.assertEqual(w,{(0,1):1,(0,2):1,(1,2):1})
        self.assertEqual(p.wedge(rows[::-1]),{s:-v for s,v in w.items()})
        self.assertEqual(p.wedge((rows[0],rows[0])),{})
        R = Matrix(rows)
        self.assertEqual(p.norm_squared(w),(R*Matrix(self.L.gram)*R.T).det())
        self.assertEqual(p.volume_squared(rows),33)
        self.assertTrue(p.is_primitive(w))
        self.assertFalse(p.is_primitive({s:2*v for s,v in w.items()}))
        self.assertFalse(p.is_primitive({}))
        self.assertFalse(p.is_primitive({(0,1):F(1,2)}))
        d = ExteriorPower(self.L.dual(),1)
        c = p.signed_complement(w)
        self.assertEqual(c,{(2,):1,(1,):-1,(0,):1})
        self.assertEqual(d.norm_squared(c),p.norm_squared(w)/self.L.det_squared)
        self.assertEqual(d.signed_complement(c),w)

    def test_complement_arbitrary_not_only_decomposable(self):
        L = Lattice("four",((2,1,0,0),(1,3,1,0),(0,1,4,0),(0,0,0,F(3,2))))
        for k in range(5):
            p = ExteriorPower(L,k)
            d = ExteriorPower(L.dual(),4-k)
            w = {s:i-2 for i,s in enumerate(p.supports()) if i != 2}
            c = p.signed_complement(w)
            self.assertEqual(d.norm_squared(c),p.norm_squared(w)/L.det_squared)
            self.assertEqual(d.signed_complement(c),{s:(-1)**(k*(4-k))*v for s,v in w.items()})

    def test_maps_functoriality(self):
        M = Lattice("plane",((2,1),(1,2)))
        N = Lattice("three",((2,1,0),(1,2,0),(0,0,1)))
        a = LatticeMap(M,N,((1,0),(0,1),(0,0)))
        b = LatticeMap(N,N,((0,1,0),(1,0,0),(0,0,-1)))
        for k in range(3):
            ea,eb = exterior_map(a,k),exterior_map(b,k)
            self.assertTrue(ea.is_isometric_embedding)
            self.assertTrue(eb.is_isometric_isomorphism)
            self.assertEqual(ea.then(eb),exterior_map(a.then(b),k))
            self.assertEqual(exterior_map(a.dual(),k).matrix,ea.dual().matrix)
        self.assertEqual(exterior_map(b,3).matrix,((F(1),),))

    def test_stage_volumes_and_negative_ledger(self):
        L = Lattice("coupled",((5,7),(7,12)))
        stages = rational_filtration(L.gram)
        ledger = filtration_volumes(L,stages)
        self.assertEqual([s.rank for s in ledger],[0,1,2])
        self.assertEqual(ledger[-1].det_squared,11)
        self.assertEqual(ledger[1].det_squared,3)
        self.assertEqual(ledger[-1].quotient_det_squared,F(11,3))
        with self.assertRaises(ValueError):
            filtration_volumes(L,(*stages[:-1],replace(stages[-1],det_squared=F(12))))
        with self.assertRaises(ValueError):
            filtration_volumes(L,(*stages[:-1],replace(stages[-1],basis=((2,0),(0,1)))))

    def test_large_grade_and_errors(self):
        # rank 20, middle-grade metric would have over 34 billion entries.
        L = Lattice("diagonal",tuple(tuple(2 if i==j else 0 for j in range(20)) for i in range(20)))
        p = ExteriorPower(L,10)
        self.assertEqual(p.rank,184756)
        self.assertEqual(p.determinant_exponent,comb(19,9))
        s = tuple(range(10))
        self.assertEqual(p.norm_squared({s:3}),9*2**10)
        with self.assertRaises(ValueError): p.det_squared(max_bits=100)
        with self.assertRaises(ValueError): p.materialize()
        with self.assertRaises(ValueError): p.supports()
        with self.assertRaises(ValueError): p.gram_entry(s[::-1],s)
        with self.assertRaises(ValueError): p.norm_squared({s:1.0})
        with self.assertRaises(ValueError): ExteriorPower(L,21)
        with self.assertRaises(ValueError): ExteriorPower(L,True)
        with self.assertRaises(ValueError):
            ExteriorPower(self.L,2).norm_squared({(0,1):1,(0,2):1},max_pairs=3)


if __name__ == "__main__":
    unittest.main()
