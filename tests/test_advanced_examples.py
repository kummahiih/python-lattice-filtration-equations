import unittest
from fractions import Fraction as F
from lattice_filtration_equations import context_equal, saturate, expression_cost
from lattice_filtration_equations.examples import compare_modes
from lattice_filtration_equations.advanced_examples import (
    summand_grid, merged_summand_filtration, tied_refinement,
    meet_join_diamond, quotient_tower, projection, projected_gram, matmul, transpose,
)


class AdvancedLatticeTests(unittest.TestCase):
    def test_grid_paths_and_factoring(self):
        e, paths = summand_grid()
        self.assertEqual(len(set(paths)),6)
        self.assertTrue(e.verify())
        self.assertEqual(len(e.compact.operations),12)
        self.assertEqual(e.compact.sinks,{"M00"})
        self.assertEqual(e.compact.sources,{"M22"})
        for path in paths:
            self.assertEqual([e.nodes[n].rank for n in path],list(range(5)))
        self.assertLess(expression_cost(e.compact),expression_cost(e.expanded))
        # A Cartesian product of consecutive ranks would add false inclusions.
        invalid = e.C("M10","M01")*e.C("M20","M11","M02")
        self.assertFalse(e.check_inclusions(invalid))

    def test_canonical_merge_and_ties(self):
        e,names,chain,stages,quotients = merged_summand_filtration()
        self.assertEqual(names,("M00","M10","M11","M22"))
        self.assertEqual([s.rank for s in stages],[0,1,2,4])
        self.assertEqual([(q.rank,q.det_squared) for q in quotients],
                         [(1,1),(1,4),(2,81)])
        self.assertTrue(e.check_inclusions(chain))
        self.assertTrue(all(a.compare_slope(b)==-1 for a,b in zip(quotients,quotients[1:])))
        # Every grid path splits the final tie and is not the canonical chain.
        self.assertNotIn(names,summand_grid()[1])
        t=tied_refinement()
        self.assertTrue(t.verify())
        for p in ("M21","M12"):
            self.assertEqual(t.nodes[p].quotient(t.nodes["M11"]).compare_slope(
                t.nodes["M22"].quotient(t.nodes[p])),0)

    def test_meet_and_join(self):
        e=meet_join_diamond()
        self.assertTrue(e.verify())
        a,b,m,j=(e.nodes[k] for k in ("A","B","M","J"))
        self.assertEqual(a.axes & b.axes,m.axes)
        self.assertEqual(a.axes | b.axes,j.axes)
        self.assertEqual(a.rank+b.rank,m.rank+j.rank)
        self.assertEqual(a.det_squared*b.det_squared,m.det_squared*j.det_squared)
        self.assertEqual(a.quotient(m),j.quotient(b))
        self.assertEqual(b.quotient(m),j.quotient(a))
        self.assertFalse(e.check_inclusions(e.C("A")*e.C("B")))

    def test_exact_projection_tower(self):
        q=quotient_tower()
        self.assertTrue(q.verify())
        g=q.gram
        p1,p2=q.projections[1],q.projections[2]
        self.assertEqual(p1,((0,F(-1,4),F(-1,4)),(0,1,0),(0,0,1)))
        self.assertEqual(p2,((0,0,F(-1,5)),(0,0,F(-1,5)),(0,0,1)))
        for k,p in q.projections.items():
            self.assertEqual(matmul(p,p),p)
            self.assertEqual(matmul(transpose(p),g),matmul(g,p))
            for row in p:
                self.assertEqual(row[:k],(0,)*k)
        self.assertEqual(matmul(p2,p1),p2)
        self.assertEqual(matmul(p1,p2),p2)
        self.assertEqual(projected_gram(g,1),((F(35,4),F(7,4)),(F(7,4),F(63,4))))
        self.assertEqual(projected_gram(g,2),((F(77,5),),))
        self.assertEqual(projected_gram(g,3),())
        self.assertNotEqual(projected_gram(g,2),((g[2][2],),))
        with self.assertRaises(ValueError):
            projection(g,4)
        self.assertFalse(q.check_maps(q.C(2)*q.C(1)))

    def test_projection_covariance_under_block_lifts(self):
        from sympy import Matrix, eye, diag
        # Construct a positive definite rational metric with dense
        # off-diagonal entries independently of the projection code.
        b = Matrix(((1,2,-1,0,3),(0,1,1,-2,0),(0,0,1,2,1),
                    (0,0,0,1,-1),(0,0,0,0,1)))
        g = b.T*diag(2,3,5,7,11)*b/13
        native = lambda a: tuple(tuple(F(int(v.p),int(v.q)) for v in row)
                                 for row in a.tolist())
        for k in range(1,5):
            with self.subTest(prefix=k):
                p = Matrix(projection(native(g),k))
                # Change both diagonal blocks by nonunimodular bases,
                # with very large off-block lifts.
                h = eye(5)
                for i in range(5):
                    h[i,i] = i+2
                    for j in range(i+1,5):
                        h[i,j] = (-1)**(i+j)*(10**12+i+j)
                restricted = h.T*g*h
                q = Matrix(projection(native(restricted),k))
                self.assertEqual(h*q,p*h)
                self.assertEqual(q*q,q)
                self.assertEqual(q.T*restricted,restricted*q)
                schur = g[k:,k:]-g[k:,:k]*g[:k,:k].inv()*g[:k,k:]
                tail = h[k:,k:]
                self.assertEqual(Matrix(projected_gram(native(restricted),k)),
                                 tail.T*schur*tail)

    def test_all_modes(self):
        for e in (summand_grid()[0],tied_refinement(),meet_join_diamond()):
            for mode,r,_ in compare_modes(e,max_rounds=3,max_nodes=1000):
                self.assertTrue(r.verify())
                self.assertTrue(e.check_inclusions(r.expression))
                self.assertLessEqual(r.cost,r.original_cost)
        q=quotient_tower()
        for mode in ("plain","intersection","lattice"):
            r=saturate(q.expanded,mode=mode,max_rounds=3,max_nodes=1000)
            self.assertTrue(r.verify())
            self.assertTrue(q.check_maps(r.expression))
            self.assertEqual(r.cost,7)


if __name__ == "__main__":
    unittest.main()
