"""Independent exact reference checks for CCXVII."""
import unittest
from fractions import Fraction as F
from itertools import product

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

from lattice_filtration_equations.local_degrees import (
    compare_exponents, compare_local, exponent_ledger,
)
from lattice_filtration_equations.glue_extension import Enlargement, stage_glue
from lattice_filtration_equations.full_sections import section_sum
from lattice_filtration_equations.transformations import Lattice, LatticeMap, TransformationDiagram

I = ((1,0),(0,1))
G = ((2,1),(1,5))


def diag(entries):
    return tuple(tuple(x if i==j else 0 for j in range(len(entries)))
                 for i,x in enumerate(entries))


def rows(m):
    return tuple(tuple(F(x) for x in row) for row in m.tolist())


def integral(m):
    return all(x.is_Integer for x in m)


class LocalDegreesTests(unittest.TestCase):
    def test_exhaustive_exponent_ledgers(self):
        for p in (2,3):
            for a,b in product(product(range(-1,2),repeat=2),repeat=2):
                c = compare_exponents(G,p,a,b,(0,1,2))
                e = exponent_ledger(p,a,b,(0,2))
                self.assertEqual(c.graded, tuple(x-y for x,y in zip(a,b)))
                self.assertEqual(c.cumulative[-1],e.graded[0])
                self.assertEqual(c.intersection,diag(tuple(F(p)**max(x,y) for x,y in zip(a,b))))
                self.assertEqual(c.union_sum,diag(tuple(F(p)**min(x,y) for x,y in zip(a,b))))
                self.assertEqual(c.sum_defects,(1,1,1))
                self.assertEqual(c.left_quotients,(2*F(p)**(2*a[0]), F(9,2)*F(p)**(2*a[1])))
                self.assertEqual(c.right_quotients,(2*F(p)**(2*b[0]), F(9,2)*F(p)**(2*b[1])))

    def test_composition_reference_and_chart_change(self):
        a,b,c = (0,1,-1),(2,0,0),(-1,2,1)
        g = ((2,1,0),(1,5,1),(0,1,3))
        r = (0,1,3)
        x,y,z = [compare_exponents(g,2,u,v,r) for u,v in ((a,b),(b,c),(a,c))]
        for field in ('cumulative','graded'):
            self.assertEqual(tuple(s+t for s,t in zip(getattr(x,field),getattr(y,field))),getattr(z,field))
        self.assertEqual(tuple(s*t for s,t in zip(x.grade_ratios,y.grade_ratios)),z.grade_ratios)
        # Arbitrary flag-preserving rational chart change and independent
        # unimodular column change of both lattice bases.
        t = Matrix([[2,1,1],[0,3,1],[0,0,F(1,2)]])
        u = Matrix([[1,1,0],[0,1,1],[0,0,1]])
        v = Matrix([[0,1,0],[1,0,0],[0,0,-1]])
        new = compare_local(rows(t.T*Matrix(g)*t),rows(t.inv()*Matrix(x.left)*u),
                            rows(t.inv()*Matrix(x.right)*v),2,r)
        self.assertEqual((new.cumulative,new.grade_ratios,new.left_quotients,new.right_quotients),
                         (x.cumulative,x.grade_ratios,x.left_quotients,x.right_quotients))
        # A smaller common reference multiplies both indices by the same factor.
        k = Matrix(x.intersection)*2
        for s in r[1:]:
            aa,bb,kk = (m[:s,:s] for m in (Matrix(x.left),Matrix(x.right),k))
            i,j = abs((aa.inv()*kk).det()),abs((bb.inv()*kk).det())
            self.assertEqual(F(j/i),x.ratios[r.index(s)])

    def test_nested_three_lattice_composition(self):
        # Distinct successive enlargements with an actual integral arrow each.
        bases = (diag((4,2)),diag((2,2)),diag((1,1)))
        a,b,c = [Matrix(v) for v in bases]
        nodes = [Lattice(name,rows(v.T*Matrix(G)*v)) for name,v in zip('ABC',(a,b,c))]
        arrows = [LatticeMap(nodes[i],nodes[j],rows(Matrix(bases[j]).inv()*Matrix(bases[i])))
                  for i,j in ((0,1),(1,2),(0,2))]
        self.assertTrue(all(x.is_isometric_embedding for x in arrows))
        self.assertEqual(arrows[0].then(arrows[1]),arrows[2])
        diagram = TransformationDiagram(arrows)
        self.assertTrue(diagram.prove_paths(('A','B','C'),('A','C')).verify(diagram))
        x,y,z = [compare_local(G,bases[i],bases[j],2,(0,1,2))
                 for i,j in ((0,1),(1,2),(0,2))]
        self.assertEqual(tuple(u+v for u,v in zip(x.graded,y.graded)),z.graded)
        # Independent direct Schur determinant in a rational 3D chart.
        metric = Matrix([[3,1,1],[1,4,2],[1,2,5]])
        basis = Matrix([[F(1,2),1,0],[0,2,F(1,2)],[0,0,1]])
        q = compare_local(rows(metric),diag((1,1,1)),rows(basis),2,(0,1,3))
        for h,ds in ((metric,q.left_quotients),(basis.T*metric*basis,q.right_quotients)):
            schur = h[1:,1:] - h[1:,:1]*h[:1,:1].inv()*h[:1,1:]
            self.assertEqual(ds,(F(h[0,0]),F(schur.det())))

    def test_nondiagonal_intersection_sum_smith_and_enumeration(self):
        # All binary cyclic enlargements in one residue box, including zero.
        cases = []
        for vector in product(range(2),repeat=2):
            e = Enlargement.from_generators(Lattice('K',I),'A',2,[vector])
            cases.append(e.basis)
        for a,b in product(cases,repeat=2):
            c = compare_local(G,a,b,2,(0,1,2))
            # Independent residue box modulo Z^2, direct membership in A,B,K,J.
            codes = []
            for v in (a,b,c.intersection,c.union_sum):
                iv = Matrix(v).inv()
                codes.append({x for x in product(range(2),repeat=2)
                              if integral(iv*Matrix(x)/2)})
            x,y,k,j = codes
            self.assertEqual(k,x&y)
            self.assertEqual(j,{tuple((s+t)%2 for s,t in zip(v,w)) for v in x for w in y})
            self.assertEqual(c.left_indices[-1],len(x)//len(k))
            self.assertEqual(c.right_indices[-1],len(y)//len(k))
            for s in (1,2):
                for basis,index in ((a,c.left_indices[s]),(b,c.right_indices[s])):
                    h = hermite_normal_form((2*Matrix(basis)).applyfunc(int))[:, :s][:s,:]/2
                    m = h.inv()*Matrix(c.intersection)[:s,:s]
                    self.assertTrue(integral(m))
                    snf = smith_normal_form(m.applyfunc(int),domain=ZZ)
                    self.assertEqual(abs(snf.det()),index)
            self.assertEqual(c.primary_stage_orders(),(c.left_indices,c.right_indices))

    def test_sum_defect_and_typed_square(self):
        c = compare_local(I,((2,0),(0,1)),((2,1),(0,1)),2,(0,1,2))
        self.assertEqual(c.cumulative,(0,0,0))
        self.assertEqual(c.sum_defects,(1,2,1))
        for stage in (1,2):
            d,t = c.diagram(stage)
            self.assertTrue(d.check_commutes(t))
            self.assertTrue(d.prove_paths(('K','L','J'),('K','M','J')).verify(d))
            o,term = d.O,d.C
            self.assertTrue(d.verify_rewrite(t,o*((term('K')*term('L','M'))+
                                                 (term('L','M')*term('J')))*o))
            wrong = d.maps['M','J']
            neg = LatticeMap(wrong.source,wrong.target,tuple(tuple(-a for a in row) for row in wrong.matrix))
            self.assertTrue(neg.is_isometric_embedding)
            bad = TransformationDiagram([e if key!=('M','J') else neg for key,e in d.maps.items()])
            self.assertFalse(bad.prove_paths(('K','L','J'),('K','M','J')).verify(bad))

    def test_canonical_controls(self):
        g = diag((1,4))
        for b,canonical,ranks in (((-1,-1),True,(0,1,2)),((1,0),False,(0,2)),((2,0),False,(0,1,2))):
            c = compare_exponents(g,2,(0,0),b,(0,1,2))
            self.assertTrue(c.inherited_flags()[0].canonical)
            self.assertEqual(c.inherited_flags()[1].canonical,canonical)
            self.assertEqual(tuple(len(s) for s in c.canonical_flags()[1]),ranks)
            if b==(2,0):
                self.assertEqual(c.canonical_flags()[1][1],((0,F(1)),))
        c = compare_exponents(I,2,(0,0),(1,0),(0,2))
        self.assertFalse(c.inherited_flags()[1].quotients[0].semistable)
        # Identical local degree at every inherited stage, different canonical flags.
        a = compare_local(I,I,diag((1,F(1,2))),2,(0,1,2))
        b = compare_local(I,I,((1,F(1,2)),(0,F(1,2))),2,(0,1,2))
        self.assertEqual(a.cumulative,b.cumulative)
        self.assertEqual(a.right_quotients,b.right_quotients)
        self.assertNotEqual(a.canonical_flags()[1],b.canonical_flags()[1])
        self.assertEqual(tuple(len(s) for s in a.canonical_flags()[1]),(0,1,2))
        self.assertEqual(tuple(len(s) for s in b.canonical_flags()[1]),(0,2))
        # Same canonical ranks, different directions and embedded glue.
        z = compare_local(I,I,diag((F(1,2),1)),2,(0,2))
        self.assertEqual(tuple(len(s) for s in z.canonical_flags()[1]),(0,1,2))
        self.assertNotEqual(a.canonical_flags()[1][1],z.canonical_flags()[1][1])
        self.assertEqual(a.cumulative[-1],z.cumulative[-1])

    def test_nonadapted_lines_and_earlier_examples(self):
        # e1 and e1+2e2 are individually primitive; their span index is two.
        s = section_sum(I,[(1,0)],[(1,2)])
        self.assertEqual(s.index,2)
        self.assertEqual(abs(smith_normal_form(Matrix([[1,1],[0,2]]),domain=ZZ).det()),2)
        for g,u,v in ((I,[(1,1)],[(1,-1)]),
                      (diag((2,2,3)),[(1,1,0),(0,0,1)],[(1,-1,0),(0,0,1)])):
            s = section_sum(g,u,v)
            e = Enlargement(s.inclusion)
            n = e.block.rank
            c = compare_local(e.block.gram,diag((1,)*n),e.basis,2,(0,n))
            self.assertEqual(c.cumulative,(0,1))
            self.assertEqual(c.grade_ratios,(F(2),))
            self.assertEqual(c.primary_stage_orders(),((1,1),(1,2)))
        # CCXVI shared axis first; horizontal half diagonal added later.
        g = diag((3,4,4))
        m = Lattice('M',g)
        e = Enlargement.from_generators(m,'L',2,[(0,1,1)])
        c = compare_local(g,diag((1,1,1)),e.basis,2,(0,1,3))
        self.assertEqual(c.cumulative,(0,0,1))
        self.assertEqual(c.right_indices,tuple(len(stage_glue(e,tuple(diag((1,1,1)))[:s])) for s in c.ranks))
        self.assertEqual(c.right_quotients,(3,4))

    def test_local_global_and_input_controls(self):
        c = compare_local(I,I,diag((F(2,3),F(3,2))),2,(0,1,2))
        self.assertFalse(c.one_prime)
        self.assertEqual(c.cumulative,(0,-1,0))
        self.assertEqual(c.ratios,(1,F(3,2),1))
        self.assertEqual(c.primary_stage_orders(),((1,2,2),(1,1,2)))
        for prime in (1,4,True,2.0):
            with self.assertRaises(ValueError):
                compare_local(I,I,I,prime,(0,2))
        for bad in (((1,0),(0,0)),((1.0,0),(0,1))):
            with self.assertRaises(ValueError):
                compare_local(I,I,bad,2,(0,2))
        with self.assertRaises(ValueError):
            compare_local(I,I,I,2,(0,1,1,2))


if __name__ == '__main__':
    unittest.main()
