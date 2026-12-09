from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

from sympy import Matrix

from lattice_filtration_equations.agreement_filtration import reversal_example
from lattice_filtration_equations.block_flag_control import (
    control_block_flag, block_count_at_index,
)
from lattice_filtration_equations.coupled_examples import units
from lattice_filtration_equations.general_flag_control import (
    certify_general_flag, control_general_flag, controlled_general_agreement,
    general_count_at_index, worked_example, _hnfs,
)
from lattice_filtration_equations.stability_certificates import middle_rank_example
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import Lattice, TransformationDiagram


def direct_small_rank_semistability(g):
    """Independent rank <=3 test: lines and, in rank 3, dual lines.

    For rank 3, primitive rank-two annihilator lines in the dual
    account for all planes, by the reciprocal covolume identity.
    Check a complete strict-violation box using independent rational
    inverse matrix entries, without compound matrices or wedge kernels.
    """
    n = g.rows
    if n == 1:
        return True
    assert n in (2,3)
    for a in ((g,g.inv()) if n==3 else (g,)):
        D,inv = a.det(),a.inv()
        bounds = []
        for i in range(n):
            radius = 0
            while (radius+1)**(2*n) <= D*inv[i,i]**n:
                radius += 1
            bounds.append(radius)
        for w in product(*(range(-r,r+1) for r in bounds)):
            if not any(w):
                continue
            q = sum(w[i]*a[i,j]*w[j] for i in range(n) for j in range(n))
            if q**n<D:
                return False
    return True


def exhaustive(lattice,basis,ranks,m):
    """Enumerate full HNFs separately and project actual restricted Grams."""
    n = lattice.rank
    b = Matrix(basis)
    g = b*Matrix(lattice.gram)*b.T
    count = 0
    for ds in product(range(1,m+1),repeat=n):
        if prod(ds)!=m:
            continue
        pos = [(i,j) for i in range(n) for j in range(i+1,n)]
        for xs in product(*(range(ds[i]) for i,j in pos)):
            h = Matrix.diag(*ds)
            for (i,j),x in zip(pos,xs):
                h[i,j] = x
            a = h.T*g*h
            dets,widths = [],[]
            for s,t in zip(ranks,ranks[1:]):
                q = a[s:t,s:t]
                if s:
                    q -= a[s:t,:s]*a[:s,:s].inv()*a[:s,s:t]
                if not direct_small_rank_semistability(q):
                    break
                widths.append(t-s)
                dets.append(q.det())
            else:
                if all(x**v<y**u for x,y,u,v in zip(dets,dets[1:],widths,widths[1:])):
                    count += 1
    return count


class GeneralFlagTests(unittest.TestCase):
    def test_hnf_enumeration_distinct_and_complete_small_indices(self):
        # Prime index p: (p**n-1)/(p-1) kernels of nonzero linear
        # forms modulo p, up to scalar. Coprime indices multiply.
        # Index p**2: Gaussian binomial coefficient [n+1 choose 2]_p.
        from lattice_filtration_equations.level_geometry import LevelStructure
        for n in range(1,5):
            l = Lattice("standard",units(n))
            prime2,prime3 = 2**n-1,(3**n-1)//2
            counts = {1:1,2:prime2,3:prime3,
                      4:(2**(n+1)-1)*(2**n-1)//3,6:prime2*prime3}
            for m,expected in counts.items():
                with self.subTest(rank=n,index=m):
                    hnfs = tuple(_hnfs(n,m))
                    self.assertEqual(len(hnfs),expected)
                    self.assertEqual(len(set(hnfs)),expected)
                    for h in hnfs:
                        self.assertEqual(prod(h[i][i] for i in range(n)),m)
                        self.assertTrue(all(h[i][j]==0 for i in range(n)
                                            for j in range(i)))
                        self.assertTrue(all(0<=h[i][j]<h[i][i]
                                            for i in range(n) for j in range(i+1,n)))
                    # Check actual normalization, not merely tuple distinctness.
                    if n<=3:
                        for h in hnfs:
                            level = LevelStructure(l,h)
                            self.assertEqual(level.kernel,h)
                            self.assertEqual(len(set(level.representatives())),m)
                            a = Matrix(h)
                            if n>1:
                                # Change generators by an integral invertible
                                # column shear, preserving the actual subgroup.
                                a[:,1] = a[:,1]-101*a[:,0]
                            self.assertEqual(LevelStructure(l,tuple(
                                tuple(int(x) for x in row) for row in a.tolist())),level)

    def test_higher_rank_counts(self):
        l = Lattice("plane-and-line",((1,0,0),(0,1,0),(0,0,2)))
        for m,expected in enumerate((0,2,0,1),1):
            self.assertEqual(general_count_at_index(l,units(3),(0,3),m),expected)
            self.assertEqual(exhaustive(l,units(3),(0,3),m),expected)
        c = control_general_flag(l,units(3),(0,3))
        self.assertTrue(c.verify())
        self.assertEqual((c.index,c.minimum_count),(2,2))
        self.assertEqual(len(tuple(_hnfs(3,2))),7)

    def test_global_mixed_optimum(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.block_indices,(2,2))
        self.assertEqual(c.block_counts,(2,1))
        self.assertEqual((c.index,c.minimum_count),(4,4))
        self.assertEqual(tuple(q.det_squared for q in c.flag.quotients),(8,4))
        for m in range(1,5):
            expected = 4 if m==4 else 0
            self.assertEqual(general_count_at_index(c.lattice,c.basis,c.ranks,m),expected)
            self.assertEqual(exhaustive(c.lattice,c.basis,c.ranks,m),expected)
        j,f = c.dual_certificate()
        self.assertTrue(f.verify() and j.is_isometric_embedding)
        self.assertEqual(f.ranks,(0,1,4))
        self.assertEqual(tuple(q.det_squared for q in f.quotients),(F(1,4),F(1,8)))

    def test_general_flag_actual_geometry_and_tampering(self):
        c = worked_example()
        self.assertFalse(replace(c,block_counts=(1,1)).verify())
        self.assertFalse(replace(c,block_indices=(True,2)).verify())
        self.assertFalse(replace(c.flag,quotients=(replace(c.flag.quotients[0],
                                     semistable=1),c.flag.quotients[1])).verify())
        l = middle_rank_example()
        self.assertEqual(general_count_at_index(l,units(4),(0,4),1),0)
        with self.assertRaises(ValueError):
            certify_general_flag(l,units(4),(0,4))
        with self.assertRaises(ValueError):
            control_general_flag(l,units(4),(0,4),max_index=1)
        with self.assertRaises(ValueError):
            control_general_flag(c.lattice,c.basis,c.ranks,max_candidates=1)
        with self.assertRaises(ValueError):
            general_count_at_index(c.lattice,c.basis,c.ranks,4,max_entries=1)
        self.assertFalse(c.verify(max_candidates=1))

    def test_adapted_chart_and_earlier_api(self):
        c = worked_example()
        b = ((1,1,0,0),(0,1,0,0),(0,0,-1,0),(1,0,1,1))
        other = control_general_flag(c.lattice,b,c.ranks)
        self.assertTrue(other.verify())
        self.assertEqual((other.index,other.minimum_count),(4,4))
        l = Lattice("low-width",((4,2,0),(2,2,0),(0,0,4)))
        old = control_block_flag(l,units(3),(0,1,3))
        new = control_general_flag(l,units(3),(0,1,3))
        self.assertEqual((old.index,old.minimum_count),(new.index,new.minimum_count))
        for m in range(1,7):
            self.assertEqual(block_count_at_index(l,units(3),(0,1,3),m),
                             general_count_at_index(l,units(3),(0,1,3),m))

    def test_guarded_map(self):
        d = reversal_example((1,1,2,1,9),(0,0,0,0,1))
        b = tuple(d.kernel.coordinates(v) for v in units(5)[:4])
        c,a = controlled_general_agreement(d,b,(0,3,4))
        self.assertTrue(c.verify() and a.verify())
        self.assertEqual(a.indices,(4,4,4))
        entry = a.kernel_inclusion.then(d.inclusion)
        self.assertTrue(prove_equal(*d.composition.restricted_expressions(entry)))
        diag = TransformationDiagram((entry,d.composition.replacement,a.restricted_kernel))
        C,I = diag.C,diag.I
        x,y,z = entry.source.name,entry.target.name,a.restricted_kernel.target.name
        self.assertTrue(diag.verify_rewrite(C(x)*C(y)*C(z)+C(x)*C(z),
                                           C(x)*(C(y)+I)*C(z)))


if __name__=="__main__":
    unittest.main()
