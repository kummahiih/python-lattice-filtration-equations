from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
import unittest

from sympy import Matrix

from lattice_filtration_equations.agreement_filtration import reversal_example
from lattice_filtration_equations.block_flag_control import (
    block_count_at_index, control_block_flag, controlled_block_agreement, worked_example,
)
from lattice_filtration_equations.complete_flag_control import (
    control_complete_flag, count_at_index,
)
from lattice_filtration_equations.coupled_examples import units
from lattice_filtration_equations.partial_flag_control import (
    control_partial_flag, partial_count_at_index,
)
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import Lattice, TransformationDiagram


def diagonals(n,m):
    if n==1:
        yield (m,)
    else:
        for d in range(1,m+1):
            if m%d==0:
                for rest in diagonals(n-1,m//d):
                    yield (d,)+rest


def direct_semistability(g):
    if g.rows==1:
        return True
    D = g.det()
    upper = isqrt(int(D))+1
    inv = g.inv()
    bounds = [isqrt(int(upper*inv[i,i])) for i in range(2)]
    for x in product(*(range(-r,r+1) for r in bounds)):
        if any(x):
            v = Matrix(x)
            if (v.T*g*v)[0]**2<D:
                return False
    return True


def exhaustive(lattice,basis,ranks,m):
    """Enumerate full HNFs and test their actual projected quotient metrics."""
    n = lattice.rank
    b = Matrix(basis)
    g = b*Matrix(lattice.gram)*b.T
    positions = [(i,j) for i in range(n) for j in range(i+1,n)]
    count = 0
    for diag in diagonals(n,m):
        for entries in product(*(range(diag[i]) for i,j in positions)):
            h = Matrix.diag(*diag)
            for (i,j),x in zip(positions,entries):
                h[i,j] = x
            gram = h.T*g*h
            dets = []
            widths = []
            for s,t in zip(ranks,ranks[1:]):
                q = gram[s:t,s:t]
                if s:
                    q -= gram[s:t,:s]*gram[:s,:s].inv()*gram[:s,s:t]
                if not direct_semistability(q):
                    break
                dets.append(q.det())
                widths.append(t-s)
            else:
                if all(a**s<b**r for a,b,r,s in zip(dets,dets[1:],widths,widths[1:])):
                    count += 1
    return count


class BlockFlagTests(unittest.TestCase):
    def test_mixed_example(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.block_indices,(1,4,3))
        self.assertEqual(c.block_counts,(1,1,1))
        self.assertEqual((c.index,c.minimum_count),(12,4))
        self.assertEqual(tuple(q.det_squared for q in c.flag.quotients),(4,64,9))
        for m in range(1,13):
            self.assertEqual(block_count_at_index(c.lattice,c.basis,c.ranks,m),
                             4 if m==12 else 0)
        self.assertEqual(exhaustive(c.lattice,c.basis,c.ranks,12),4)
        with self.assertRaises(ValueError):
            control_block_flag(c.lattice,c.basis,c.ranks,max_index=11)
        with self.assertRaises(ValueError):
            control_block_flag(c.lattice,c.basis,c.ranks,max_candidates=1)
        self.assertFalse(replace(c,block_counts=(1,2,1)).verify())

    def test_duality_not_same_sublattice_problem(self):
        l = Lattice("primal",((4,0,0),(0,1,0),(0,0,4)))
        c = control_block_flag(l,units(3),(0,1,3))
        d = control_block_flag(l.dual(),tuple(reversed(units(3))),(0,2,3))
        self.assertEqual(c.index,4)
        self.assertEqual(d.block_indices,(2,3))
        self.assertEqual((d.index,d.minimum_count),(6,4))
        for m in range(1,9):
            self.assertEqual(block_count_at_index(d.lattice,d.basis,d.ranks,m),
                             exhaustive(d.lattice,d.basis,d.ranks,m))
        j,f = c.dual_certificate()
        self.assertEqual(j.source,l.dual())
        self.assertEqual(j.target,c.inclusion.source.dual())
        self.assertTrue(j.is_isometric_embedding and f.canonical)
        self.assertEqual(f.ranks,(0,2,3))
        self.assertEqual(tuple(q.det_squared for q in f.quotients),
                         tuple(1/q.det_squared for q in reversed(c.flag.quotients)))

    def test_two_plane_blocks(self):
        l = Lattice("two-planes",((1,0,0,0),(0,4,0,0),(0,0,1,0),(0,0,0,4)))
        c = control_block_flag(l,units(4),(0,2,4))
        self.assertEqual(c.block_indices,(2,4))
        self.assertEqual(c.block_counts,(2,1))
        self.assertEqual((c.index,c.minimum_count),(8,8))
        for m in (1,2,3,4,8):
            self.assertEqual(block_count_at_index(l,c.basis,c.ranks,m),
                             exhaustive(l,c.basis,c.ranks,m))

    def test_fixed_block_cross_residue_metric_independence(self):
        # Nonorthogonal ambient metric with nontrivial diagonal HNF blocks.
        # Off-block residues change the actual sublattice, not its projected
        # quotient metrics. There are det(H1)**width(H2) different lifts.
        from lattice_filtration_equations.level_geometry import LevelStructure
        from lattice_filtration_equations.advanced_examples import projected_gram
        g = Matrix(((4,1,1,0),(1,3,1,1),(1,1,5,1),(0,1,1,4)))/7
        native = lambda a: tuple(tuple(F(int(v.p),int(v.q)) for v in row)
                                 for row in a.tolist())
        l = Lattice("skew-rational",native(g))
        a, b = Matrix(((2,1),(0,3))), Matrix(((2,1),(0,1)))
        expected_first = a.T*g[:2,:2]*a
        expected_second = b.T*(g[2:,2:]-g[2:,:2]*g[:2,:2].inv()*g[:2,2:])*b
        kernels = set()
        for x,y,z,w in product(range(2),range(2),range(3),range(3)):
            h = a.row_join(Matrix(((x,y),(z,w)))).col_join(
                Matrix.zeros(2,2).row_join(b))
            rows = tuple(tuple(int(v) for v in row) for row in h.tolist())
            q = LevelStructure(l,rows)
            self.assertEqual(q.kernel,rows)
            self.assertEqual(q.order,12)
            kernels.add(q.kernel)
            restricted = h.T*g*h
            self.assertEqual(restricted[:2,:2],expected_first)
            self.assertEqual(projected_gram(native(restricted),2),native(expected_second))
        self.assertEqual(len(kernels),int(a.det())**b.cols)

    def test_fixed_index_suffix_state_reuse(self):
        # Every index-12 HNF realizes this complete flag: the ratio of
        # successive squared lengths exceeds the square of the index.
        # Distinct ordered factorizations share suffixes. The old
        # uncached traversal consumed 428 ticks; the shared-state
        # recurrence needs only 121, including the block option cache.
        n,m = 6,12
        g = tuple(tuple(145**i if i==j else 0 for j in range(n))
                  for i in range(n))
        l = Lattice("separated",g)
        expected = ((2**(n+1)-1)*(2**n-1)//3)*((3**n-1)//2)
        b,r = units(n),tuple(range(n+1))
        self.assertEqual(block_count_at_index(l,b,r,m,max_candidates=150),
                         expected)
        self.assertEqual(count_at_index(l,b,m),expected)
        from lattice_filtration_equations.general_flag_control import general_count_at_index
        self.assertEqual(general_count_at_index(l,b,r,m,max_candidates=150),
                         expected)
        with self.assertRaisesRegex(ValueError,"budget"):
            block_count_at_index(l,b,r,m,max_candidates=120)

    def test_previous_specializations(self):
        l = Lattice("oblique",((4,2,0),(2,2,1),(0,1,2)))
        b = units(3)
        f = control_complete_flag(l,b)
        c = control_block_flag(l,b,(0,1,2,3))
        self.assertEqual(c.block_indices,f.diagonal)
        self.assertEqual((c.index,c.minimum_count),(f.index,f.minimum_count))
        for m in range(1,13):
            self.assertEqual(block_count_at_index(l,b,c.ranks,m),count_at_index(l,b,m))
        p = control_partial_flag(l,b)
        t = control_block_flag(l,b,(0,1,3))
        self.assertEqual((t.index,t.minimum_count),(p.index,p.minimum_count))
        for m in range(1,8):
            self.assertEqual(block_count_at_index(l,b,t.ranks,m),partial_count_at_index(l,b,m))

    def test_adapted_chart_invariance(self):
        l = Lattice("rational",((F(4,7),F(2,7),0),(F(2,7),F(2,7),0),(0,0,F(4,7))))
        b = ((-1,0,0),(3,1,0),(2,2,-1))
        c = control_block_flag(l,b,(0,1,3))
        self.assertEqual((c.index,c.minimum_count),(4,1))
        self.assertTrue(c.verify())
        for m in range(1,8):
            self.assertEqual(block_count_at_index(l,b,c.ranks,m),
                             exhaustive(l,b,c.ranks,m))
        with self.assertRaises(ValueError):
            control_block_flag(l,b,(0,3))
        with self.assertRaises(ValueError):
            block_count_at_index(l,b,c.ranks,4,max_candidates=1)
        self.assertFalse(replace(c,ranks=(0,True,3)).verify())
        # The valid HNF in this adapted chart is already ((4,0),(0,1)).
        # Change its shear to a different residue, not the same witness.
        self.assertEqual(c.block_hnfs, (((1,),),((4,0),(0,1))))
        self.assertFalse(replace(c,block_hnfs=(((1,),),((4,1),(0,1)))).verify())

    def test_admissible_index_gaps_and_global_cap(self):
        # The plane diag(1,4) has semistable restrictions at index 2
        # and 4, but not 3. A monotone binary search on semistability
        # itself would be invalid.
        from lattice_filtration_equations.partial_flag_control import semistable_count
        plane = Lattice("gap-plane",((1,0),(0,4)))
        self.assertEqual(tuple(semistable_count(plane,m) for m in (2,3,4)),
                         (2,0,1))
        l = Lattice("gap-flag",((4,0,0),(0,1,0),(0,0,4)))
        b,r = units(3),(0,1,3)
        c = control_block_flag(l,b,r,max_index=4)
        self.assertEqual(c.block_indices,(1,4))
        self.assertTrue(c.verify())
        for m in range(1,5):
            self.assertEqual(block_count_at_index(l,b,r,m),
                             exhaustive(l,b,r,m))
        with self.assertRaisesRegex(ValueError,"No feasible"):
            control_block_flag(l,b,r,max_index=3)

    def test_single_block_and_restricted_map(self):
        l = Lattice("plane",((1,0),(0,4)))
        c = control_block_flag(l,units(2),(0,2))
        self.assertEqual((c.index,c.minimum_count),(2,2))
        d = reversal_example((4,1,4,1,9),(0,0,0,0,1))
        b = tuple(d.kernel.coordinates(v) for v in units(5)[:4])
        c,a = controlled_block_agreement(d,b,(0,1,3,4))
        self.assertTrue(c.verify() and a.verify())
        self.assertEqual(a.indices,(12,12,12))
        entry = a.kernel_inclusion.then(d.inclusion)
        self.assertTrue(prove_equal(*d.composition.restricted_expressions(entry)))
        diag = TransformationDiagram((entry,d.composition.replacement,a.restricted_kernel))
        C,I = diag.C,diag.I
        x,y,z = entry.source.name,entry.target.name,a.restricted_kernel.target.name
        self.assertTrue(diag.verify_rewrite(C(x)*C(y)*C(z)+C(x)*C(z),
                                           C(x)*(C(y)+I)*C(z)))


if __name__ == "__main__":
    unittest.main()
