from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from sympy import Matrix

from lattice_filtration_equations.arithmetic_agreement import congruence_kernel
from lattice_filtration_equations.determinant_transfer import trace_data
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.joint_projectors import joint_splitting
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, identity_matrix, map_sum,
)


SWAP = ((0, 1), (1, 0))
SIGN = ((1, 0), (0, -1))
LABELS = ((1,), (-1,))
Z2 = Lattice("Z2", identity_matrix(2))


class JointProjectors(TestCase):
    def test_equal_traces_distinct_integral_splittings(self):
        self.assertEqual(trace_data(SWAP), trace_data(SIGN))
        x = joint_splitting((SWAP,), LABELS)
        y = joint_splitting((SIGN,), LABELS)
        self.assertEqual((x.smith, y.smith), ((1, 2), (1, 1)))
        self.assertTrue(x.verifies((SWAP,), LABELS))
        self.assertFalse(x.verifies((SIGN,), LABELS))
        for i, j in product(range(-4, 5), repeat=2):
            self.assertEqual(x.contains((i, j)), (i-j) % 2 == 0)
            self.assertTrue(y.contains((i, j)))
        self.assertEqual(x.blocks[0].projection, ((F(1, 2),)*2,)*2)
        self.assertEqual(x.blocks[1].projection, ((F(1, 2), F(-1, 2)),
                                                  (F(-1, 2), F(1, 2))))

    def test_restricted_integral_arrows(self):
        x = joint_splitting((SWAP,), LABELS)
        with self.assertRaises(ValueError):
            LatticeMap(Z2, Z2, x.blocks[0].projection)
        j = x.inclusion(Z2)
        self.assertTrue(j.is_isometric_embedding)
        self.assertFalse(j.is_isometric_isomorphism)
        self.assertEqual(map_sum(*x.restricted_projections(Z2)), j)
        self.assertEqual(j.source.det_squared, x.index**2)

    def test_metric_changes_the_flag(self):
        x = joint_splitting((SWAP,), LABELS)
        for metric, ranks in ((Z2, (0, 2)), (Lattice("weighted", ((1, 0), (0, 9))), (0, 1, 2))):
            stages = rational_filtration(x.inclusion(metric).source.gram)
            self.assertEqual(tuple(s.rank for s in stages), ranks)
        self.assertEqual(stages[1].det_squared, 4)

    def test_joint_labels_and_missing_blocks(self):
        d, e = ((1, 0), (0, 4)), ((4, 0), (0, 1))
        labels = tuple(product((1, 4), repeat=2))
        self.assertEqual(trace_data(d), trace_data(e))
        for ops, multiplicities in (((d, d), (1, 0, 0, 1)), ((d, e), (0, 1, 1, 0))):
            x = joint_splitting(ops, labels)
            self.assertEqual(tuple(b.multiplicity for b in x.blocks), multiplicities)
            self.assertEqual(x.smith, (1, 1))
            for b in x.blocks:
                if not b.multiplicity:
                    self.assertEqual(b.basis, ((), ()))
                    self.assertTrue(Matrix(b.projection).is_zero_matrix)
            self.assertEqual(map_sum(*x.restricted_projections(Z2)), x.inclusion(Z2))

    def test_oblique_actions_against_congruences(self):
        # Distinct rational labels. The + eigendirection is (1,0) and
        # the other is (-a,b) up to a common factor. Test b | a*y.
        for a, b in product(range(-3, 4), range(1, 7)):
            op = ((F(1, 2), F(3*a, 2*b)), (0, -1))
            x = joint_splitting((op,), ((-1,), (F(1, 2),)))
            k = congruence_kernel(Z2, ((b, (0, a)),) if b > 1 else ())
            self.assertEqual(x.index, k.index)
            self.assertTrue(all(x.contains(c) for c in zip(*k.level.kernel)))
            p = Matrix(x.blocks[1].projection)
            self.assertEqual(p, Matrix([[1, F(a, b)], [0, 0]]))
            self.assertEqual(p*p, p)
            for y in range(-4, 5):
                self.assertEqual(x.contains((1, y)), (a*y) % b == 0)

    def test_repeated_joint_labels_and_gluing(self):
        t = ((0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0))
        x = joint_splitting((t,), LABELS)
        self.assertEqual(tuple(b.multiplicity for b in x.blocks), (2, 2))
        self.assertEqual((x.index, x.exponent), (4, 2))
        self.assertEqual(x.smith, (1, 1, 2, 2))

    def test_change_of_integral_basis_and_order(self):
        u = Matrix([[2, 1], [1, 1]])
        op = (u*Matrix(SWAP)*u.inv()).tolist()
        op = tuple(tuple(map(int, row)) for row in op)
        x = joint_splitting((op,), tuple(reversed(LABELS)))
        self.assertEqual(x.smith, (1, 2))
        self.assertEqual(Matrix(x.blocks[1].projection),
                         u*(Matrix.eye(2)+Matrix(SWAP))*u.inv()/2)

    def test_scalar_and_absent_label(self):
        x = joint_splitting((((2,),),), ((3,), (2,)))
        self.assertEqual(x.smith, (1,))
        self.assertEqual(tuple(b.multiplicity for b in x.blocks), (0, 1))
        self.assertEqual(joint_splitting((identity_matrix(3),), ((1,),)).smith, (1, 1, 1))

    def test_reject_incomplete_nonsplit_defective_noncommuting(self):
        for ops, labels in (((SWAP,), ((1,),)), ((((0, -1), (1, 0)),), LABELS),
                            ((((1, 1), (0, 1)),), ((1,),)),
                            ((SWAP, SIGN), tuple(product((1, -1), repeat=2)))):
            with self.assertRaisesRegex(ValueError, "do not span"):
                joint_splitting(ops, labels)

    def test_reject_invalid_inputs(self):
        for ops, labels in (((), ()), (((),), LABELS), ((SWAP,), ()),
                            ((SWAP,), ((1,), (F(1),))), ((SWAP,), ((1, 0),)),
                            ((SWAP,), ((1.0,), (-1,))), ((SWAP,), ((True,), (-1,))),
                            ((SWAP, ((0,),)), ((1, 1),)), ((((True,),),), ((1,),))):
            with self.assertRaises(ValueError):
                joint_splitting(ops, labels)
        x = joint_splitting((SWAP,), LABELS)
        for v in ((True, 1), (1, 0.0), (1,)):
            with self.assertRaises(ValueError):
                x.contains(v)
        with self.assertRaises(ValueError):
            x.inclusion(Lattice("line", ((1,),)))

    def test_strict_replay(self):
        x = joint_splitting((SWAP,), LABELS)
        b, c = x.blocks
        for bad in (replace(x, smith=(1, 1)), replace(x, smith=(True, 2)),
                    replace(x, blocks=(replace(b, label=(1.0,)), c)),
                    replace(x, blocks=(replace(b, projection=c.projection), c))):
            self.assertFalse(bad.verifies((SWAP,), LABELS))
        self.assertFalse(x.verifies((SWAP,), ()))
