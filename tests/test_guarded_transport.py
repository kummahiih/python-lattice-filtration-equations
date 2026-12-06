from dataclasses import replace
from fractions import Fraction as F
import unittest

from sympy import Matrix, kronecker_product

from lattice_filtration_equations.guarded_transport import (
    tensor_transport, exterior_transport, later_pair_rows, worked_example,
)
from lattice_filtration_equations.ordered_kernel import certify_ordered_kernel
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformation_egraph import TransformationEGraph
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class GuardedTransportTests(unittest.TestCase):
    def test_tensor_exact_and_independent_kronecker(self):
        c, _ = worked_example()
        self.assertTrue(c.verify())
        f = c.parameter
        self.assertEqual(Matrix(c.reference), kronecker_product(
            Matrix(c.composition.reference), Matrix(f.matrix)))
        self.assertEqual(Matrix(c.restricted.matrix), kronecker_product(
            Matrix(c.composition.restricted_map(c.entry).matrix), Matrix(f.matrix)))
        self.assertEqual(Matrix(c.replacement.source.gram), kronecker_product(
            Matrix(c.composition.replacement.source.gram), Matrix(f.source.gram)))
        self.assertNotEqual(c.reference, c.replacement.matrix)
        self.assertTrue(c.lifted_entry.is_isometric_embedding)
        a, b = c.restricted_expressions()
        self.assertTrue(prove_equal(a, b))
        g = TransformationEGraph()
        g.rewrite("restricted tensor", a, b)
        self.assertTrue(all(w.verify() for w in g.witnesses))

    def test_exterior_signed_minors_and_metric(self):
        _, c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.restricted.matrix, ((1,), (0,), (0,)))
        self.assertEqual(c.restricted.source.gram, ((1,),))
        self.assertEqual(c.restricted.target.gram, ((1, 0, 0), (0, 4, 0), (0, 0, 4)))
        self.assertEqual(c.replacement.matrix, ((1, 0, -1), (0, 1, 0), (0, 0, 1)))
        self.assertNotEqual(c.reference, c.replacement.matrix)
        self.assertTrue(c.restricted.is_isometric_embedding)
        a, b = c.restricted_expressions()
        self.assertTrue(prove_equal(a, b))

    def test_rational_reference_and_nonprimitive_entry(self):
        t, _ = worked_example()
        old = t.composition.steps[0]
        r = ((1, 0, F(1, 2)), (0, 1, 0), (0, 0, 1))
        c = certify_ordered_kernel(r, old.replacement, old.later)
        j = LatticeMap(c.inclusion.source, c.inclusion.target,
                       ((2, 0), (0, 1), (0, 0)))
        a = tensor_transport(c, j, t.parameter)
        b = exterior_transport(c, j, 2)
        self.assertTrue(a.verify())
        self.assertTrue(b.verify())
        self.assertEqual(b.restricted.matrix, ((2,), (0,), (0,)))
        self.assertTrue(any(x.denominator == 2 for row in a.reference for x in row))
        self.assertTrue(any(x.denominator == 2 for row in b.reference for x in row))

    def test_reject_bad_entry_grade_budget_and_tampering(self):
        t, e = worked_example()
        j = LatticeMap(t.entry.source, t.entry.target, ((1, 0), (0, 0), (0, 1)))
        with self.assertRaises(ValueError):
            tensor_transport(t.composition, j, t.parameter)
        with self.assertRaises(ValueError):
            exterior_transport(t.composition, j, 2)
        for k in (0, 3, True, 1.0):
            with self.assertRaises(ValueError):
                exterior_transport(t.composition, t.entry, k)
        with self.assertRaises(ValueError):
            tensor_transport(t.composition, t.entry, t.parameter, max_entries=35)
        with self.assertRaises(ValueError):
            exterior_transport(e.composition, e.entry, 2, max_entries=8)
        self.assertFalse(replace(t, reference=t.replacement.matrix).verify())
        self.assertFalse(replace(e, max_entries=1).verify())

    def test_transport_reference_is_exact_and_replayable(self):
        for certificate in worked_example():
            self.assertTrue(certificate.verify())
            for bad in (
                tuple(tuple(float(x) for x in row) for row in certificate.reference),
                tuple(tuple(bool(x) for x in row) for row in certificate.reference),
                [list(row) for row in certificate.reference],
                tuple(list(row) for row in certificate.reference),
                iter(certificate.reference),
            ):
                forged = replace(certificate, reference=bad)
                self.assertFalse(forged.verify())
                self.assertFalse(forged.verify())
                with self.assertRaises(ValueError):
                    forged.restricted_expressions()
            self.assertFalse(replace(
                certificate, composition=certificate.composition.steps[0]).verify())

    def test_empty_outer_matrices_rejected(self):
        for outer in (((),), (((),),)):
            with self.assertRaises(ValueError):
                later_pair_rows(outer, ((((1,),),),), (0, 0))

    def test_lexicographic_all_later_components(self):
        outer = (((1, 0, 0, 0), (0, 1, 0, 0)),
                 ((0, 0, 1, 0), (0, 0, 0, 1)))
        inner = ((((1, 0),), ((0, 1),)),)*2
        rows = later_pair_rows(outer, inner, (0, 0))
        self.assertEqual(rows, ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)))
        self.assertEqual(Matrix(rows).nullspace(), [Matrix([1, 0, 0, 0])])
        v = Matrix([1, 0, 0, 5])
        self.assertEqual(Matrix(rows[:-1])*v, Matrix([0, 0]))
        self.assertNotEqual(Matrix(rows)*v, Matrix([0, 0, 0]))
        self.assertEqual(later_pair_rows(outer, inner, (1, 1)), ())
        with self.assertRaises(ValueError):
            later_pair_rows(outer, (inner[0], (((1, 0),),)), (0, 0))
        with self.assertRaises(ValueError):
            later_pair_rows(outer, inner, (2, 0))


if __name__ == "__main__":
    unittest.main()
