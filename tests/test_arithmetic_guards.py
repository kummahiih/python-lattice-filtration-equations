from dataclasses import replace
from fractions import Fraction as F
import unittest

from sympy import Matrix

from lattice_filtration_equations.arithmetic_filtration import arithmetic_filtration
from lattice_filtration_equations.arithmetic_guards import (
    intersect_arithmetic_guard, worked_example,
)
from lattice_filtration_equations.ordered_kernel import certify_ordered_kernel
from lattice_filtration_equations.rational_twists import FiniteRationalTwists, RationalTwist
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformation_egraph import TransformationEGraph
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, TransformationDiagram, change_basis, identity_matrix, matmul,
)


class ArithmeticGuardTests(unittest.TestCase):
    def test_entire_chain_indices_and_metrics(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.arithmetic.indices, (1, 2, 4, 20))
        self.assertEqual(c.indices, (1, 1, 2, 10))
        self.assertEqual(c.step_indices, (1, 2, 5))
        self.assertEqual(tuple(s.level.kernel for s in c.stages),
                         (((1,),), ((1,),), ((2,),), ((10,),)))
        self.assertEqual(tuple(s.stage_inclusion.source.det_squared for s in c.stages),
                         (1, 1, 4, 100))
        self.assertEqual(c.stages[-1].ledger.valuations, ((2, 1), (5, 1)))
        self.assertFalse(c.coordinate_map.is_isometric_embedding)
        for stage, original in zip(c.stages, c.arithmetic.stages):
            self.assertTrue(stage.ambient_entry.is_isometric_embedding)
            self.assertEqual(stage.arithmetic_lift.then(original.deformation.inclusion),
                             stage.ambient_entry.then(c.coordinate_map))
            self.assertEqual(stage.restricted, stage.ambient_entry.then(c.guard.replacement))

    def test_independent_membership_and_exact_reference(self):
        c = worked_example()
        j = Matrix(c.guard.inclusion.matrix)
        u = Matrix(c.coordinate_map.matrix)
        for stage, original in zip(c.stages, c.arithmetic.stages):
            for x in range(-40, 41):
                v = tuple(int(y) for y in u*j*Matrix([x]))
                direct = all(c.arithmetic.model.integral_at(v, p, names)
                             for p, names in original.deformation.schedule)
                self.assertEqual(stage.level.label((x,)) == (0,), direct)
                if direct:
                    ambient = j*Matrix([x])
                    self.assertEqual(Matrix(c.guard.reference)*ambient,
                                     Matrix(c.guard.replacement.matrix)*ambient)
        self.assertEqual(c.stages[-1].restricted.matrix, ((10,), (0,)))
        self.assertNotEqual(c.guard.reference, c.guard.replacement.matrix)

    def test_transport_chart_and_stale_coefficients(self):
        c = worked_example()
        u = change_basis(c.guard.inclusion.target, ((1, 0), (1, 1)), "oblique")
        g = certify_ordered_kernel(matmul(c.guard.reference, u.matrix),
                                   u.then(c.guard.replacement), u.then(c.guard.later))
        transported = intersect_arithmetic_guard(g, c.arithmetic, u.then(c.coordinate_map))
        self.assertTrue(transported.verify())
        self.assertEqual(transported.indices, c.indices)
        for old, new in zip(c.stages, transported.stages):
            self.assertEqual(new.ambient_entry.then(u), old.ambient_entry)
            self.assertEqual(new.restricted, old.restricted)
        stale = LatticeMap(u.source, c.coordinate_map.target, identity_matrix(2))
        other = intersect_arithmetic_guard(g, c.arithmetic, stale)
        self.assertEqual(other.indices, (1, 2, 2, 10))
        self.assertFalse(replace(transported, coordinate_map=stale).verify())

    def test_local_schedule_not_global_integrality(self):
        c = worked_example()
        g = identity_matrix(2)
        model = FiniteRationalTwists((
            RationalTwist(Lattice("I", g), g),
            RationalTwist(Lattice("Y3", g), ((1, 0), (F(1, 3), 1))),
        ))
        a = arithmetic_filtration(model, ((2, "Y3"),))
        b = intersect_arithmetic_guard(c.guard, a, c.coordinate_map)
        self.assertEqual(b.indices, (1, 1))
        self.assertTrue(model.integral_at((1, 0), 2, ("I", "Y3")))
        self.assertFalse(model.integral_at((1, 0), 3, ("I", "Y3")))
        a = arithmetic_filtration(model, ((2, "Y3"), (3, "Y3")))
        b = intersect_arithmetic_guard(c.guard, a, c.coordinate_map)
        self.assertEqual(b.indices, (1, 1, 3))
        self.assertTrue(b.verify())

    def test_norm_and_symbolic_category_certificates(self):
        c = worked_example()
        result = c.norm_certificate(1, minimum_index=10)
        self.assertTrue(result.verify())
        self.assertEqual((result.saturation_index, result.image_det_squared,
                          result.saturation_det_squared), (10, 100, 1))
        with self.assertRaises(ValueError):
            c.norm_certificate(1, minimum_index=11)
        with self.assertRaises(ValueError):
            c.norm_certificate(F(1, 2), minimum_index=10)
        a, b = c.restricted_expressions()
        self.assertTrue(prove_equal(a, b))
        graph = TransformationEGraph()
        graph.rewrite("arithmetic restricted equality", a, b)
        self.assertTrue(all(w.verify() for w in graph.witnesses))
        s = c.stages[-1]
        d = TransformationDiagram((s.stage_inclusion, c.guard.inclusion,
                                   c.guard.replacement, s.restricted))
        self.assertTrue(d.prove_paths(("AS3", "S", "L", "T"), ("AS3", "T")).verify())

    def test_nested_arithmetic_witnesses_are_exact(self):
        c = worked_example()
        s = c.stages[-1]

        def forged(stage):
            return replace(c, stages=c.stages[:-1] + (stage,))

        m, row = s.conditions[0]
        bad = replace(s, conditions=((float(m), row),) + s.conditions[1:])
        self.assertFalse(forged(bad).verify())
        bad = replace(s, ledger=replace(s.ledger, value=float(s.ledger.value)))
        self.assertFalse(forged(bad).verify())
        p, checked = s.local_witnesses[0]
        name, w = checked[0]
        badw = replace(w, corrected=tuple(
            tuple(float(x) for x in row) for row in w.corrected))
        self.assertFalse(badw.verify())
        bad = replace(s, local_witnesses=(
            (p, ((name, badw),) + checked[1:]),) + s.local_witnesses[1:])
        self.assertFalse(forged(bad).verify())
        with self.assertRaises(ValueError):
            forged(bad).norm_certificate(1)
        self.assertTrue(c.verify())

    def test_reject_invalid_types_nonunimodular_and_tampering(self):
        c = worked_example()
        wrong = LatticeMap(c.coordinate_map.source, c.coordinate_map.target,
                           ((2, 0), (0, 1)))
        with self.assertRaises(ValueError):
            intersect_arithmetic_guard(c.guard, c.arithmetic, wrong)
        wrong = LatticeMap(c.coordinate_map.source, Lattice("other", identity_matrix(2)),
                           identity_matrix(2))
        with self.assertRaises(ValueError):
            intersect_arithmetic_guard(c.guard, c.arithmetic, wrong)
        with self.assertRaises(ValueError):
            intersect_arithmetic_guard(replace(c.guard, reference=((0, 0), (0, 0))),
                                       c.arithmetic, c.coordinate_map)
        with self.assertRaises(ValueError):
            intersect_arithmetic_guard(c.guard, replace(c.arithmetic, steps=()),
                                       c.coordinate_map)
        self.assertFalse(replace(c, stages=c.stages[:-1]).verify())
        self.assertFalse(replace(c, steps=c.steps[::-1]).verify())
        self.assertFalse(replace(c, stages=c.stages[:-1]+(
            replace(c.stages[-1], ledger=c.stages[0].ledger),)).verify())
        with self.assertRaises(ValueError):
            replace(c, stages=c.stages[:-1]).norm_certificate(1)


if __name__ == "__main__":
    unittest.main()
