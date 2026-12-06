from dataclasses import replace
from fractions import Fraction as F
import unittest

from sympy import Matrix

from lattice_filtration_equations.ordered_kernel import (
    canonical_stage_inclusion, certify_ordered_kernel, worked_example,
)
from lattice_filtration_equations.symbolic_maps import atom, prove_equal
from lattice_filtration_equations.transformation_egraph import TransformationEGraph
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, TransformationDiagram, change_basis, matmul,
)


class OrderedKernelTests(unittest.TestCase):
    def test_exact_canonical_kernel_and_restricted_map(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.inclusion.matrix, ((1,), (0,)))
        self.assertEqual(c.inclusion.source.gram, ((1,),))
        self.assertNotEqual(c.reference, c.replacement.matrix)
        self.assertEqual(c.restricted_map(), c.inclusion.then(c.replacement))
        self.assertTrue(c.restricted_map().is_isometric_embedding)
        # Independent exact nullspace and direct point evaluations.
        self.assertEqual(Matrix(c.later.matrix).nullspace(), [Matrix([1, 0])])
        for x in range(-4, 5):
            for y in range(-4, 5):
                v = Matrix([x, y])
                equal = Matrix(c.reference)*v == Matrix(c.replacement.matrix)*v
                self.assertEqual(equal, y == 0)

    def test_rational_reference_integral_only_on_stage(self):
        c = worked_example()
        e = LatticeMap(c.replacement.source, c.replacement.target,
                       ((1, 0), (0, 1)))
        r = ((1, F(1, 2)), (0, 1))
        with self.assertRaises(ValueError):
            LatticeMap(e.source, e.target, r)
        a = certify_ordered_kernel(r, e, c.later)
        self.assertTrue(a.verify())
        self.assertEqual(a.restricted_map(), c.restricted_map())
        self.assertFalse(replace(a, reference=((1.0, F(1, 2)), (0, 1))).verify())

    def test_actual_tied_group_and_whole_kernel_in_rank_four(self):
        l = Lattice("L4", ((4, 0, 0, 0), (0, 1, 0, 0),
                           (0, 0, 1, 0), (0, 0, 0, 9)))
        e = LatticeMap.identity(l)
        b = LatticeMap(l, Lattice("B2", ((4, 0), (0, 9))),
                       ((1, 0, 0, 0), (0, 0, 0, 1)))
        r = ((2, 0, 0, 1), (0, 1, 0, 0),
             (0, 0, 1, 0), (0, 0, 0, 3))
        c = certify_ordered_kernel(r, e, b)
        self.assertTrue(c.verify())
        self.assertEqual(c.inclusion.matrix, ((0, 0), (1, 0), (0, 1), (0, 0)))
        self.assertEqual(Matrix(b.matrix).nullspace(),
                         [Matrix([0, 1, 0, 0]), Matrix([0, 0, 1, 0])])
        small_detector = LatticeMap(l, Lattice("B1", ((4,),)), ((1, 0, 0, 0),))
        with self.assertRaises(ValueError):
            certify_ordered_kernel(r, e, small_detector)

    def test_basis_change_requires_transporting_the_guard(self):
        c = worked_example()
        chart = change_basis(c.replacement.source, ((1, 0), (1, 1)), "A")
        r = matmul(c.reference, chart.matrix)
        e = chart.then(c.replacement)
        b = chart.then(c.later)
        a = certify_ordered_kernel(r, e, b)
        self.assertTrue(a.verify())
        self.assertEqual(a.inclusion.matrix, ((1,), (-1,)))
        self.assertEqual(a.inclusion.then(chart), c.inclusion)
        self.assertEqual(a.restricted_map(), c.restricted_map())
        stale = LatticeMap(chart.source, b.target, c.later.matrix)
        with self.assertRaises(ValueError):
            certify_ordered_kernel(r, e, stale)

    def test_reject_wrong_stage_reference_and_types(self):
        c = worked_example()
        e, b = c.replacement, c.later
        wrong = LatticeMap(e.source, e.target, ((2, 1), (0, 1)))
        with self.assertRaises(ValueError):
            certify_ordered_kernel(c.reference, wrong, b)
        wrong_inclusion = LatticeMap(Lattice("S", ((4,),)), e.source,
                                     ((0,), (1,)))
        self.assertFalse(replace(c, inclusion=wrong_inclusion).verify())
        zero = LatticeMap(e.source, b.target, ((0, 0),))
        self.assertFalse(replace(c, later=zero).verify())
        mismatched = LatticeMap(Lattice("other", e.source.gram), b.target, b.matrix)
        self.assertFalse(replace(c, later=mismatched).verify())
        for bad in (0, 2, True, 1.0, -1):
            with self.assertRaises(ValueError):
                canonical_stage_inclusion(e.source, bad)
        with self.assertRaises(ValueError):
            canonical_stage_inclusion(Lattice("tied", ((1, 0), (0, 1))), 1)
        with self.assertRaises(NotImplementedError):
            canonical_stage_inclusion(
                Lattice("oblique3", ((2, 1, 0), (1, 2, 0), (0, 0, 9))), 1)
        with self.assertRaises(ValueError):
            replace(c, replacement=wrong).restricted_map()

    def test_ambient_egraph_rejected_restricted_equality_accepted(self):
        c = worked_example()
        r = atom("R", LatticeMap(c.replacement.source, c.replacement.target,
                                 c.reference))
        e = atom("E", c.replacement)
        j = atom("J", c.inclusion)
        self.assertFalse(prove_equal(r, e))
        graph = TransformationEGraph()
        with self.assertRaises(AssertionError):
            graph.rewrite("invalid ambient", r, e)
        self.assertTrue(prove_equal(j.then(r), j.then(e)))
        graph.rewrite("explicit restriction", j.then(r), j.then(e))
        self.assertTrue(all(w.verify() for w in graph.witnesses))
        self.assertEqual(len(graph.witnesses), 1)
        direct = c.restricted_map()
        d = TransformationDiagram((c.inclusion, c.replacement, direct))
        C, I = d.C, d.I
        expanded = C("S")*C("L")*C("T") + C("S")*C("T")
        compact = C("S")*(C("L")+I)*C("T")
        self.assertTrue(d.verify_rewrite(expanded, compact))
        self.assertTrue(d.prove_paths(("S", "L", "T"), ("S", "T")).verify())


if __name__ == "__main__":
    unittest.main()
