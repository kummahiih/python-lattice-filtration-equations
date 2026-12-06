from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.guarded_composition import (
    compose_guarded, worked_example,
)
from lattice_filtration_equations.ordered_kernel import certify_ordered_kernel
from lattice_filtration_equations.symbolic_maps import atom, prove_equal
from lattice_filtration_equations.transformation_egraph import TransformationEGraph
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, TransformationDiagram,
)


def diagonal(name, entries):
    return Lattice(name, tuple(tuple(g if i == j else 0
                                     for j in range(len(entries)))
                               for i, g in enumerate(entries)))


def two_guards():
    l = diagonal("L3", (1, 1, 4))
    t = diagonal("T3", (1, 4, 4))
    u = diagonal("U3", (1, 4, 4))
    b1 = LatticeMap(l, diagonal("B1", (1,)), ((0, 0, 1),))
    e1 = LatticeMap(l, t, ((1, 0, 1), (0, 1, 1), (0, 0, 1)))
    c1 = certify_ordered_kernel(((1, 0, 0), (0, 1, 0), (0, 0, 1)), e1, b1)
    b2 = LatticeMap(t, diagonal("B2", (1, 1)), ((0, 1, 0), (0, 0, 1)))
    e2 = LatticeMap(t, u, ((2, 0, 0), (0, 1, 0), (0, 0, 1)))
    c2 = certify_ordered_kernel(((2, F(1, 2), 0), (0, 1, 0), (0, 0, 1)), e2, b2)
    return c1, c2


class GuardedCompositionTests(unittest.TestCase):
    def test_pullback_changes_the_guard(self):
        c, entry = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.guards[0].matrix, ((1, 0),))
        self.assertEqual(c.kernel_dimension, 1)
        self.assertTrue(c.allows(entry))
        stale = LatticeMap(entry.source, entry.target, ((1,), (0,)))
        self.assertFalse(c.allows(stale))
        with self.assertRaises(ValueError):
            c.restricted_map(stale)
        self.assertFalse(replace(c, guards=(c.steps[1].later,)).verify())
        for x, y in product(range(-3, 4), repeat=2):
            v = Matrix([x, y])
            self.assertEqual(Matrix(c.reference)*v == Matrix(c.replacement.matrix)*v,
                             x == 0)
        self.assertEqual(c.restricted_map(entry).matrix, ((1,), (0,)))

    def test_two_guards_rational_reference_and_independent_nullspace(self):
        c1, c2 = two_guards()
        c = compose_guarded(c1, c2)
        self.assertTrue(c.verify())
        self.assertEqual(tuple(g.matrix for g in c.guards),
                         (((0, 0, 1),), ((0, 1, 1), (0, 0, 1))))
        stacked = Matrix(c.guards[0].matrix).col_join(Matrix(c.guards[1].matrix))
        self.assertEqual(stacked.nullspace(), [Matrix([1, 0, 0])])
        self.assertEqual(c.kernel_dimension, 1)
        for x, y, z in product(range(-2, 3), repeat=3):
            v = Matrix([x, y, z])
            if stacked*v == Matrix([0, 0, 0]):
                self.assertEqual(Matrix(c2.reference)*Matrix(c1.reference)*v,
                                 Matrix(c2.replacement.matrix)*Matrix(c1.replacement.matrix)*v)
        j = LatticeMap(diagonal("X", (1,)), c1.replacement.source, ((1,), (0,), (0,)))
        self.assertEqual(c.restricted_map(j).matrix, ((2,), (0,), (0,)))
        rejected = LatticeMap(j.source, j.target, ((0,), (1,), (0,)))
        self.assertFalse(c.allows(rejected))
        self.assertFalse(replace(c, guards=c.guards[:1]).verify())
        with self.assertRaises(ValueError):
            replace(c, guards=c.guards[:1]).restricted_map(j)

    def test_nonprimitive_and_noninjective_entry(self):
        c, j = worked_example()
        twice = LatticeMap(j.source, j.target, ((0,), (2,)))
        self.assertTrue(c.allows(twice))
        self.assertEqual(c.restricted_map(twice).matrix, ((2,), (0,)))
        zero = LatticeMap(j.target, j.target, ((0, 0), (0, 0)))
        self.assertTrue(c.allows(zero))
        self.assertEqual(c.restricted_map(zero).matrix, zero.matrix)

    def test_full_and_zero_dimensional_guards(self):
        c, j = worked_example()
        original = c.steps[1]
        a = LatticeMap(j.target, original.replacement.source, ((1, 2), (0, 0)))
        full = compose_guarded(a, original)
        self.assertEqual(full.kernel_dimension, 2)
        self.assertTrue(full.allows(LatticeMap.identity(a.source)))
        c1, c2 = two_guards()
        # This injection has image meeting the joint kernel only at zero.
        p = diagonal("P2", (1, 1))
        a = LatticeMap(p, c1.replacement.source, ((0, 0), (1, 0), (0, 1)))
        empty = compose_guarded(a, c1, c2)
        self.assertEqual(empty.kernel_dimension, 0)
        self.assertFalse(empty.allows(LatticeMap.identity(p)))
        self.assertTrue(empty.allows(LatticeMap(p, p, ((0, 0), (0, 0)))))

    def test_postcomposition_and_invalid_types(self):
        c, j = worked_example()
        t = c.replacement.target
        post = LatticeMap(t, diagonal("Q", (1,)), ((2, 3),))
        d = compose_guarded(*c.steps, post)
        self.assertEqual(d.guards, c.guards)
        self.assertEqual(d.restricted_map(j), c.restricted_map(j).then(post))
        wrong = LatticeMap.identity(diagonal("different", (4, 1)))
        self.assertFalse(c.allows(wrong))
        with self.assertRaises(ValueError):
            compose_guarded(wrong, *c.steps)
        with self.assertRaises(ValueError):
            compose_guarded()
        with self.assertRaises(ValueError):
            compose_guarded(wrong)
        with self.assertRaises(ValueError):
            compose_guarded(replace(c.steps[1], reference=((0, 0), (0, 0))))
        self.assertFalse(replace(c, reference=((0, 0), (0, 0))).verify())

    def test_replay_rejects_nonexact_or_nonreplayable_reference(self):
        c, j = worked_example()
        for bad in (
            tuple(tuple(float(x) for x in row) for row in c.reference),
            tuple(tuple(bool(x) for x in row) for row in c.reference),
            [list(row) for row in c.reference],
            tuple(list(row) for row in c.reference),
            iter(c.reference),
        ):
            forged = replace(c, reference=bad)
            self.assertFalse(forged.verify())
            self.assertFalse(forged.allows(j))
            with self.assertRaises(ValueError):
                forged.restricted_map(j)
        local = c.steps[1]
        for bad in ([list(row) for row in local.reference],
                    tuple(list(row) for row in local.reference),
                    iter(local.reference)):
            forged = replace(local, reference=bad)
            self.assertFalse(forged.verify())
            self.assertFalse(forged.verify())
            with self.assertRaises(ValueError):
                forged.restricted_map(local.inclusion)
            with self.assertRaises(ValueError):
                compose_guarded(forged)
        self.assertTrue(c.verify())
        self.assertTrue(local.verify())
        # Public factories accept and normalize ordinary exact matrix lists.
        normalized = certify_ordered_kernel(
            [list(row) for row in local.reference], local.replacement, local.later)
        self.assertEqual(normalized, local)
        self.assertTrue(normalized.verify())

    def test_symbolic_and_category_interfaces(self):
        c, j = worked_example()
        e = atom("E", c.replacement)
        r = atom("R", LatticeMap(e.source, e.target, c.reference))
        graph = TransformationEGraph()
        self.assertFalse(prove_equal(r, e))
        with self.assertRaises(AssertionError):
            graph.rewrite("ambient", r, e)
        expanded, direct = c.restricted_expressions(j)
        self.assertTrue(prove_equal(expanded, direct))
        graph.rewrite("restricted", expanded, direct)
        self.assertTrue(all(w.verify() for w in graph.witnesses))
        self.assertEqual(len(graph.witnesses), 1)
        prefix = j.then(c.steps[0])
        d = TransformationDiagram((prefix, c.steps[1].replacement,
                                   c.restricted_map(j)))
        C, I = d.C, d.I
        expanded = C("W")*C("L")*C("T") + C("W")*C("T")
        compact = C("W")*(C("L")+I)*C("T")
        self.assertTrue(d.verify_rewrite(expanded, compact))
        self.assertTrue(d.prove_paths(("W", "L", "T"), ("W", "T")).verify())


if __name__ == "__main__":
    unittest.main()
