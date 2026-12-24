"""DSP V. Finite residue relations and independent initialized executions."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from sympy import ImmutableMatrix, Matrix, Rational, eye, zeros

from lattice_filtration_equations.additive_rewrites import ChartGraph, diamond
from lattice_filtration_equations.arithmetic_rewrites import ArithmeticRewrites
from lattice_filtration_equations.block_equations import StateEquation
from lattice_filtration_equations.filter_equations import evaluated

PARITY = Matrix([[1, 0], [1, 2]]).inv()


def whole(vector):
    return all(x.is_Integer for x in vector)


def finite_closure(graph, modulus):
    """Relation on individual residues, no lattice sums or domain inverses."""
    residues = list(product(range(modulus), repeat=graph.base.registers))
    relation = set()
    for x in residues:
        passing = {v for v, p in enumerate(graph.charts) if whole(p*Matrix(x))}
        relation.update((i, i, x) for i in passing)
        relation.update((i, j, x) for i, j in graph.edges if i in passing and j in passing)
    while True:
        old = relation.copy()
        for i, j, x in old:
            for a, b, y in old:
                if x == y and j == a:
                    relation.add((i, b, x))
                if (i, j) == (a, b):
                    relation.add((i, j, tuple((s+t) % modulus for s, t in zip(x, y))))
        if relation == old:
            return residues, relation


class AdditiveTests(TestCase):
    def test_join_gcd_and_single_route_obstruction(self):
        g = diamond()
        self.assertEqual(g.index_pair(0, 3), (1, 2))
        plan = g.minimum_cover(0, 3)
        self.assertTrue(g.verify(plan))
        self.assertEqual(plan.domain, eye(2))
        self.assertEqual([p.vertices for p in plan.children], [(0, 1, 3), (0, 2, 3)])
        for p in plan.children:
            self.assertEqual(p.domain.det(), 2)
            with self.assertRaises(ValueError):
                g.restart(p, (1, 1))
        self.assertEqual(g.restart(plan, (3, 5)), Matrix([5, 3]))
        self.assertIsNone(g.synchronized(plan))
        self.assertIsNone(g.minimum_cover(3, 0))
        with self.assertRaises(ValueError):
            g.index_pair(3, 0)
        self.assertEqual(g.minimum_cover(0, 0).vertices, (0,))
        self.assertEqual(g.restart(g.minimum_cover(0, 1), (2, 5)), Matrix([1, 5]))

    def test_numerical_rewrite_and_parallel_execution(self):
        g = diamond()
        source, target = g.equation(0), g.equation(3)
        plan = g.minimum_cover(0, 3)
        xs = [Matrix([3, -2]), Matrix([1, Rational(1, 2)]), Matrix([-3, 0])]
        initial = Matrix([3, 5])
        reference = source.run(xs, initial)
        for i, p in enumerate(g.charts):
            eq = g.equation(i)
            run = eq.run(xs, p*initial)
            self.assertEqual(run.outputs, reference.outputs)
            self.assertEqual(run.states, tuple(p*z for z in reference.states))
            self.assertEqual(evaluated(eq.term), eq.edges)
        with self.assertRaises(ValueError):
            g.parallel(plan, initial, (eye(2), eye(2)))
        # Duplicating the same drive on both branches double-counts its response.
        seeds = [g.charts[3]*s*initial for s in plan.maps]
        bad = [target.run(xs, z).outputs[0] for z in seeds]
        self.assertNotEqual(bad[0]+bad[1], reference.outputs[0])
        for drives in ((eye(2), zeros(2)), (eye(2)/2, eye(2)/2)):
            eq, z, join = g.parallel(plan, initial, drives)
            actual = eq.run(xs, z)
            independent = [target.run([r*x for x in xs], seed)
                           for r, seed in zip(drives, seeds)]
            self.assertEqual(eq.registers, 4)
            self.assertEqual(evaluated(eq.term), eq.edges)
            self.assertEqual(actual.outputs, reference.outputs)
            self.assertEqual([join*s for s in actual.states],
                             [g.charts[3]*s for s in reference.states])
            for i, s in enumerate(actual.states):
                self.assertEqual(s, Matrix.vstack(*(t.states[i] for t in independent)))
            # The compiled graph is restartable over Q, even off the rewrite grid.
            self.assertEqual(eq.run(xs[2:], actual.states[2]).outputs, actual.outputs[2:])
        self.assertFalse(whole(actual.states[1]))
        self.assertTrue(whole(join*actual.states[1]))

    def test_synchronized_and_input_obstruction(self):
        g = diamond()
        plan = g.minimum_cover(0, 3)
        identity = StateEquation(eye(2), eye(2), eye(2), eye(2))
        h = ChartGraph(identity, g.charts, g.edges)
        new, drives = h.synchronized(plan)
        self.assertTrue(h.verify(new))
        self.assertEqual(new.maps, drives)
        copies, seed, _ = h.parallel(new, (1, 3), drives)
        blocks = [(2, 1), (3, 2)]
        base = identity.run(blocks, (1, 3))
        for z, w in zip(copies.run(blocks, seed).states, base.states):
            self.assertEqual(z, Matrix.vstack(*(h.charts[3]*s*w for s in new.maps)))
        # A commutes with every linear split. B injects the diagonal, so
        # splitting this input forces each part to be even there.
        k = ChartGraph(StateEquation(eye(2), Matrix([1, 1]), eye(2), zeros(2, 1)),
                       g.charts, g.edges)
        self.assertIsNone(k.synchronized(plan))

    def test_nested_split_strictly_extends_flat(self):
        g = diamond()
        h = ChartGraph(g.base, g.charts+(PARITY,), g.edges | {(3, 4)})
        self.assertEqual(h.index_pair(0, 4), (2, 2))
        self.assertIsNone(h.minimum_cover(0, 4))
        table = h.saturate()
        self.assertTrue(h.verify_saturation(table))
        nested = table[0, 4]
        table[0, 4] = h.frontier(0, 4)[0]
        self.assertTrue(h.verify(table[0, 4]))
        self.assertFalse(h.verify_saturation(table))
        del table[0, 4]
        self.assertFalse(h.verify_saturation(table))
        self.assertEqual(nested.domain, h.endpoint(0, 4))
        self.assertEqual(h.restart(nested, (3, 1)), Matrix([3, -1]))
        with self.assertRaises(ValueError):
            h.parallel(nested, (3, 1))

    def test_independent_fixed_point(self):
        g = diamond()
        for extra in ({(3, 4)}, {(0, 4), (4, 3)}, {(3, 4), (4, 0), (1, 2)}):
            h = ChartGraph(g.base, g.charts+(PARITY,), g.edges | extra)
            residues, oracle = finite_closure(h, 2)
            programs = h.saturate()
            self.assertTrue(all(h.verify(p) for p in programs.values()))
            found = {(i, j, x) for (i, j), p in programs.items() for x in residues
                     if whole(p.domain.inv()*Matrix(x))}
            self.assertEqual(found, oracle)
        # Three lines cover all residues individually without one uniform route.
        h = ChartGraph(g.base, g.charts+(PARITY,), g.edges | {(0, 4), (4, 3)})
        self.assertEqual(h.index_pair(0, 3), (1, 2))
        for x in product(range(2), repeat=2):
            self.assertTrue(any(whole(p*Matrix(x)) for p in (PARITY, *g.charts[1:3])))
        self.assertEqual(len(h.minimum_cover(0, 3).children), 2)

    def test_dsp_iv_hexagon_replay(self):
        # Assemble the source by composing three state equations. Recover
        # chart matrices independently of the DSP IV suffix polynomial.
        p = ArithmeticRewrites(tuple(F(o, o+1) for o in (2, 3, 10)))
        orders = list(permutations(p.start))
        edges = [(i, j) for i, a in enumerate(orders) for j, b in enumerate(orders)
                 if any(a[:k]+(a[k+1], a[k])+a[k+2:] == b for k in (0, 1))]

        def section(a):
            return StateEquation([[a]], [[1-a]], [[a]], [[1-a]])

        def observability(order):
            circuit = p.equation(order)
            return Matrix([circuit.run({"x": (0, 0, 0)}, {f"s{i}.delay": 1})
                           [circuit.outputs[0]] for i in p.start]).T

        obs = [observability(o) for o in orders]
        a, b, c = map(section, p.poles)
        graph = ChartGraph(a.then(b).then(c), [m.inv()*obs[0] for m in obs], edges)
        self.assertEqual(graph.index_pair(0, 5), (1, 1))
        self.assertEqual(graph.endpoint(0, 5), p.endpoint_domain(orders[5]))
        plan = graph.minimum_cover(0, 5)
        self.assertEqual(sorted(q.domain.det() for q in plan.children), [50, 75])
        z = (9, 5, 0)
        self.assertEqual(graph.restart(plan, z), Matrix([3, 1, 0]))
        eq, initial, join = graph.parallel(plan, z)
        trace = eq.run([(3,), (-2,), (1,)], initial)
        original = p.equation(orders[5])
        reference = original.run({"x": (3, -2, 1)}, {"s0.delay": 3, "s1.delay": 1})
        self.assertEqual(tuple(y[0] for y in trace.outputs), reference[original.outputs[0]])
        self.assertEqual(join*trace.states[-1], Matrix([reference[f"s{i}"][-1] for i in p.start]))

    def test_coprime_routes_and_coordinate_change(self):
        # Common coordinates are scaled by a rational matrix. The endpoint
        # is larger than Z^2, so secretly imposing w integral would fail.
        g = diamond()
        p = Matrix([[1, 2], [0, 1]])/5
        charts = (p, p/2, p/3, g.charts[-1]*p)
        h = ChartGraph(g.base, charts, g.edges)
        self.assertEqual(h.index_pair(0, 3), (1, 1))
        plan = h.minimum_cover(0, 3)
        self.assertEqual(plan.domain, 5*eye(2))
        self.assertEqual([q.domain.det() for q in plan.children], [100, 225])
        self.assertEqual(h.restart(plan, (1, 2)), Matrix([2, 1]))
        # A direct edge subsumes both routes and minimizes the branch count.
        one = ChartGraph(g.base, charts, g.edges | {(0, 3)})
        self.assertEqual(one.minimum_cover(0, 3).vertices, (0, 3))

    def test_reject_bad_provenance(self):
        g = diamond()
        p = g.minimum_cover(0, 3)
        self.assertFalse(g.verify(replace(p, maps=p.maps[::-1])))
        self.assertFalse(g.verify(replace(p, maps=p.maps[:1])))
        self.assertFalse(g.verify(replace(p, vertices=(3, 0))))
        self.assertFalse(g.verify(replace(p.children[0], vertices=(0, 3))))
        self.assertFalse(g.verify(replace(p.children[0], domain=ImmutableMatrix.eye(2))))
        with self.assertRaises(ValueError):
            g.restart(replace(p, maps=()), (1, 1))
        with self.assertRaises(ValueError):
            ChartGraph(g.base, (zeros(2),), ())
        with self.assertRaises(ValueError):
            ChartGraph(g.base, g.charts, ((-1, 0),))
        with self.assertRaises(ValueError):
            ChartGraph(g.base, ([[1, 0], [0, 0.5]],), ())
