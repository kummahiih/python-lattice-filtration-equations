"""DSP V. Independent connector, impulse, reachability and cost controls."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from category_equations import Category
from sympy import Matrix, Rational, diag, eye, kronecker_product, zeros

from lattice_filtration_equations import context_equal, saturate
from lattice_filtration_equations.block_equations import (
    StateEquation, from_fraction, from_right_fraction,
)
from lattice_filtration_equations.block_inverse import BlockBehavior
from lattice_filtration_equations.filter_equations import C, Circuit, boundary, evaluated


def substitute(a, b, n):
    """Polynomial division by substitution of a nilpotent block shift."""
    m = a[0].cols
    t = zeros(n)
    for k in range(n-1):
        t[k+1, k] = 1
    den = sum((x*t**k for k, x in enumerate(b)), zeros(n))
    num = sum((kronecker_product(t**k, x) for k, x in enumerate(a)),
              zeros(n*a[0].rows, n*m))
    return num*kronecker_product(den.inv(), eye(m))


def accumulator():
    return StateEquation([[1]], [[2, -1]], [[1], [1]], [[2, -1], [0, 0]])


class BlockTests(TestCase):
    def test_graph_sharing_guard_and_negative_controls(self):
        net = accumulator()
        self.assertIsInstance(net.term, Category)
        self.assertEqual(net.edges, {("g0", "u0"), ("g1", "u0"), ("s0", "u0"),
                                    ("s0", "y1"), ("u0", "s0"), ("u0", "y0"),
                                    ("x0", "g0"), ("x1", "g1")})
        self.assertEqual((net.term.sinks, net.term.sources), ({"x0", "x1"}, {"y0", "y1"}))
        # One sum drives both the state and a public reading. Rewriting
        # its fork saves tree cost but leaves the typed graph intact.
        fork = C("u0")*C("y0") + C("u0")*C("s0")
        step = saturate(fork, mode="plain", max_rounds=3)
        self.assertTrue(step.verify())
        self.assertLess(step.cost, step.original_cost)
        graph = boundary(net.term - fork + step.expression, net.circuit.inputs, net.circuit.outputs)
        self.assertTrue(context_equal(graph, net.term))
        changed = StateEquation([[1]], [[3, -1]], [[1], [1]], [[3, -1], [0, 0]])
        self.assertTrue(context_equal(changed.term, net.term))
        self.assertFalse(changed.same_transfer(net))
        reversed_input = Circuit(("x1", "x0"), net.circuit.outputs, net.circuit.gates, graph)
        self.assertNotEqual(reversed_input.observe(1).operator, net.circuit.observe(1).operator)
        self.assertEqual(len(evaluated(C("x0", "x1")*C("y0", "y1"))), 4)

    def test_simultaneous_updates_and_restart(self):
        net = StateEquation([[0, -1], [F(1, 2), 1]], [[1, -3], [0, 2]],
                            [[1, 2], [0, 0], [1, 0]], [[0, 1], [0, 0], [3, 2]])
        xs = [(1, 0), (Rational(1, 3), 2), (-4, 5), (0, 7)]
        start = Matrix([Rational(2, 5), -1])
        run = net.run(iter(xs), start)
        for k, x in enumerate(xs):
            self.assertEqual(run.states[k+1], net.A*run.states[k] + net.B*Matrix(x))
            self.assertEqual(run.outputs[k], net.C*run.states[k] + net.D*Matrix(x))
        for cut in range(len(xs)+1):
            left = net.run(xs[:cut], start)
            right = net.run(xs[cut:], left.states[-1])
            self.assertEqual(run.states, left.states[:-1] + right.states)
            self.assertEqual(run.outputs, left.outputs + right.outputs)
        flat = Matrix.vstack(*map(Matrix, xs))
        auto = Matrix.vstack(*(net.C*net.A**k*start for k in range(len(xs))))
        self.assertEqual(Matrix.vstack(*run.outputs), net.observation(len(xs))*flat + auto)

    def test_poly_division_hankel_and_minimal_realization(self):
        for a, b, minimum in (
            ((eye(2),), (-3,), 0),
            ((eye(2),), (2, -1), 2),
            ((Matrix([[1, -1], [1, -1]]),), (2, -1), 1),
            ((zeros(2), eye(2), -eye(2)), (1, -1), 2),
            ((zeros(3, 2), zeros(3, 2), Matrix([[1, 0], [2, 0], [0, 1]])), (1,), 4),
            ((Matrix([[0, 1, 2]]), Matrix([[1, 0, 0]])), (4, -4, 1), 2),
            ((zeros(1, 2),), (1, 0, 2), 0),
        ):
            net = from_fraction(iter(a), iter(b))
            reduced = net.minimal()
            self.assertEqual(reduced.registers, minimum)
            self.assertTrue(net.same_transfer(reduced))
            self.assertEqual(net.observation(0).shape, (0, 0))
            for n in (1, 6):
                expected = substitute(a, b, n)
                for q in (net, reduced):
                    self.assertEqual(q.observation(n), expected)
                    self.assertEqual(Matrix(q.circuit.observe(n).operator), expected)
        # Numerical order is unbounded on this family with trivial integrality tests.
        delay = from_fraction((zeros(2),)*4 + (eye(2),), (1,))
        self.assertEqual(delay.minimal().registers, 8)
        wire = from_fraction((eye(2),), (1,))
        self.assertFalse(wire.same_transfer(delay))
        self.assertTrue(all(x.is_Integer for x in delay.observation(5)))

    def test_right_fraction_noncommuting(self):
        p = (Matrix([[2, 1], [0, 3]]), Matrix([[1, 0], [1, 0]]))
        a = (Matrix([[2, 4], [3, 0]]), zeros(2), eye(2))
        eq = from_right_fraction(a, p)
        num, den = (substitute(poly, (1,), 4) for poly in (a, p))
        self.assertNotEqual(num*den.inv(), den.inv()*num)
        self.assertEqual(Matrix(eq.circuit.observe(4).operator), num*den.inv())
        self.assertEqual(eq.observation(4), num*den.inv())
        with self.assertRaises(ValueError):
            from_right_fraction(a, (zeros(2),))

    def test_external_stabilization_and_hidden_mode(self):
        first = from_fraction((eye(2),), (2, -1))
        second = from_fraction((Matrix([[1, -1]]),), (2, -1))
        for q in (first, second):
            self.assertFalse(q.reach_stabilizes())
            behavior = BlockBehavior.from_equation(q)
            self.assertEqual(q.reach_stabilizes(external_behavior=behavior), q == first)
            for n in range(1, 5):
                group = q.reachable_grid(n, external=True)
                self.assertEqual(group.det(), 1 if q == first else F(1, 2**n))
        minimal = second.minimal()
        self.assertTrue(minimal.reach_stabilizes(
            external_behavior=BlockBehavior.from_equation(minimal)))
        # Delaying the observation changes the finite boundary.
        delayed = from_fraction((zeros(2), zeros(2), eye(2)), (2, -1))
        behavior = BlockBehavior.from_equation(delayed)
        self.assertTrue(delayed.reach_stabilizes(external_behavior=behavior))
        self.assertEqual(delayed.reachable_grid(3, external=True),
                         delayed.reachable_grid(5, external=True))

    def test_matched_composition_with_initial_state(self):
        left = accumulator()
        right = from_fraction((Matrix([[1, -2]]),), (3, 1))
        graph = left.serial_wiring(right)
        eq = left.then(right)
        self.assertEqual({edge for edge in graph.edges if edge[0].startswith("L.")
                          and edge[1].startswith("R.")},
                         {("L.y0", "R.x0"), ("L.y1", "R.x1")})
        self.assertEqual(eq.observation(4), right.observation(4)*left.observation(4))
        xs = [(1, 2), (-1, 0), (2, 3)]
        init = (2, 3, F(4, 5))
        trace = graph.run(dict(zip(graph.inputs, zip(*xs))),
                          dict(zip(("L.s0", "R.s0", "R.s1"), init)))
        run = eq.run(xs, init)
        self.assertEqual(run.outputs, right.run(left.run(xs, init[:1]).outputs, init[1:]).outputs)
        self.assertEqual(tuple(y[0] for y in run.outputs), trace["R.y0"])
        for j, name in enumerate(("L.u0", "R.u0", "R.u1")):
            self.assertEqual(tuple(z[j] for z in run.states[1:]), trace[name])
        static = from_fraction((eye(2),), (1,))
        self.assertEqual(static.then(left), left)
        self.assertEqual(left.then(static), left)

    def test_reachable_groups_by_exhaustion(self):
        # z' = 2 z + x0/2 + x1, y = z/2 + x1/2.
        eq = StateEquation([[2]], [[F(1, 2), 1]], [[F(1, 2)]], [[0, F(1, 2)]])
        for terminal, internal, external in product((False, True), repeat=3):
            values = set()
            # Integral additions to the last block allow an arbitrary
            # multiple of two. Tests depend only on residues modulo four.
            for x, y, u, v in product(range(4), repeat=4):
                z, w = F(x, 2)+y, x+2*y+F(u, 2)+v
                if ((terminal or internal) and w % 1 or internal and z % 1
                        or external and (y % 2 or (z+v) % 2)):
                    continue
                values.add(w % 2)
            g = eq.reachable_grid(2, terminal=terminal, internal=internal, external=external)
            self.assertEqual(g, Matrix([[F(2, len(values))]]))
        self.assertEqual(eq.reachable_grid(1, input_basis=diag(4, 2)), Matrix([[2]]))
        self.assertEqual(eq.reachable_grid(0), zeros(1, 0))
        self.assertTrue(eq.reach_stabilizes())
        hidden = StateEquation(diag(2, Rational(1, 2)), [[1], [0]], [[1, 1]], [[0]])
        self.assertTrue(hidden.reach_stabilizes())
        self.assertEqual(hidden.minimal().registers, 1)
        unstable = StateEquation([[F(1, 2)]], [[1]], [[0]], [[1]])
        self.assertFalse(unstable.reach_stabilizes())
        self.assertTrue(unstable.minimal().reach_stabilizes())
        for n in range(1, 5):
            self.assertEqual(unstable.reachable_grid(n), Matrix([[F(1, 2**(n-1))]]))
            self.assertEqual(unstable.reachable_grid(n, terminal=True), eye(1))

    def test_cyclic_future_despite_large_rational_order(self):
        for d in (2, 3, 4):
            q = from_fraction((Matrix([[1, -1]]),), (3, -1) + (0,)*(d-2) + (1,))
            self.assertEqual(q.minimal().registers, d)
            # Histories with an integral final reading of one and older
            # readings zero force full order 3^j on the j-tick future.
            for j in (1, 2, 4):
                y = q.run([(3, 0)] + [(0, 0)]*j).outputs
                self.assertEqual(y[0], Matrix([1]))
                self.assertEqual(y[-1][0].denominator, 3**j)
                self.assertTrue(all(x.is_Integer for x in q.observation(j+1)*3**(j+1)))

    def test_validation(self):
        net = accumulator()
        for bad in (lambda: StateEquation([[1.0]], [[1]], [[0]], [[1]]),
                    lambda: StateEquation([["3"]], [[1]], [[0]], [[1]]),
                    lambda: StateEquation(eye(2), eye(1), eye(1), eye(1)),
                    lambda: from_fraction((eye(2), eye(1)), (1,)),
                    lambda: from_fraction((eye(2),), (0, 1)),
                    lambda: from_fraction((eye(2)/2,), (1,)),
                    lambda: from_fraction((eye(2),), (F(1, 2),)),
                    lambda: net.run([(1,)]), lambda: net.run([(True, 1)]),
                    lambda: net.run([Matrix([[1, 2]])]), lambda: net.run([], (1, 2)),
                    lambda: net.observation(-1), lambda: net.reachable_grid(True),
                    lambda: net.reachable_grid(2, input_basis=zeros(2)),
                    lambda: net.serial_wiring(from_fraction((eye(3),), (1,))),
                    lambda: net.then(from_fraction((eye(3),), (1,)))):
            with self.assertRaises(ValueError):
                bad()
