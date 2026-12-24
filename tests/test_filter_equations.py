"""DSP II. Reference computations independent of the circuit scheduler."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from category_equations import from_operator
from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations import context_equal
from lattice_filtration_equations.delay_filtration import DelayLattice, cascade_indices
from lattice_filtration_equations.filter_equations import (
    C, Circuit, Gate, boundary, cascade, evaluated, factor_join, feedback, fir_bank,
    held_pair, swap, swap_scale, unfolded,
)


def sections(a, b, xs):
    """Direct convolution, including the repeated-root case."""
    u = tuple((1-a)*sum(a**(i-j)*xs[j] for j in range(i+1)) for i in range(len(xs)))
    v = tuple((1-b)*sum(b**(i-j)*u[j] for j in range(i+1)) for i in range(len(xs)))
    return u, v


def residues(a, b, n, names, final):
    # Generate the finite image of the impulse columns by closure under addition.
    generators = []
    for j in range(n):
        u, v = sections(a, b, tuple(int(i == j) for i in range(n)))
        coords = dict(u=u, v=v)
        ticks = [n-1] if final else range(n)
        generators.append(tuple(coords[k][i] for i in ticks for k in names))
    zero = (0,)*len(generators[0])
    seen, todo = {zero}, [zero]
    while todo:
        x = todo.pop()
        for g in generators:
            y = tuple((a+b) % 1 for a, b in zip(x, g))
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


class SignalTests(TestCase):
    def test_graph_and_route(self):
        net = feedback(2, 3)
        self.assertEqual(net.edges, {("x", "drive"), ("drive", "y"), ("y", "delay"),
                                     ("delay", "loop"), ("loop", "y")})
        self.assertEqual((net.term.sinks, net.term.sources), ({"x"}, {"y"}))
        path = factor_join()
        self.assertGreater(len(path), 1)
        for t in path:
            s = C("x")*C("drive") + C("y")*C("delay")*C("loop") + t
            self.assertEqual(evaluated(s), net.edges)
            self.assertFalse(context_equal(s, net.term))
            self.assertTrue(context_equal(boundary(s, ("x",), ("y",)), net.term))
        with self.assertRaises(ValueError):
            factor_join(0)
        self.assertTrue(context_equal(net.term, feedback(-2, 3).term))
        self.assertNotEqual(net.observe(2), feedback(-2, 3).observe(2))
        self.assertNotEqual(net.edges, unfolded(2, 3, 2).edges)
        self.assertEqual(feedback(1).run({"x": (3, -1, 0)})["y"], (3, 2, 2))

    def test_branch_distinct_predecessors_and_negative_gain(self):
        term = C("x")*C("a", "b")*C("y")
        gates = {"a": Gate("wire"), "b": Gate("gain", -2), "y": Gate("sum")}
        c = Circuit(("x",), ("y",), gates, term+term)
        self.assertEqual(c.run({"x": (4, -1)})["y"], (-4, 1))
        self.assertEqual(evaluated(term-C("x")*C("b")), c.edges-{("x", "b")})
        with self.assertRaises(ValueError):
            Circuit(("x",), ("y",), {"y": Gate("sum")}, C("x", "x")*C("y"))
        cycle = C("x")*C("u")*C("y") + C("y")*C("u")
        with self.assertRaisesRegex(ValueError, "cycle"):
            Circuit(("x",), ("y",), {"u": Gate("sum"), "y": Gate("wire")},
                    boundary(cycle, ("x",), ("y",)))

    def test_finite_inverse(self):
        for n in (1, 2, 5):
            d = zeros(n)
            for i in range(n-1):
                d[i+1, i] = 1
            self.assertEqual(d**n, zeros(n))
            for a, b in product((F(-2, 3), 0, 1, 2), (0, F(2, 7))):
                net, fir = feedback(a, b), unfolded(a, b, n)
                self.assertEqual(net.observe(n), fir.observe(n))
                self.assertEqual(Matrix(net.observe(n).operator), b*(eye(n)-a*d).inv())
                xs = tuple(range(n))
                y = net.run({"x": xs}, {"delay": -3})["y"]
                self.assertEqual((eye(n)-a*d)*Matrix(y), b*Matrix(xs)-3*a*eye(n)[:, 0])
                if a*b:
                    self.assertNotEqual(net.observe(n+1), fir.observe(n+1))
        self.assertEqual(feedback(1).run({"x": ()})["y"], ())

    def test_type_and_boundary_controls(self):
        other = from_operator(lambda x, y: None)[2]
        for bad in (lambda: feedback(True), lambda: Gate("delay", 2),
                    lambda: fir_bank([]), lambda: fir_bank(((1,), (1, 2))),
                    lambda: unfolded(1, 2, 0), lambda: feedback(1).observe(0),
                    lambda: feedback(1).observe(1, ("missing",)),
                    lambda: feedback(1).run({"x": (0.25,)}),
                    lambda: feedback(1).run({"x": (1,)}, {"y": 2}),
                    lambda: evaluated(other("x")*other("y")),
                    lambda: Circuit(("x",), ("y",), {"y": Gate("wire")}, C("x")),
                    lambda: cascade(1, 2, ("A", "A")), lambda: held_pair(F(1, 2), 1),
                    lambda: cascade_indices(1, 2, 3), lambda: swap_scale(1, 2)):
            with self.assertRaises(ValueError):
                bad()


class CascadeTests(TestCase):
    def test_swaps_on_all_state_basis_and_graph_exposures(self):
        for a, b in product((F(1, 3), F(1, 2), -1, 0, 2), repeat=2):
            ab, ba = cascade(a, b), cascade(b, a, ("B", "A"))
            self.assertNotEqual(ab.term, ba.term)
            self.assertTrue(context_equal(ab.term, cascade(b, a).term))
            self.assertEqual(ab.observe(4), ba.observe(4))
            if not b:
                continue
            t = swap_scale(a, b)
            for x, u, v in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-2, 3, 7)):
                inputs = {"x": (x, -1, 0)}
                left = ab.run(inputs, {"A.delay": u, "B.delay": v})
                w, z = swap(t, u, v)
                right = ba.run(inputs, {"B.delay": w, "A.delay": z})
                self.assertEqual(left["v"], right["v"])
                for i in range(3):
                    self.assertEqual(swap(t, left["u"][i], left["v"][i]),
                                     (right["u"][i], right["v"][i]))
        a, b = F(1, 2), F(1, 3)
        self.assertEqual(swap_scale(a, b), 2)
        self.assertEqual(cascade(a, b).observe(1, ("u", "v")).apply((3,)), (F(3, 2), 1))
        self.assertEqual(cascade(b, a).observe(1, ("u", "v")).apply((3,)), (2, 1))
        self.assertNotEqual(cascade(a, b).run({"x": (0,)}, {"A.delay": 1})["v"],
                            cascade(b, a).run({"x": (0,)}, {"A.delay": 1})["v"])

    def test_guarded_braid(self):
        t, r = F(1, 2), 4
        def left(k, s):
            return (*swap(k, s[0], s[1]), s[2])

        def right(k, s):
            return (s[0], *swap(k, s[1], s[2]))

        for s in product(range(-2, 3), repeat=3):
            u = left(t, s)
            v = right(t*r, u)
            p = right(r, s)
            q = left(t*r, p)
            self.assertEqual(left(r, v), right(t, q))
            self.assertEqual(u[0].denominator == 1, (s[0]-s[1]) % 2 == 0)
            self.assertTrue(all(x.denominator == 1 for x in (*p, *q, *right(t, q))))

    def test_integrality_and_canonical_flag(self):
        a, b = F(1, 2), F(1, 3)
        for p, q in ((a, b), (b, a), (a, a), (b, F(1, 4))):
            circuit = cascade(p, q)
            for n in (1, 2):
                indices = cascade_indices(p, q, n)
                domains = {}
                for names, final in product((("u", "v"), ("v",)), (True, False)):
                    k = circuit.observe(n, names, final=final)
                    domain = k.integral_source()
                    self.assertTrue(domain.verify())
                    domains[names, final] = domain.level.kernel
                    self.assertEqual(domain.index, len(residues(p, q, n, names, final)))
                    if len(names) == 2 or not final:
                        self.assertEqual(domain.index, indices[2 if len(names) == 1 else 0])
                self.assertEqual(domains[("u", "v"), False], domains[("u", "v"), True])
        for n in (2, 3, 5):
            ab, ba = (DelayLattice(c.observe(n, ("u", "v")).integral_source().level.kernel)
                      for c in (cascade(a, b), cascade(b, a)))
            self.assertEqual(ab.pivots, (6,)*n)
            self.assertEqual(ba.pivots, (6,)*(n-1)+(3,))
            self.assertEqual([s.rank for s in ba.stages], [0, 1, n])
        twice = cascade(a, a)
        self.assertEqual(twice.observe(2, ("u", "v")).integral_source().index, 16)
        self.assertEqual(twice.observe(2, final=True).integral_source().index, 4)
        self.assertEqual(twice.run({"x": (1, -1)})["v"], (F(1, 4), 0))

    def test_both_corrections_and_observation_loss(self):
        a, b = F(1, 3), F(1, 4)
        for n in (2, 3):
            ab, ba = cascade(a, b), cascade(b, a)
            hv = ab.observe(n).integral_source().level.kernel
            left, right = (c.observe(n, ("u", "v")).integral_source().level.kernel
                           for c in (ab, ba))
            self.assertEqual(hermite_normal_form(Matrix(left).row_join(Matrix(right))),
                             Matrix(hv))
            self.assertEqual(cascade_indices(a, b, n), (12**n//2, 12**n//3, 12**n//6))

    def test_discretization(self):
        # Exponentiate the 2-by-2 triangular generator by diagonalizing over Q.
        # At time log(2), exp(-m*h) = 2**(-m).
        for m in (2, 3, 5):
            p, d = Matrix([[-1, 0], [m, -m]]).diagonalize()
            transition = p*d.applyfunc(lambda z: 2**z if z else 0)*p.inv()
            ones = Matrix([1, 1])
            actual = held_pair(F(1, 2), m)
            s = Matrix([2, -3])
            xs = (1, 0, 3)
            trace = actual.run({"x": xs}, {"A.delay": 2, "B.delay": -3})
            for i, x in enumerate(xs):
                s = transition*(s-ones*x)+ones*x
                self.assertEqual(s, Matrix([trace["u"][i], trace["v"][i]]))
            self.assertNotEqual(actual.observe(2), cascade(F(1, 2), F(1, 2**m)).observe(2))

    def test_multi_order_and_cycle(self):
        from itertools import permutations
        from lattice_filtration_equations.delay_filtration import uniform_order
        from lattice_filtration_equations.filter_equations import sections

        a, b, c = F(1, 2), F(1, 3), F(1, 4)
        self.assertIsNone(uniform_order((b, c)))
        self.assertEqual(uniform_order((a, b)), (1, 0))
        poles = (a, b, b)
        order = uniform_order(poles)
        self.assertEqual(set(order), {0, 1, 2})
        self.assertEqual(order[-1], 0)
        for values in (poles, (a, b, c)):
            summed = zeros(2, 0)
            dual = zeros(2, 0)
            transfer = sections(values).observe(2)
            for perm in set(permutations(values)):
                net = sections(perm)
                self.assertEqual(net.observe(2), transfer)
                state = net.observe(2, ("s0", "s1", "s2"))
                h = Matrix(state.integral_source().level.kernel)
                summed = summed.row_join(h)
                dual = dual.row_join(h.inv().T)
            self.assertEqual(hermite_normal_form(summed), Matrix(transfer.integral_source().level.kernel))
            # Intersection via the sum of the duals, using a common denominator.
            common = eye(2)
            for p in values:
                common *= Matrix([[p.denominator, 0], [-p.numerator, p.denominator]])
            scaled = common.T*dual
            self.assertTrue(all(x.is_Integer for x in scaled))
            self.assertEqual(hermite_normal_form(Matrix(scaled.tolist())), eye(2))
        best = sections(tuple(poles[i] for i in order))
        for n in (1, 2, 3):
            self.assertEqual(best.observe(n).integral_source().level.kernel,
                             best.observe(n, ("s0", "s1", "s2")).integral_source().level.kernel)
