"""DSP III. Independent matrix, Hankel and graph checks for the uniform circuit."""
from fractions import Fraction as F
from unittest import TestCase

from category_equations import Category
from sympy import Matrix, eye, zeros

from lattice_filtration_equations import context_equal, saturate
from lattice_filtration_equations.arithmetic_agreement import MAX_RANK
from lattice_filtration_equations.filter_equations import (
    C, Circuit, boundary, cascade, evaluated, fir_bank,
)
from lattice_filtration_equations.stream_equations import StreamBank


def reference(bank, n):
    """Substitute the nilpotent lower shift and solve the whole record."""
    d = zeros(n)
    for i in range(1, n):
        d[i, i-1] = 1

    def polynomial(coefficients):
        value = zeros(n)
        for k in reversed(coefficients):
            value = d*value + k*eye(n)
        return value

    inverse = polynomial(bank.denominator).inv()
    channels = [polynomial(a)*inverse for a in bank.numerators]
    return Matrix.vstack(*(channel[i, :] for i in range(n) for channel in channels))


CASES = (
    StreamBank(((0,), (1,)), (-2,)),
    StreamBank(((1,),), (4, -4, 1)),  # repeated half pole
    StreamBank(((0,), (0, 0, 0, 2), (-3, 0, 4)), (2, -1)),
    StreamBank(((2, 1), (-1, 0, 1)), (-3, 0, 2, -2)),
    StreamBank(((0, 1), (0, 1)), (1,)),
    StreamBank(((-2, 4), (0, -2, 4)), (-4, 14, -12)),  # nonminimal
)


class StreamTests(TestCase):
    def test_graph_and_factoring(self):
        bank = StreamBank(((1,), (0, 1)), (2, -1))
        circuit = bank.circuit
        self.assertIsInstance(circuit.term, Category)
        self.assertEqual((circuit.term.sinks, circuit.term.sources), ({"x"}, {"y0", "y1"}))
        self.assertEqual(evaluated(circuit.term), {
            ("x", "drive"), ("u", "d1"), ("d1", "loop1"),
            ("drive", "u"), ("loop1", "u"), ("u", "y0.t0"),
            ("y0.t0", "y0"), ("d1", "y1.t1"), ("y1.t1", "y1")})
        # Replace just the fork by a bounded extraction in the same context.
        fork = C("u")*C("d1") + C("u")*C("y0.t0")
        step = saturate(fork, mode="plain", max_rounds=3)
        self.assertTrue(step.verify())
        self.assertEqual((step.original_cost, step.cost), (7, 4))
        self.assertTrue(context_equal(step.expression, C("u")*C("d1", "y0.t0")))
        rest = (C("x")*C("drive") + C("d1")*C("loop1") + C("drive", "loop1")*C("u")
                + C("y0.t0")*C("y0") + C("d1")*C("y1.t1")*C("y1"))
        term = boundary(rest + step.expression, circuit.inputs, circuit.outputs)
        self.assertTrue(context_equal(circuit.term, term))
        self.assertTrue(bank.certifies(Circuit(circuit.inputs, circuit.outputs,
                                                circuit.gates, term)))
        other = StreamBank(((1,), (0, 1)), (2, 1))
        self.assertTrue(context_equal(circuit.term, other.circuit.term))
        self.assertFalse(bank.certifies(other.circuit))

    def test_exact_finite_maps_and_stream_laws(self):
        xs = (1, -2, 0, F(2, 3), 5, 0, -1)
        for bank in CASES:
            self.assertEqual(bank.registers, sum(g.kind == "delay"
                                                for g in bank.circuit.gates.values()))
            ys = bank.run(xs)
            self.assertEqual(bank.run(()), ((),)*len(ys))
            self.assertEqual(bank.run((0, *xs)), tuple((0, *row) for row in ys))
            self.assertEqual(bank.run(xs[:3]), tuple(row[:3] for row in ys))
            for n in (1, 3, 7):
                matrix = reference(bank, n)
                self.assertEqual(Matrix(bank.observe(n).operator), matrix)
                flat = Matrix([row[i] for i in range(n) for row in ys])
                self.assertEqual(flat, matrix*Matrix(xs[:n]))
            # Check the register interpretation by restarting at a cut.
            circuit = bank.circuit
            head = circuit.run({"x": xs[:3]})
            state = {f"d{i+1}": head["u" if i == 0 else f"d{i}"][-1]
                     for i in range(bank.registers)}
            tail = circuit.run({"x": xs[3:]}, state)
            self.assertEqual(tuple(tail[y] for y in circuit.outputs),
                             tuple(row[3:] for row in ys))

    def test_joint_cancellation(self):
        bank = CASES[-1]
        reduced = StreamBank(((1,), (0, 1)), (2, -3))
        self.assertNotEqual(bank, reduced)
        self.assertEqual(bank.reduced(), reduced)
        self.assertTrue(bank.same_transfer(reduced))
        self.assertEqual((bank.registers, reduced.registers), (2, 1))
        self.assertNotEqual(bank.circuit.edges, reduced.circuit.edges)
        self.assertFalse(bank.same_transfer(StreamBank(((0, 1), (1,)), (2, -3))))
        self.assertEqual(StreamBank(((0,),), (-3, 2)).reduced(),
                         StreamBank(((0,),), (1,)))
        # Each numerator separately has a different common factor with B.
        joint = StreamBank(((2, -1), (3, -1)), (6, -5, 1))
        self.assertEqual(joint.reduced(), joint)

    def test_one_gain_exact_even_for_zero_and_mixed_signs(self):
        examples = (*CASES, StreamBank(((0,), (7,), (-13,), (3,)), (3,)),
                    StreamBank(((-2, 1), (0, 0, 1)), (1, -60, 2)))
        for bank in examples:
            circuit = bank.one_gain()
            self.assertEqual([g.factor for g in circuit.gates.values() if g.kind == "gain"],
                             [F(-1, abs(bank.denominator[0]))])
            self.assertEqual(sum(g.kind == "delay" for g in circuit.gates.values()),
                             bank.registers)
            self.assertTrue(bank.certifies(circuit))
            self.assertEqual(Matrix(circuit.observe(5).operator), reference(bank, 5))
        # A linear-size expansion in the integer coefficient is infeasible.
        huge = StreamBank((((1 << 100) + 1,),), (2,))
        actual = huge.one_gain()
        self.assertLess(len(actual.gates), 250)
        self.assertTrue(huge.certifies(actual))

    def test_certificates_and_final_coefficient(self):
        half = F(1, 2)
        self.assertTrue(CASES[1].certifies(cascade(half, half)))
        self.assertFalse(CASES[1].certifies(cascade(half, F(1, 3))))
        self.assertFalse(CASES[1].certifies(CASES[0].circuit))
        for m in (1, 3, 7):
            # t^m/(1-t^m) and t^m first differ in degree 2m.
            a = (0,)*m + (1,)
            bank = StreamBank((a,), (1,) + (0,)*(m-1) + (-1,))
            fir = fir_bank((a,))
            self.assertEqual(bank.observe(2*m).operator, fir.observe(2*m).operator)
            self.assertFalse(bank.certifies(fir))
            self.assertTrue(bank.certifies(bank.circuit))

    def test_hankel_and_reconstruction(self):
        for bank in CASES:
            minimal = bank.reduced()
            self.assertTrue(bank.certifies(minimal.circuit))
            d = bank.registers
            samples = bank.impulse(2*d+1)
            if d:
                hankel = Matrix([[row[i+j+1] for j in range(d)]
                                 for i in range(d) for row in samples])
                self.assertEqual(hankel.rank(), minimal.registers)
            self.assertEqual(StreamBank.from_impulse(samples, d), minimal)
            self.assertEqual(StreamBank.from_impulse(bank.impulse(2*d+4), d+1), minimal)
            if minimal.registers:
                with self.assertRaisesRegex(ValueError, "no transfer"):
                    StreamBank.from_impulse(samples, minimal.registers-1)
        # Each channel fits one register alone. Jointly the poles differ.
        with self.assertRaisesRegex(ValueError, "no transfer"):
            StreamBank.from_impulse(((1, 2, 4), (1, 3, 9)), 1)
        # Reject a late contradiction beyond the minimum identifying length.
        with self.assertRaisesRegex(ValueError, "no transfer"):
            StreamBank.from_impulse(((1, 2, 4, 8, 15),), 1)

    def test_numerical_complexity_hidden_by_integrality(self):
        half = StreamBank(((1,),), (2,))
        for m in (1, 2, 4):
            delayed = StreamBank(((1,),), (2,) + (0,)*(m-1) + (-2,))
            self.assertEqual(delayed.reduced().registers, m)
            self.assertFalse(delayed.same_transfer(half))
            self.assertNotEqual(delayed.impulse(m+1), half.impulse(m+1))
            for n in (m, m+1, 2*m+1):
                observation = delayed.observe(n)
                # Twice the output map is integral unimodular.
                u = 2*Matrix(observation.operator)
                self.assertTrue(all(x.is_Integer for x in u))
                self.assertEqual(u.det(), 1)
                if n <= MAX_RANK:
                    kernel = Matrix(observation.integral_source().level.kernel)
                    self.assertTrue(all(x % 2 == 0 for x in kernel))
                    self.assertEqual(abs(kernel.det()), 2**n)

    def test_strict_data_and_trimming(self):
        source = [[1, 0, 0], [0, 0]]
        bank = StreamBank(source, [2, 0])
        source[0][0] = 8
        self.assertEqual(bank, StreamBank(((1,), (0,)), (2,)))
        for rows, b in (((), (1,)), (((),), (1,)), (((1,),), ()), (((1,),), (0, 2))):
            with self.assertRaises(ValueError):
                StreamBank(rows, b)
        for bad in (True, 1.0, "1", F(1, 2)):
            with self.assertRaises(ValueError):
                StreamBank(((bad,),), (1,))
            with self.assertRaises(ValueError):
                StreamBank(((1,),), (bad,))
            with self.assertRaises(ValueError):
                bank.impulse(bad)
            with self.assertRaises(ValueError):
                StreamBank.from_impulse(((1,),), bad)
        for rows in ((), ((1, 0),), ((1, 0, 0), (1, 0)), ((1, 0, True),)):
            with self.assertRaises(ValueError):
                StreamBank.from_impulse(rows, 1)
        with self.assertRaises(ValueError):
            bank.run([0.25])
        with self.assertRaises(ValueError):
            bank.impulse(0)
