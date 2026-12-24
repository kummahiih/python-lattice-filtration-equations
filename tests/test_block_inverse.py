"""DSP V. Oracles from coefficient recursion and actual gate execution."""
from fractions import Fraction
from itertools import product
from random import Random
from unittest import TestCase

from sympy import Matrix, Rational, diag, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.block_characters import (
    acceptance_lattice, fraction_index, stable_index,
)
from lattice_filtration_equations.block_equations import StateEquation, from_fraction
from lattice_filtration_equations.block_inverse import (
    BlockBehavior, fir_test_horizon, presentation, residual_chain, terminal_reach,
)
from lattice_filtration_equations.stream_equations import StreamBank
from lattice_filtration_equations.stream_synthesis import ArithmeticBehavior


def solve(a, b, words):
    """Integer recurrence for b y = A x. Return None at the first failure."""
    y = []
    for i in range(len(words)):
        block = []
        for j in range(a[0].rows):
            v = sum(int(c[j, k])*x for lag, c in enumerate(a[:i+1])
                    for k, x in enumerate(words[i-lag]))
            v -= sum(c*y[i-lag][j] for lag, c in enumerate(b[1:i+1], 1))
            q, r = divmod(v, b[0])
            if r:
                return None
            block.append(q)
        y.append(block)
    return y


class InverseTests(TestCase):
    def test_return_and_reconstruction(self):
        random = Random(397)
        for s, m in ((1, 2), (2, 1), (2, 2), (1, 3), (3, 2), (2, 3)):
            for b in ((2, -1), (-4, 2), (3,)):
                a = tuple(Matrix(s, m, [random.randint(-2, 2) for _ in range(m*s)])
                          for _ in range(2))
                code = BlockBehavior.from_fraction(a, b)
                self.assertEqual(code.ratio, stable_index(a, b))
                original = from_fraction(a, b)
                rebuilt = code.synthesize()
                self.assertEqual(rebuilt.C.rows if rebuilt else 0, code.channels)
                chain = residual_chain(a, b)
                self.assertEqual(len(chain), code.cutoff+2)
                self.assertEqual(chain[-2], chain[-1])
                for earlier, later in zip(chain, chain[1:]):
                    self.assertEqual(hermite_normal_form(earlier.row_join(later)), later)
                for j in range(m):
                    x = [list(map(int, c.col(j))) for c in code.polynomial]
                    y = solve(a, b, x+[[0]*m]*max(len(a), len(b)))
                    self.assertIsNotNone(y)
                    self.assertFalse(any(any(row) for row in y[len(x):]))
                for n in {1, 2, code.cutoff+1, code.cutoff+3}:
                    k = code.lattice(n)
                    self.assertEqual(k, acceptance_lattice(original.observation(n)))
                    self.assertEqual(k.det(), code.index(n))
                    self.assertEqual(k.det(), fraction_index(a, b, n))
                    self.assertEqual(k, acceptance_lattice(rebuilt.observation(n))
                                     if rebuilt else eye(m*n))
                    for j in range(k.cols):
                        x = [tuple(map(int, k[i:i+m, j])) for i in range(0, k.rows, m)]
                        self.assertTrue(code.accepts(x))
                        self.assertIsNotNone(solve(a, b, x))

    def test_long_plateau_three_inputs(self):
        # Dense coupled rows. Eliminate on the joint head and residual
        # image, then reduce the character relations before taking Smith.
        a = (Matrix([[-3, 4, 3], [4, -3, -2], [-4, -4, -2]]),
             Matrix([[4, 1, 0], [-4, -3, 2], [4, 4, 3]]),
             Matrix([[0, 2, 3], [1, -1, 0], [0, -1, -2]]))
        b = (2, -3, 1)
        code = BlockBehavior.from_fraction(a, b)
        self.assertEqual((code.cutoff, code.ratio, code.channels), (7, 8, 3))
        self.assertEqual([code.index(n) for n in range(8)], [4**n for n in range(8)])
        self.assertEqual(code.index(8), 8*4**7)
        original, rebuilt = from_fraction(a, b), code.synthesize()
        for n in (7, 8, 10):
            lattice = acceptance_lattice(original.observation(n))
            self.assertEqual(code.lattice(n), lattice)
            self.assertEqual(acceptance_lattice(rebuilt.observation(n)), lattice)

    def test_tilted_boundary_and_hidden_registers(self):
        a = (Matrix([[2, 2], [0, 0]]), Matrix([[0, 0], [1, -1]]))
        code = BlockBehavior.from_fraction(a, (4,))
        self.assertEqual(code.polynomial[0], Matrix([[4, 1], [0, 1]]))
        self.assertEqual(code.boundary, Matrix([[2, 1], [0, 1]]))
        self.assertEqual([code.index(n) for n in range(5)], [1, 2, 8, 32, 128])
        eq = code.synthesize()
        for u, v in product(product(range(4), repeat=2), repeat=2):
            passed = (u[0]-u[1]) % 4 == 0 and (v[0]+v[1]) % 2 == 0
            self.assertEqual(code.accepts([u, v]), passed)
            out = eq.run([u, v]).outputs
            self.assertEqual(all(c.is_Integer for y in out for c in y), passed)
        self.assertTrue(code.accepts([(2, 0)]))
        self.assertFalse(code.accepts([(2, 0), (0, 0)]))
        self.assertTrue(any(not x.is_Integer for x in eq.run([(2, 0)]).states[-1]))
        self.assertTrue(code.equivalent(BlockBehavior.from_equation(eq)))

    def test_equivalence_inclusion_and_far_failure(self):
        now = BlockBehavior((diag(2, 1),), eye(0))
        later = BlockBehavior((diag(2, 1),), eye(2))
        self.assertTrue(now.contained_in(later))
        self.assertFalse(later.contained_in(now))
        self.assertFalse(now.equivalent(later))
        # Equal index sequence, same boundary and same first image.
        twist = BlockBehavior((diag(2, 1),)+(zeros(2),)*7+(Matrix([[0, 1], [0, 0]]),),
                              eye(0))
        self.assertEqual(twist.lattice(8), now.lattice(8))
        self.assertNotEqual(twist.lattice(9), now.lattice(9))
        self.assertFalse(twist.contained_in(now))
        self.assertFalse(now.contained_in(twist))
        # Change of basis by a polynomial matrix with power-series inverse.
        p = diag(2, 1)
        same = BlockBehavior((p*Matrix([[1, 1], [0, -1]]), p*diag(1, 2)), now.lattice(2))
        self.assertTrue(now.equivalent(same))
        self.assertTrue(same.equivalent(now))
        self.assertEqual(same.lattice(1), now.lattice(1))
        self.assertTrue(now.accepts([]))
        self.assertEqual(now.lattice(0), eye(0))

    def test_plateau_is_not_enough(self):
        a = (zeros(1, 2),)*4+(Matrix([[1, 1]]),)
        delayed = BlockBehavior.from_fraction(a, (2,))
        free = BlockBehavior.from_fraction((zeros(1, 2),), (2, -1))
        self.assertEqual([delayed.index(n) for n in range(6)], [1, 1, 1, 1, 1, 2])
        self.assertEqual(delayed.cutoff, 4)
        self.assertIsNone(free.synthesize())
        self.assertTrue(delayed.contained_in(free))
        self.assertFalse(free.contained_in(delayed))
        self.assertFalse(delayed.accepts([(0, 1)]*5))

    def test_scalar_crosscheck_and_redundant_presentation(self):
        for bank in (StreamBank(((2,), (0, 1)), (4,)),
                     StreamBank(((1,),), (4, -4, 1)),
                     StreamBank(((2,),), (6, -5, 1))):
            old = ArithmeticBehavior.from_bank(bank)
            a = tuple(Matrix([c[i] if i < len(c) else 0 for c in bank.numerators])
                      for i in range(max(map(len, bank.numerators))))
            code = BlockBehavior.from_fraction(a, bank.denominator)
            self.assertEqual(code.channels, old.channels)
            for n in range(1, 6):
                basis = Matrix(old.lattice(n).basis)
                self.assertEqual(code.lattice(n), hermite_normal_form(basis))
        eq = StateEquation([[Fraction(1, 2)]], [[1, -1]], [[Fraction(1, 3)]], [[0, 1]])
        self.assertTrue(from_fraction(*presentation(eq)).same_transfer(eq))
        a = (Matrix([[1, 0]]),)
        plain = BlockBehavior.from_fraction(a, (2,))
        redundant = BlockBehavior.from_fraction((2*a[0], -a[0]), (4, -2))
        self.assertTrue(plain.equivalent(redundant))

    def test_terminal_saturation(self):
        eq = StateEquation(Matrix([[0, 3], [-2, 1]])/2, Matrix([[1], [-1]])/6,
                           Matrix([[-1, -2]])/2, [[0]])
        self.assertEqual(terminal_reach(eq).lattice(100), eye(2))
        strict = terminal_reach(eq, internal=True)
        self.assertEqual(strict.lattice(100).det(), 3)
        for model in (eq, StateEquation(diag(2, Rational(1, 2)), eye(2)/2, eye(2), eye(2)),
                      from_fraction((eye(2),), (2,))):
            for ext, internal in product([True, False], repeat=2):
                basis = 3*eye(model.B.cols)
                kw = dict(external=ext, internal=internal, input_basis=basis)
                cert = terminal_reach(model, **kw)
                self.assertEqual(cert.chain[-1], cert.chain[-2])
                for n in range(cert.cutoff+4):
                    self.assertEqual(cert.lattice(n), model.reachable_grid(n, terminal=True, **kw))

    def test_sharp_fir_bound(self):
        for m, h, p, a in [(1, 2, 2, 3), (2, 1, 3, 2), (3, 2, 2, 1)]:
            q = p**a
            n = fir_test_horizon(m, h, q)
            self.assertEqual(n, 1 + a*m*h)
            head = zeros(m)
            head[:-1, 1:] = eye(m-1)
            head[-1, 0] = p
            taps = (head,) + (zeros(m),)*(h-1) + (eye(m),)
            eq = from_fraction(taps, (q,))
            code = BlockBehavior.from_fraction(taps, (q,))
            self.assertEqual(code.ratio, q**m)
            # q^(m-1) times p^(a-1) is the strict early ratio.
            for k in range(1, n):
                self.assertEqual(code.index(k), (q**m//p)**k)
            self.assertEqual(code.index(n), q**m * code.index(n-1))
            self.assertEqual(code.lattice(n), acceptance_lattice(eq.observation(n)))
            self.assertEqual(fir_test_horizon(m, h, 5*q), n)
        self.assertEqual(fir_test_horizon(3, 9, 1), 1)
        for args in [(0, 1, 2), (1, -1, 2), (1, 1, -1), (1, 1, True)]:
            with self.assertRaises(ValueError):
                fir_test_horizon(*args)

    def test_binary_two_tap_exhaustion(self):
        # A truth table on all 64 three-tick binary inputs, computed by
        # parity only. Use its bit mask as a complete domain identifier.
        from lattice_filtration_equations.block_characters import postmix

        words = tuple(product(range(2), repeat=6))
        rows = tuple(product(range(2), repeat=4))
        masks = {}
        for a, b, c, d in rows:
            masks[a, b, c, d] = sum(
                1 << j for j, w in enumerate(words) if all(
                    (a*w[i] + b*w[i+1] + (c*w[i-2] + d*w[i-1] if i else 0)) % 2 == 0
                    for i in (0, 2, 4)))
        systems = {}
        for first, second in product(rows, repeat=2):
            key = masks[first] & masks[second]
            h = Matrix([first, second])
            systems.setdefault(key, (h[:, :2], h[:, 2:]))
        self.assertEqual(len(systems), 21)
        n = fir_test_horizon(2, 1, 2)
        for mask, a in systems.items():
            code = BlockBehavior.from_fraction(a, (2,))
            least = 0 if mask == 2**64-1 else 1 if mask in masks.values() else 2
            self.assertEqual(code.channels, least)
            fitted = code.synthesize()
            if fitted:
                for j, w in enumerate(words):
                    readings = fitted.run([w[:2], w[2:4], w[4:]]).outputs
                    self.assertEqual(all(v.is_Integer for y in readings for v in y),
                                     bool(mask & (1 << j)))
        # A tempting two-tick compression loses the third-tick constraint.
        q = from_fraction((diag(0, 1), Matrix([[0, 1], [1, 0]])), (2,))
        for k, expected in [(2, False), (n, True)]:
            u = postmix(q.observation(k), 2)
            thin = StateEquation(q.A, q.B, u*q.C, u*q.D)
            self.assertEqual(acceptance_lattice(q.observation(k)),
                             acceptance_lattice(thin.observation(k)))
            self.assertEqual(BlockBehavior.from_equation(q).equivalent(
                BlockBehavior.from_equation(thin)), expected)

    def test_invalid_certificates(self):
        for p, k in [((eye(2),), diag(2, 1)), ((zeros(2),), eye(0)),
                     ((2*eye(2),), diag(1, 1, 2, 1)), ((eye(2),), eye(1)),
                     ((eye(2)/2,), eye(0)), ((eye(2), zeros(3)), eye(0))]:
            with self.assertRaises(ValueError):
                BlockBehavior(p, k)
        for b in [(), (0, 1), (1.0,), (True,), ('2',)]:
            with self.assertRaises(ValueError):
                BlockBehavior.from_fraction((eye(2),), b)
        code = BlockBehavior((eye(2),), eye(0))
        for word in [[(1,)], [(1, '2')], [(1.0, 2)], [(1, True)]]:
            with self.assertRaises(ValueError):
                code.accepts(word)
        with self.assertRaises(ValueError):
            code.equivalent(BlockBehavior((eye(1),), eye(0)))
