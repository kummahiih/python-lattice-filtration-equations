"""DSP V. Direct residue boxes, fraction recurrences and geometric certificates."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from sympy import Matrix, Rational, diag, eye, zeros

from lattice_filtration_equations.block_characters import (
    acceptance_lattice, block_convolution, block_width, fraction_index,
    matrix_fraction_index, postmix, stable_index, terminal_bank,
)
from lattice_filtration_equations.block_equations import StateEquation, from_fraction
from lattice_filtration_equations.general_flag_control import certify_general_flag
from lattice_filtration_equations.glue_extension import Enlargement
from lattice_filtration_equations.shifted_sections import adapted_smith
from lattice_filtration_equations.transformations import Lattice


def residues(a, b, x):
    """Solve b*y=A*x directly in time, taking fractions only at the end."""
    s, m = a[0].shape
    y = []
    for i in range(len(x)//m):
        row = []
        for j in range(s):
            v = sum(int(c[j, k])*x[(i-h)*m+k] for h, c in enumerate(a[:i+1])
                    for k in range(m))
            feedback = sum(c*y[i-h][j] for h, c in enumerate(b[1:i+1], 1))
            row.append(F(v-feedback, b[0]))
        y.append(row)
    return tuple(c % 1 for row in y for c in row)


def brute_width(basis, m, q):
    """Enumerate characters modulo q and the image of J plus pW."""
    columns = zip(*basis.tolist())
    columns = [tuple(map(int, col)) for col in columns]
    w = {v for v in product(range(q), repeat=basis.rows)
         if all(sum(x*y for x, y in zip(v, col)) % q == 0 for col in columns)}
    assert len(w) == basis.det()  # q is a sufficient denominator
    shifted = {v[m:] + (0,)*m for v in w}
    assert shifted <= w
    ranks = []
    for p in (2, 3):
        span = {tuple((x+p*y) % q for x, y in zip(u, v)) for u in shifted for v in w}
        ranks.append(next(i for i in range(basis.rows+1) if p**i * len(span) == len(w)))
    return max(ranks)


def rows(matrix):
    return tuple(tuple(map(int, r)) for r in matrix.tolist())


class BlockCharacterTests(TestCase):
    def test_exact_residue_boxes(self):
        for a, b in (
            ((diag(3, 0), diag(0, 2)), (6,)),
            ((Matrix([[1, 1]]), Matrix([[1, 0]])), (2, -1)),
            ((Matrix([[0, 2], [0, -4], [0, 0]]),), (-2, 1)),
            ((diag(0, 0),), (2, 2)),
            ((Matrix([[1, 0], [1, 1]]),), (2,)),
        ):
            n = 2
            q = abs(b[0])**n if len(b) > 1 else b[0]
            t = from_fraction(a, b).observation(n)
            k = acceptance_lattice(t)
            width = brute_width(k, 2, q)
            self.assertEqual(block_width(k, 2), width)
            taps = terminal_bank(k, 2)
            self.assertEqual(taps[0].shape, (width, 2))
            self.assertEqual(acceptance_lattice(block_convolution(taps, n)), k)
            self.assertTrue(all(0 <= x < 1 for h in taps for x in h))
            out = postmix(t, 2)
            self.assertEqual(out.rows, width)
            self.assertEqual(acceptance_lattice(diag(out, out)*t), k)
            inv = k.inv()
            image = set()
            for word in product(range(q), repeat=4):
                obs = residues(a, b, word)
                image.add(obs)
                self.assertEqual(not any(obs), all(x.is_Integer for x in inv*Matrix(word)))
            self.assertEqual(len(image), k.det())
            self.assertEqual(fraction_index(a, b, n), len(image))

    def test_determinantal_growth(self):
        # Singular, tall, wide, redundant geometric factors, content, dead ends.
        mixed = (Matrix([[4, 0], [0, 2], [0, 0]]), Matrix([[0, 0], [1, 0], [0, 1]]))
        for a, b, d in (
            (mixed, (8,), 64),
            ((diag(3, 0), diag(0, 2)), (6,), 6),
            ((Matrix([[2, 1, 1], [4, 2, 2]]),), (2, -1), 2),
            ((diag(2, 3), diag(-1, -1)), (6, -5, 1), 6),
            ((diag(-6, -9), diag(3, 3)), (-18, 15, -3), 6),
            ((diag(0, 0),), (17, -1), 1),
            ((diag(2, 4),), (4,), 2),
            ((diag(1, 1),), (4,), 16),
            ((zeros(1, 2),)*4 + (Matrix([[0, 1]]),), (2,), 2),
        ):
            self.assertEqual(stable_index(a, b), d)
            eq = from_fraction(a, b)
            prev = 1
            ratios = []
            for n in range(1, 7):
                index = acceptance_lattice(eq.observation(n)).det()
                self.assertEqual(index, fraction_index(a, b, n))
                ratios.append(int(index/prev))
                prev = index
            self.assertTrue(all(y % x == 0 for x, y in zip(ratios, ratios[1:])))
            self.assertEqual(ratios[-1], d)
        self.assertEqual(ratios, [1, 1, 1, 1, 2, 2])

    def test_matrix_fractions_and_transpose_width(self):
        # Multiplication order matters. Compare to the direct rational solves.
        a = (diag(2, 0), Matrix([[0, 0], [1, 0]]))
        b = (Matrix([[4, 1], [0, 2]]), Matrix([[0, 1], [1, 1]]))
        for n in range(1, 5):
            ta, tb = block_convolution(a, n), block_convolution(b, n)
            self.assertEqual(matrix_fraction_index(a, b, n),
                             acceptance_lattice(tb.inv()*ta).det())
            self.assertEqual(matrix_fraction_index(a, b, n, right=True),
                             acceptance_lattice(ta*tb.inv()).det())
            k = acceptance_lattice(ta/4)
            l = acceptance_lattice(block_convolution((c.T for c in a), n)/4)
            self.assertEqual(k.det(), l.det())
            if n > 1:
                self.assertNotEqual(k, l)
                self.assertEqual((block_width(k, 2), block_width(l, 2)), (2, 1))
        with self.assertRaises(ValueError):
            matrix_fraction_index(a, (diag(2, 0),), 2)

    def test_postmix_preserves_domain_not_numbers(self):
        eq = from_fraction((diag(3, 0), diag(0, 2)), (6,)).minimal()
        blend = postmix(eq.observation(2), 2)
        mixed = StateEquation(eq.A, eq.B, blend*eq.C, blend*eq.D)
        self.assertEqual((eq.registers, mixed.registers, mixed.C.rows), (1, 1, 1))
        self.assertTrue(all(x.is_Integer and x for x in blend))
        for word in product(range(6), repeat=4):
            blocks = (word[:2], word[2:])
            x, y = eq.run(blocks), mixed.run(blocks)
            self.assertEqual(x.states, y.states)
            self.assertEqual(y.outputs, tuple(blend*v for v in x.outputs))
            self.assertEqual(all(c.is_Integer for v in x.outputs for c in v),
                             all(c.is_Integer for v in y.outputs for c in v))
        # A horizon-one mixer may discard the entire delayed condition.
        early = postmix(eq.observation(1), 2)
        self.assertNotEqual(acceptance_lattice(diag(early, early)*eq.observation(2)),
                            acceptance_lattice(eq.observation(2)))
        self.assertEqual(postmix(eye(2), 2).shape, (0, 2))

    def test_two_ticks_mix_time_and_obstruct_a_shared_frame(self):
        a = (Matrix([[4, 0], [0, 2], [0, 0]]), Matrix([[0, 0], [1, 0], [0, 1]]))
        k = acceptance_lattice(block_convolution(a, 2)/8)
        e = eye(4)
        b = Matrix.hstack(2*e[:, 2], 2*e[:, 0]-e[:, 3], 4*e[:, 3], 8*e[:, 1])
        self.assertEqual(abs((k.inv()*b).det()), 1)
        self.assertTrue(all(x.is_Integer for x in k.inv()*b))
        flag = certify_general_flag(Lattice('K', rows(b.T*b)), rows(e), (0, 1, 2, 3, 4))
        self.assertEqual([q.det_squared for q in flag.quotients], [4, 5, F(64, 5), 64])
        # Section sum in physical coordinates, with the mixed generator adjoined.
        pure = diag(8, 8, 2, 4)
        glued = Enlargement.from_generators(Lattice("pure", rows(pure.T*pure)),
                                             "full", 4, [(1, 0, 0, -1)])
        self.assertEqual(len(glued.glue()), 4)
        self.assertEqual(acceptance_lattice((pure*Matrix(glued.basis)).inv()), k)
        # Reorder into last tick first to use CCXVII's prefix convention.
        right = b[[2, 3, 0, 1], [0, 2, 1, 3]]
        local = adapted_smith(rows(e), rows(e), rows(right), 2, (0, 2, 4))
        self.assertEqual(local.defects(1), (0, 1))
        self.assertIsNone(local.local_frame)
        self.assertIsNone(local.integral_frame)

    def test_contracts_and_basis_changes(self):
        k = diag(4, 2, 2, 2)
        change = eye(4)
        change[3, 0] = -3
        self.assertEqual(block_width(k, 2), block_width(k*change, 2))
        self.assertEqual(acceptance_lattice(block_convolution(terminal_bank(k*change, 2), 2)), k)
        for b, m in ((diag(1, 1, 2, 1), 2), (eye(3), 2), (zeros(2), 2),
                     (eye(2)/2, 1), (eye(2), True)):
            with self.assertRaises(ValueError):
                terminal_bank(b, m)
        for t in (eye(3), diag(1, 2, 3, 4), Matrix([[0, 1, 2, 3]])):
            with self.assertRaises(ValueError):
                postmix(t, 2)
        for bad in (True, "1/2", 0.5):
            with self.assertRaises(ValueError):
                acceptance_lattice([[bad]])
        for f in (stable_index, lambda a, b: fraction_index(a, b, 2)):
            for a, b in (((eye(2),), (0, 1)), ((eye(2), eye(3)), (1,)),
                         ((eye(2)/2,), (1,)), ((eye(2),), (Rational(1, 2),))):
                with self.assertRaises(ValueError):
                    f(a, b)
