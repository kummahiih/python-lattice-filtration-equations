from collections import defaultdict
from itertools import product
import unittest

from sympy import Matrix, ZZ, rem, symbols
from sympy.matrices.normalforms import smith_normal_form

from lattice_filtration_equations.ternary_fourier import (
    POINTS, graph_plane, left_plane, next_frequencies, normalization,
    plane_keys, probe_level, probe_matrices, right_plane, square_coefficients,
)


def point(r, value=(1, 0)):
    return tuple(value if s == r else (0, 0) for s in POINTS)


def linear(u, v, a, b):
    return tuple((a*x+b*y) % 3 for x, y in zip(u, v))


def apply_rows(x, v):
    return tuple(sum(a*b for a, b in zip(row, v)) % 3 for row in x)


def expand(z):
    a, b = z
    return 3*(a-2*b), 3*(2*a-b)


class TernaryFourierTests(unittest.TestCase):
    def test_ordered_frames_matching_and_covariance(self):
        # Recover planes from actual vector sets, independently of exterior coordinates.
        vectors = tuple(product(range(3), repeat=4))
        left, right = defaultdict(list), defaultdict(list)
        for u, v in product(vectors, repeat=2):
            x = (u, v)
            y = tuple(zip(u, v))
            span = frozenset(linear(u, v, *s) for s in POINTS)
            if len(span) < 9:
                self.assertEqual(left_plane(x), (0, None))
                self.assertEqual(right_plane(y), (0, None))
                continue
            right[span].append((u, v))
            kernel = frozenset(z for z in vectors if apply_rows(x, z) == (0, 0))
            left[kernel].append(x)
        self.assertEqual(left.keys(), right.keys())
        self.assertEqual(len(left), 130)
        gl = [(a, b, c, d, (1 if (a*d-b*c) % 3 == 1 else -1))
              for a, b, c, d in product(range(3), repeat=4) if (a*d-b*c) % 3]
        self.assertEqual(len(gl), 48)
        keys = set()
        for plane, bases in left.items():
            x, y = bases[0], right[plane][0]
            ls, key = left_plane(x)
            rs, other_key = right_plane(tuple(zip(*y)))
            self.assertEqual(key, other_key)
            keys.add(key)
            # Complete by choosing actual preimages of the two outer axes.
            u, v = (next(z for z in vectors if apply_rows(x, z) == axis)
                    for axis in ((1, 0), (0, 1)))
            det = int(Matrix([u, *y, v]).det()) % 3
            self.assertIn(det, (1, 2))
            self.assertEqual(ls*rs, (0, 1, -1)[det])
            for pair, sign, group, read in (
                    (x, ls, bases, left_plane),
                    (y, rs, right[plane], lambda rows: right_plane(tuple(zip(*rows))))):
                reached = set()
                for a, b, c, d, chi in gl:
                    changed = linear(*pair, a, b), linear(*pair, c, d)
                    reached.add(changed)
                    self.assertEqual(read(changed), (chi*sign, key))
                self.assertEqual(reached, set(group))
        self.assertEqual(len(keys), 130)
        self.assertEqual(keys, set(plane_keys()))

    def test_conjugation_positive_trace_and_all_frequencies(self):
        # An independent polynomial calculation. Collapse the free block by
        # orthogonality instead of repeating the 81-term trace loop.
        w = symbols("w")
        p = {r: (i*i-2, 5-2*i) for i, r in enumerate(POINTS)}
        q = {y: sum((a+b*w**2)*w**(y[0]*i+y[1]*j)
                    for (i, j), (a, b) in p.items()) for y in POINTS}
        expected = {}
        for y in POINTS:
            for v in range(3):
                z = rem(q[y]*w**v, w*w+w+1, w)
                expected[y, v] = int(z.coeff(w, 0)), int(z.coeff(w, 1))
        table = next_frequencies(p.values())
        self.assertEqual(len(table), 729)
        for ((a, b, _), (c, d, v)), value in table.items():
            ref = (0, 0) if c or d else expected[(-a % 3, -b % 3), v]
            self.assertEqual(value, ref)
        compact, raw = square_coefficients(iter(p.values()))
        for y in POINTS:
            sign, k = graph_plane(y)
            self.assertEqual(compact[k], tuple(sign*t for t in expected[y, 0]))
        self.assertEqual(raw, {k: expand(z) for k, z in compact.items()})

    def test_phase_and_boundary_factor(self):
        sign, k = graph_plane((1, 0))
        self.assertEqual((sign, k), (1, (0, 1, 0, 1, 0, 0)))
        compact, raw = square_coefficients(point((1, 0), (1, 1)))
        self.assertEqual(compact[k], (1, 1))
        self.assertEqual(raw[k], (-3, 3))
        gamma = normalization()
        self.assertEqual(gamma.apply(raw[k]), compact[k])
        self.assertNotEqual(gamma.apply(tuple(-x for x in raw[k])), compact[k])
        self.assertNotEqual(gamma.apply(tuple(3*x for x in raw[k])), compact[k])
        self.assertEqual(square_coefficients(point((1, 0)))[0][k], (0, 1))
        self.assertEqual(square_coefficients(point((0, 0), (0, 1)))[0][k], (-1, -1))

    def test_all_point_data_and_invisible_matched_test(self):
        visible = {graph_plane(y)[1] for y in POINTS}
        self.assertEqual(len(set(plane_keys()) - visible), 121)
        hidden = (0, 0, 1, 0, 0, 0)
        # Right function supported on span(e0,e3), left function zero.
        # Pair with the corresponding signed matched plane test.
        total = 0
        for a, b, c, d in product(range(3), repeat=4):
            sign, k = right_plane(((a, b), (0, 0), (0, 0), (c, d)))
            if k == hidden:
                total += sign*sign
        self.assertEqual(total, 48)
        for r in POINTS:
            compact, raw = square_coefficients(point(r))
            self.assertEqual({k for k, z in compact.items() if z != (0, 0)}, visible)
            self.assertEqual(compact[hidden], (0, 0))
            self.assertEqual(raw, {k: expand(z) for k, z in compact.items()})
        for sums in square_coefficients(((0, 0),)*9):
            self.assertEqual(set(sums.values()), {(0, 0)})

    def test_integral_source_and_norm(self):
        gamma = normalization()
        cert = gamma.cleared()
        self.assertTrue(cert.verifies(gamma))
        self.assertEqual((cert.numerator, cert.denominator), (((-1, 2), (-2, 1)), 9))
        level = gamma.integral_source()
        self.assertTrue(level.verify())
        self.assertEqual(level.index, 27)
        residues = {tuple(x % 9 for x in expand(z)) for z in product(range(9), repeat=2)}
        self.assertEqual(len(residues), 3)
        for a, b in product(range(9), repeat=2):
            self.assertEqual(level.level.label((a, b)) == (0, 0), (a, b) in residues)
            c, d = expand((a, b))
            self.assertEqual(c*c-c*d+d*d, 27*(a*a-a*b+b*b))
            self.assertEqual(gamma.apply((c, d)), (a, b))

    def test_probe_smith_and_congruence_filtration(self):
        compact, raw = map(Matrix, probe_matrices())
        # Independent 9 by 9 character table with each entry in two rows.
        roots = ((1, 0), (0, 1), (-1, -1))
        self.assertEqual(compact, Matrix([[roots[(a*c+b*d) % 3][k] for c, d in POINTS]
                                          for a, b in POINTS for k in range(2)]))
        self.assertEqual(raw, Matrix.diag(*([Matrix([[3, -6], [6, -3]])]*9))*compact)
        for is_raw, matrix, factors, indices in (
                (False, compact, [1]*3+[3]*5+[9], (27, 3**11, 3**20)),
                (True, raw, [3]+[9]*5+[27]*3, (1, 3, 3**7))):
            self.assertEqual(list(smith_normal_form(matrix, domain=ZZ).diagonal()), factors)
            last = Matrix.eye(9)
            for m, index in zip((3, 9, 27), indices):
                level = probe_level(m, expanded=is_raw)
                h = Matrix(level.kernel)
                self.assertTrue(all(x.is_integer for x in last.inv()*h))
                self.assertTrue(all(x % m == 0 for x in matrix*h))
                self.assertEqual(abs(h.det()), index)
                last = h
            self.assertEqual(probe_level(5, expanded=is_raw).order, 5**9)
        self.assertEqual(probe_level(3, expanded=True).label((1,)+(0,)*8), (0,)*9)
        self.assertNotEqual(probe_level(3).label((1,)+(0,)*8), (0,)*9)

    def test_bad_shapes_residues_and_coefficients(self):
        for bad in ((), ((0, 1),)*8, ((0, 1),)*10, ((1,),)*9,
                    ((0, 0.0),)*9, ((True, 1),)*9):
            with self.assertRaises(ValueError):
                square_coefficients(bad)
        for bad in (-1, 3, 1.0, False):
            with self.assertRaises(ValueError):
                graph_plane((0, bad))
        with self.assertRaises(ValueError):
            left_plane(((0, 1),)*4)
        with self.assertRaises(ValueError):
            right_plane(((0, 1, 2, 0),)*2)
        for m in (1, 0, -3, 3.0, True):
            with self.assertRaises(ValueError):
                probe_level(m)
        with self.assertRaises(ValueError):
            probe_level(3, expanded=1)


if __name__ == "__main__":
    unittest.main()
