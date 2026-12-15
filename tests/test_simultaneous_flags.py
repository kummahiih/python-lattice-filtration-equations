from fractions import Fraction as Q
from math import gcd
import unittest

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.arithmetic_flag_control import direction_count
from lattice_filtration_equations.chain_gauge import KernelPath
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.one_prime_flags import control_middle_line
from lattice_filtration_equations.path_lattices import example as two_identities
from lattice_filtration_equations.simultaneous_flags import example, simultaneous_line, ternary_gauss
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


SQUARE = Lattice("square", ((1, 0), (0, 1)))
LINE = MeasuredSet("line", ("x",), (1,))
PLANE = MeasuredSet("plane", ("u", "v"), (1, 1))


def route(f, g, c=1):
    return KernelPath(c, (WeightedKernel(LINE, PLANE, ((f[0],), (f[1],))),
                          WeightedKernel(PLANE, LINE, (g,))))


def brute(result, total):
    """Ambient HNF search with actual flags and rank-one conjugations."""
    ops = []
    for p, limit in result.limits:
        for path in result.paths:
            f, g = (Matrix(x.operator) for x in path.steps)
            for column in range(f.cols):
                for row in range(g.rows):
                    op = Q(p)**limit * path.coefficient * f[:, column]*g[row, :]
                    ops.append((p, op))
    answers = []
    gram = Matrix(result.base.target.gram)
    for a in range(1, total+1):
        if total % a:
            continue
        for b in range(a):
            h = Matrix([[a, b], [0, total//a]])
            hi = h.inv()
            if any(z.q % p == 0 for p, op in ops for z in hi*op*h):
                continue
            metric = h.T*gram*h
            flag = rational_filtration(tuple(tuple(map(Q, r)) for r in metric.tolist()))
            if len(flag) == 3:
                x, y = h*Matrix(flag[1].basis[0])
                if x*result.direction[1] == y*result.direction[0]:
                    answers.append(h)
    return answers


class SimultaneousFlagsTest(unittest.TestCase):
    def test_a_growing_gap_and_uniqueness(self):
        for primes, index in (((2,), 3), ((2, 3), 5), ((2, 3, 5), 7),
                              ((2, 3, 5, 7), 11), ((2, 3, 5, 7, 11), 13)):
            result = example(reversed(primes))
            self.assertEqual(result.precisions, tuple((p, 0) for p in primes))
            self.assertEqual(result.geometric_minimum, 2)
            self.assertEqual(result.index, index)
            self.assertEqual(result.count_relative(index), 1)
            self.assertEqual(brute(result, index), [Matrix.diag(1, index)])
            for j in range(1, index):
                self.assertEqual(result.count_relative(j), 0)

    def test_sharp_jacobsthal_gaps_over_a_whole_period(self):
        for primes, period, largest_gap in (((2, 3), 6, 3), ((2, 3, 5), 30, 5)):
            answer = example(primes)
            gaps = []
            for n in range(2, period+2):
                plane = Lattice("vary metric", (((n-1)**2, 0), (0, 1)))
                result = simultaneous_line(plane, (1, 0), *answer.paths, limits=answer.limits)
                self.assertEqual(result.geometric_minimum, n)
                expected = next(m for m in range(n, n+period) if gcd(m, period) == 1)
                self.assertEqual(result.relative_index, expected)
                gaps.append(expected-n)
            self.assertEqual(max(gaps), largest_gap)

    def test_all_ambient_hnfs_and_nonprimitive_realizations(self):
        result = example()
        for m in range(1, 26):
            self.assertEqual(result.count_relative(m), len(brute(result, m)))
        # Every primitive candidate at 20 fails at 2. All survivors
        # have a nontrivial horizontal multiplier.
        self.assertEqual(brute(result, 20), [Matrix([[2, 0], [0, 10]]),
                                             Matrix([[4, 0], [0, 5]]),
                                             Matrix([[4, 3], [0, 5]])])

    def test_nontrivial_intersection_and_ambient_metric(self):
        nil = route((1, -1), (Q(1, 6), Q(1, 6)))
        result = simultaneous_line(SQUARE, (1, 1), nil, limits=((3, 0), (2, 0)))
        self.assertEqual(result.base.matrix, ((6, 5), (0, 1)))
        self.assertEqual(result.base.source.gram, ((36, 30), (30, 26)))
        self.assertEqual((result.base_index, result.geometric_minimum,
                          result.relative_index, result.index), (6, 4, 5, 30))
        self.assertEqual(result.inclusion.matrix, ((30, 11), (0, 1)))
        self.assertTrue(result.base.is_isometric_embedding)
        for total in range(1, 31):
            found = brute(result, total)
            self.assertEqual(len(found), int(total == 30))
            if found:
                self.assertEqual(found[0], hermite_normal_form(Matrix(result.inclusion.matrix)))
        same = simultaneous_line(SQUARE, (-1, -1), nil, limits=((2, 0), (3, 0)))
        self.assertEqual(same, result)

    def test_one_prime_matches_the_previous_optimizer(self):
        for p in (2, 3, 5):
            for depth in (1, 2, 3):
                paths = two_identities(p, depth)
                for v in ((0, 1), (1, 0), (-1, 1), (1, 2)):
                    one = control_middle_line(p, SQUARE, v, *paths)
                    many = simultaneous_line(SQUARE, v, *paths, limits=((p, None),))
                    self.assertEqual(one.inclusion, many.inclusion)
                    self.assertEqual(many.precisions, ((p, one.line_precision),))
                    self.assertEqual(many.bounds, ((p, one.bound),))

    def test_positive_precision_and_negative_step_limits(self):
        x = route((0, 1), (2, 1), 6)
        result = simultaneous_line(SQUARE, (1, 0), x, limits=((2, -1), (3, -1)))
        self.assertEqual(result.precisions, ((2, 1), (3, 0)))
        self.assertEqual(result.index, 2)
        for m in (2, 3, 4, 6, 12, 24):
            self.assertEqual(result.count_relative(m), len(brute(result, m)))

    def test_empty_support_recovers_planar_formula(self):
        gram = Lattice("skew", ((2, Q(-1, 2)), (Q(-1, 2), 3)))
        result = simultaneous_line(gram, (1, -1), route((0, 1), (1, 1), 0),
                                   limits=((2, -2), (5, 0)))
        self.assertEqual(result.precisions, ((2, None), (5, None)))
        self.assertEqual(result.bounds, result.precisions)
        for m in range(1, 34):
            self.assertEqual(result.count_relative(m), direction_count(gram, (1, -1), m))

    def test_joint_residues_and_other_prime_factors(self):
        # Independent direct test of the two triangular basis conditions.
        answer = example()
        for m in (60, 120, 180, 252, 450, 900):
            count = 0
            for k in range(1, m+1):
                if m % k or k*k >= m:
                    continue
                for b in range(k):
                    # T(x,y) = (0,x+y). Coordinates in ((k,0),(b,m/k)).
                    ell = m//k
                    entries = (-Q(b, ell), -Q(b*(b+ell), m), Q(k, ell), Q(b+ell, ell))
                    count += all(gcd(6, x.denominator) == 1 for x in entries)
            self.assertEqual(answer.count_relative(m), count)

    def test_gauss_middle_and_input_are_distinct(self):
        from lattice_filtration_equations.gauss_domains import GaussStep, certified_domain
        from lattice_filtration_equations.matrix_gauss import GaussScale, PrimePlace
        scale = GaussScale((PrimePlace(3, 1),), 1)
        self.assertEqual(scale.raw(), (1, 2))
        step = GaussStep(scale)
        self.assertEqual(certified_domain((step, step)).profile.index, 9)
        result = ternary_gauss()
        self.assertEqual(result.base_index, 3)
        self.assertEqual(result.base.target.gram, ((2, -1), (-1, 2)))
        self.assertEqual(result.precisions, ((2, 0), (3, 0)))
        self.assertEqual((result.geometric_minimum, result.relative_index, result.index),
                         (9, 11, 33))
        self.assertEqual(result.bounds, ((2, 0), (3, 1)))
        self.assertEqual(ternary_gauss((3,)).index, 30)
        raw = Matrix([[1, -2], [2, -1]])
        self.assertEqual(raw*raw, -3*Matrix.eye(2))
        self.assertEqual(hermite_normal_form(raw), Matrix(result.base.matrix))
        for m in range(1, 34):
            matches = brute(result, m)
            self.assertEqual(len(matches), int(m == 33))
            if matches:
                self.assertEqual(matches[0], hermite_normal_form(Matrix(result.inclusion.matrix)))

    def test_validation_and_budget(self):
        x = route((0, 1), (1, 1))
        for limits in ((), ((3, 0), (3, 0)), ((4, 0),), ((3, False),), ((5, -1),)):
            with self.assertRaises(ValueError):
                simultaneous_line(SQUARE, (1, 0), x, limits=limits)
        r = example()
        with self.assertRaisesRegex(ValueError, "budget"):
            r.count_relative(20, max_checks=1)
        for bad in (False, 0, -1, 3.0):
            with self.assertRaises(ValueError):
                r.count_relative(bad)
            with self.assertRaises(ValueError):
                r.count_relative(5, max_checks=bad)
        with self.assertRaises(ValueError):
            simultaneous_line(SQUARE, (2, 0), x, limits=((3, 0),))
        with self.assertRaises(ValueError):
            simultaneous_line(SQUARE, (1, 0), limits=((3, 0),))
