from fractions import Fraction as Q
from math import gcd, prod
from random import Random
import unittest

from sympy import Matrix, factorint
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.all_prime_flags import (
    _divisor_ceiling, global_line, global_middle,
)
from lattice_filtration_equations.chain_gauge import KernelPath
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.path_lattices import shared_middle
from lattice_filtration_equations.simultaneous_flags import ternary_gauss
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


LINE = MeasuredSet("line", ("x",), (1,))
PLANE = MeasuredSet("middle", ("u", "v"), (1, 1))
SQUARE = Lattice("square", ((1, 0), (0, 1)))


def route(f, g, coefficient=1):
    return KernelPath(coefficient, (WeightedKernel(LINE, PLANE, ((f[0],), (f[1],))),
                                    WeightedKernel(PLANE, LINE, (g,))))


def ord_p(r, p):
    return factorint(r.numerator).get(p, 0)-factorint(r.denominator).get(p, 0)


def all_gauss_hnfs(scale, cap):
    """Independent ambient search using only the two explicit coordinate maps."""
    C = Matrix([[1, -2], [2, -1]])
    gram = Matrix([[2, -1], [-1, 2]])
    found = []
    for m in range(1, cap+1):
        for a in range(1, m+1):
            if m % a:
                continue
            for b in range(a):
                B = Matrix([[a, b], [0, m//a]])
                first, last = B.inv()*(-C/3), (-C/3)*B
                if not all((scale*x*y).is_Integer for x in first for y in last):
                    continue
                pullback = B.T*gram*B
                flag = rational_filtration(tuple(tuple(map(Q, row)) for row in pullback.tolist()))
                if len(flag) == 3:
                    x, y = B*Matrix(flag[1].basis[0])
                    if 5*x == y:
                        found.append(B)
    return found


class AllPrimeFlagsTest(unittest.TestCase):
    def test_gauss_three_outcomes(self):
        data = ternary_gauss()
        def solve(c):
            return global_line(c, data.base.target, data.direction, *data.paths)

        self.assertIsNone(solve(1).base.columns)
        self.assertEqual(solve(1).base.history, ((Q(1, 3),), (Q(1, 9),)))
        sharp = solve(3)
        self.assertEqual((sharp.base.index, sharp.geometric_minimum, sharp.obstruction_gcd),
                         (3, 9, 1))
        self.assertIsNone(sharp.inclusion)
        for c in range(1, 27):
            self.assertIsNone(solve(c).index)
        first = solve(27)
        self.assertEqual((first.base.index, first.geometric_minimum, first.obstruction_gcd,
                          first.relative_index, first.index), (1, 25, 27, 27, 27))
        self.assertEqual(all_gauss_hnfs(27, 27),
                         [hermite_normal_form(Matrix(first.inclusion.matrix))])
        self.assertEqual(solve(33).index, 33)
        self.assertEqual(solve(225).index, 25)

    def test_global_obstruction_from_crossed_cycle(self):
        pair = (route((1, 0), (1, Q(1, 8))), route((0, 1), (1, 1)))
        fail = global_middle(2, *pair)
        self.assertIsNone(fail.index)
        self.assertEqual(fail.history, ((1, 1), (1, Q(1, 4)), (Q(1, 2), Q(1, 4))))
        answer = global_middle(4, *pair)
        self.assertEqual(answer.columns, ((1, 0), (0, 2)))
        self.assertEqual(answer.history[-2], answer.history[-1])

    def test_rational_scale_and_invariant_line(self):
        # The negative limit at 3 is paid for by a factor 3 in the exit.
        x = route((1, 0), (3, 6))
        result = global_line(Q(1, 3), SQUARE, (1, 0), x)
        self.assertEqual((result.obstruction_gcd, result.relative_index), (0, 2))
        self.assertEqual(result.index, 2)
        self.assertIsNone(global_middle(Q(1, 9), x).columns)

    def test_zero_product_and_inactive_paths(self):
        nil = route((1, -1), (Q(1, 6), Q(1, 6)))
        result = global_line(1, SQUARE, (1, -1), nil)
        self.assertEqual(result.base.columns, ((6, 5), (0, 1)))
        self.assertEqual((result.obstruction_gcd, result.index), (0, 6))
        dead = route((1, 2), (0, 0))
        other = route((1, -1), (1, 1), 0)
        empty = global_line(Q(1, 7), SQUARE, (1, 1), dead, other)
        self.assertEqual(empty.base.active, ())
        self.assertEqual((empty.base.index, empty.obstruction_gcd, empty.index), (1, 0, 3))

    def test_distinct_primes_and_arbitrary_rational_masses(self):
        x = MeasuredSet("source", ("x",), (Q(2, 3),))
        y = MeasuredSet("target", ("u", "v"), (Q(3, 5), Q(5, 2)))
        weighted = KernelPath(Q(-1, 2), (WeightedKernel(x, y, ((0,), (Q(3, 2),))),
                                         WeightedKernel(y, x, ((-10, Q(-4, 5)),))))
        # The effective column and weighted row are (0,1) and (3,1).
        result = global_line(10, Lattice("skew", ((64, 0), (0, 1))), (1, 0), weighted)
        self.assertEqual((result.geometric_minimum, result.obstruction_gcd, result.index),
                         (9, 30, 10))
        self.assertTrue(result.inclusion.is_isometric_embedding)

    def test_content_relaxation_matches_separate_local_computations(self):
        rng = Random(166)
        def number():
            return Q(rng.randrange(-4, 5), rng.choice((1, 2, 3, 5, 6)))
        for _ in range(90):
            paths = tuple(route((number(), number()), (number(), number()), number())
                          for _ in range(rng.randint(1, 4)))
            scale = rng.choice((Q(1, 2), Q(9, 5), Q(6), Q(30), Q(180), Q(900)))
            answer = global_middle(scale, *paths)
            # All denominators (including the scale) are supported at 2,3,5.
            try:
                locals_ = [shared_middle(p, *paths, limit=ord_p(scale, p)).lattice
                           for p in (2, 3, 5, 7)]
            except ValueError as err:
                self.assertIn("below the minimum", str(err))
                self.assertIsNone(answer.columns)
                continue
            self.assertEqual(answer.index, prod(L.index for L in locals_))
            for lattice in locals_:
                self.assertTrue(all(x.is_Integer for x in
                                    Matrix(lattice.columns).inv()*Matrix(answer.columns)))

    def test_divisor_search_against_scan(self):
        for g in range(1, 126):
            for threshold in range(1, g+3):
                expected = next((j for j in range(threshold, g+1) if g % j == 0), None)
                self.assertEqual(_divisor_ceiling(g, threshold, 100), expected)
        self.assertEqual(_divisor_ceiling(0, 205, 1), 205)
        with self.assertRaisesRegex(ValueError, "budget"):
            global_line(101, SQUARE, (1, 0), route((0, 1), (1, 1)), max_trials=1)

    def test_rectangular_path_in_rank_three(self):
        middle = MeasuredSet("three", ("x", "y", "z"), (1, 1, 1))
        f = WeightedKernel(LINE, middle, ((Q(1, 2),), (0,), (0,)))
        g = WeightedKernel(middle, LINE, ((0, Q(1, 3), Q(1, 5)),))
        result = global_middle(1, KernelPath(1, (f, g)))
        self.assertEqual(result.index, 30)
        for x, y, z in zip(*result.columns):
            self.assertEqual((5*y+3*z) % 30, 0)

    def test_gauss_smith_ratio_and_direct_integrality(self):
        C = Matrix([[1, -2], [2, -1]])
        for m in range(1, 21):
            for a in range(1, m+1):
                if m % a:
                    continue
                for b in range(a):
                    B = Matrix([[a, b], [0, m//a]])
                    A = -C*B
                    ratio = abs(int(A.det())) // gcd(*(int(z) for z in A))**2
                    f, h = B.inv()*(-C/3), (-C/3)*B
                    for s in (1, 2, 3, 5, 6, 9, 11):
                        self.assertEqual(s % ratio == 0,
                                         all((3*s*x*y).is_Integer for x in f for y in h))

    def test_validation(self):
        x = route((0, 1), (1, 1))
        for bad in (0, -1, 0.25, True):
            with self.assertRaises(ValueError):
                global_middle(bad, x)
            with self.assertRaises(ValueError):
                global_line(1, SQUARE, (1, 0), x, max_trials=bad)
        with self.assertRaises(ValueError):
            global_middle(1)
        with self.assertRaises(ValueError):
            global_line(1, SQUARE, (2, 0), x)
        identity = WeightedKernel.identity(LINE)
        y = KernelPath(1, (identity, identity))
        self.assertEqual(global_middle(1, y).columns, ((1,),))
        for seq in ((x, y), (KernelPath(1, (identity,)),)):
            with self.assertRaises(ValueError):
                global_middle(1, *seq)
        with self.assertRaises(ValueError):
            global_line(1, SQUARE, (1, 0), y)
