from fractions import Fraction as Q
import unittest

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.arithmetic_flag_control import control_direction
from lattice_filtration_equations.chain_gauge import KernelPath, chain_gauge
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.one_prime_flags import control_middle_line
from lattice_filtration_equations.path_lattices import example, rebase_path
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


def plane(a=1, b=0, c=1):
    return Lattice("plane", ((a, b), (b, c)))


def single(f, g, coefficient=1):
    x = MeasuredSet("source", ("x",), (1,))
    y = MeasuredSet("middle", ("u", "v"), (1, 1))
    return KernelPath(coefficient, (WeightedKernel(x, y, ((f[0],), (f[1],))),
                                    WeightedKernel(y, x, (g,))))


def brute(p, paths, ambient, direction, limit, cap):
    """Enumerate ambient HNFs, compute actual metric flags and re-evaluate steps."""
    out = []
    for m in range(1, cap+1):
        for a in range(1, m+1):
            if m % a:
                continue
            for b in range(a):
                basis = ((a, b), (0, m//a))
                mat = Matrix(basis)
                gram = mat.T*Matrix(ambient.gram)*mat
                flag = rational_filtration(tuple(tuple(map(Q, r)) for r in gram.tolist()))
                if len(flag) != 3:
                    continue
                x, y = mat*Matrix(flag[1].basis[0])
                if x*direction[1] != y*direction[0]:
                    continue
                result = chain_gauge(p, *(rebase_path(path, (basis,)) for path in paths))
                if result.step_bound is None or result.step_bound <= limit:
                    out.append(mat)
    return out


class OnePrimeFlagsTest(unittest.TestCase):
    def test_strict_threshold_and_needed_repair(self):
        pair = example()
        ans = control_middle_line(3, plane(9, 0, 4), (0, 1), *pair)
        self.assertEqual(ans.choice.lattice.index, 3)
        self.assertEqual(ans.generator, (0, 1))
        old = control_direction(plane(9, 0, 36), ans.generator)
        self.assertTrue(old.verify())
        self.assertEqual(old.index, ans.geometric_minimum)
        self.assertEqual((ans.geometric_minimum, ans.line_precision), (3, 0))
        naive = tuple(rebase_path(path, (((3, 0), (0, 3)),)) for path in pair)
        self.assertEqual(chain_gauge(3, *naive).step_bound, 3)
        self.assertEqual((ans.relative_index, ans.index, ans.bound), (4, 12, 2))
        self.assertEqual(ans.inclusion.source.gram, ((144, 0), (0, 36)))
        self.assertTrue(ans.inclusion.is_isometric_embedding)

    def test_single_prime_power_index_can_be_impossible(self):
        # The first entrance costs at least A on a lattice projecting to 2^A Z.
        # The first exit costs at least 2-B on its vertical kernel 2^B Z.
        pair = example(2, 2)
        ans = control_middle_line(2, plane(), (0, 1), *pair, limit=2)
        self.assertEqual((ans.geometric_minimum, ans.relative_index, ans.index), (2, 3, 3))
        self.assertEqual(brute(2, pair, plane(), (0, 1), 2, 4), [Matrix.diag(3, 1)])

    def test_precision_allows_some_nonunit_indices(self):
        x = single((0, 1), (3, 1))
        for a, first, final in ((4, 3, 3), (64, 9, 10)):
            ans = control_middle_line(3, plane(a), (1, 0), x)
            self.assertEqual(ans.line_precision, 1)
            self.assertEqual((ans.geometric_minimum, ans.relative_index), (first, final))
        invariant = control_middle_line(3, plane(64), (1, 0), single((1, 0), (1, 2)))
        self.assertIsNone(invariant.line_precision)
        self.assertEqual(invariant.relative_index, 9)

    def test_zero_and_unattained_cases(self):
        zero = single((0, 1), (1, 0), 0)
        free = control_middle_line(5, plane(), (1, 1), zero, limit=-2)
        self.assertIsNone(free.line_precision)
        self.assertIsNone(free.bound)
        self.assertEqual(free.index, 3)
        x = single((1, 0), (0, 1))
        fixed = control_middle_line(2, plane(), (1, 0), x, limit=-2)
        self.assertFalse(fixed.choice.attained)
        self.assertEqual((fixed.index, fixed.geometric_minimum, fixed.bound), (4, 1, -2))

    def test_all_hnfs_through_the_claimed_optimum(self):
        shear = (single((1, 1), (Q(7, 8), Q(1, 8))), single((0, 1), (0, 1), -1))
        cases = (
            (3, example(), plane(9, 0, 4), (0, 1), 2),
            (2, example(2, 2), plane(), (0, 1), 1),
            (2, shear, plane(2, 1, 2), (1, 1), 2),
            (2, shear, plane(3, Q(1, 2), 1), (1, 0), 2),
            (3, (single((0, 1), (3, 1)),), plane(4), (1, 0), 0),
            (3, (single((0, 1), (3, 1)),), plane(64), (1, 0), 0),
            (5, (single((1, 0), (0, 1)),), plane(), (1, 1), 0),
        )
        for p, paths, ambient, line, limit in cases:
            result = control_middle_line(p, ambient, line, *paths, limit=limit)
            self.assertLessEqual(result.index, 30)
            matches = brute(p, paths, ambient, line, limit, result.index)
            self.assertEqual(matches, [hermite_normal_form(Matrix(result.inclusion.matrix))])
            opposite = tuple(-x for x in line)
            self.assertEqual(result, control_middle_line(p, ambient, opposite, *paths, limit=limit))

    def test_mass_normalization_and_fixed_metric(self):
        x = MeasuredSet("x", ("s",), (Q(1, 3),))
        y = MeasuredSet("y", ("u", "v"), (Q(1, 2), Q(1, 3)))
        route = KernelPath(Q(1, 2), (WeightedKernel(x, y, ((0,), (3,))),
                                     WeightedKernel(y, x, ((12, 6),))))
        ans = control_middle_line(3, plane(64), (1, 0), route)
        self.assertEqual((ans.line_precision, ans.relative_index), (1, 10))
        self.assertEqual(ans.inclusion.source.gram, ((64, 0), (0, 100)))

    def test_validation(self):
        for v in ((0, 0), (0, 2), (1.0, 1), (1,), (1, 2, 3)):
            with self.assertRaises(ValueError):
                control_middle_line(3, plane(), v, *example())
        with self.assertRaises(ValueError):
            control_middle_line(3, Lattice("one", ((1,),)), (1, 0), *example())
        with self.assertRaises(ValueError):
            control_middle_line(3, plane(), (1, 0), *example(), limit=1)
        x = MeasuredSet("line", ("x",), (1,))
        identity = WeightedKernel.identity(x)
        with self.assertRaises(ValueError):
            control_middle_line(3, plane(), (1, 0), KernelPath(1, (identity, identity)))
