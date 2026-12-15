from fractions import Fraction as Q
from itertools import permutations, product
from math import ceil
from random import Random
import unittest

from sympy import Matrix

from lattice_filtration_equations.chain_gauge import KernelPath, chain_gauge
from lattice_filtration_equations.path_lattices import (
    balance_path, example, rebase_path, shared_middle,
)
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


def space(d):
    return MeasuredSet(str(d), tuple(map(str, range(d))), (1,)*d)


def path(*operators, coefficient=1):
    return KernelPath(coefficient, tuple(
        WeightedKernel(space(len(op[0])), space(len(op)), op) for op in operators))


def all_cycles(weights):
    """Independent brute-force reference, with loops and missing edges."""
    means = []
    for k in range(1, len(weights)+1):
        for cycle in permutations(range(len(weights)), k):
            costs = [weights[i][j] for i, j in zip(cycle, cycle[1:]+cycle[:1])]
            if None not in costs:
                means.append(Q(sum(costs), k))
    return max(means, default=None)


def graph_paths(weights):
    """Realize every graph, including zero rows, via an unused last coordinate."""
    n = len(weights)
    return tuple(path(tuple((int(i == j),) for j in range(n+1)),
                      (tuple(Q(0) if x is None else Q(3)**(-x) for x in row)+(1,),))
                 for i, row in enumerate(weights))


class PathLatticesTest(unittest.TestCase):
    def test_equal_composites_force_a_shared_cost(self):
        for k in range(1, 8):
            pair = example(3, k)
            independent = tuple(balance_path(3, x).path for x in pair)
            choice = shared_middle(3, *pair)
            self.assertTrue(choice.attained)
            self.assertEqual(choice.mean, Q(k, 2))
            self.assertEqual(choice.weights, ((0, k), (0, 0)))
            self.assertEqual(choice.bound, (k+1)//2)
            self.assertEqual(chain_gauge(3, *independent).step_bound, 0)
            gauge = chain_gauge(3, *choice.paths)
            self.assertEqual(gauge.step_bound, choice.infimum)
            self.assertEqual(gauge.path_exponents, (0, 0))
            self.assertIsNone(gauge.exponent)
            self.assertEqual(gauge.prefixes.index, 3**(k//2))

    def test_optimal_homotheties_can_change_prefixes(self):
        pair = example()
        scaled = tuple(rebase_path(x, (((Q(1, 3), 0), (0, 1)),)) for x in pair)
        self.assertEqual(chain_gauge(3, *scaled).step_bounds, (2, 1))
        self.assertEqual(chain_gauge(3, *scaled).prefixes.index, 1)
        self.assertEqual(chain_gauge(3, *shared_middle(3, *pair).paths).prefixes.index, 3)

    def test_p_local_basis_change_and_masses(self):
        x = MeasuredSet("x", ("s",), (Q(3, 5),))
        y = MeasuredSet("y", ("a", "b"), (Q(1, 9), Q(5, 2)))
        f = WeightedKernel(x, y, ((Q(1, 27),), (1,)))
        g = WeightedKernel(y, x, ((Q(1, 3), -1),))
        original = KernelPath(Q(-2, 9), (f, g))
        changed = rebase_path(original, (((2, Q(3, 5)), (0, Q(1, 2))),))
        old = chain_gauge(3, original)
        new = chain_gauge(3, changed)
        self.assertEqual((old.combined, old.step_bound, old.prefixes),
                         (new.combined, new.step_bound, new.prefixes))
        self.assertEqual(shared_middle(3, original).infimum, old.exponent)
        self.assertEqual(balance_path(3, original).bound, old.exponent)

    def test_negative_bounds_and_coefficients(self):
        pair = example(5, 3)
        changed = (KernelPath(5**5, pair[0].steps), KernelPath(5**2, pair[1].steps))
        result = shared_middle(5, *changed)
        self.assertEqual(result.weights, ((-5, -2), (-2, -2)))
        self.assertEqual(result.bound, -2)
        self.assertEqual(chain_gauge(5, *result.paths).step_bound, -2)

    def test_free_rectangular_paths(self):
        rng = Random(163)
        for _ in range(64):
            p = rng.choice((2, 3, 5))
            dims = [rng.randint(1, 3) for _ in range(rng.randint(2, 6))]
            ops = [tuple(tuple(Q(rng.randint(-3, 3), rng.randint(1, 7))
                               for _ in range(a)) for _ in range(b))
                   for a, b in zip(dims, dims[1:])]
            x = path(*ops, coefficient=Q(-p, 6))
            choice = balance_path(p, x, fallback=-4)
            self.assertEqual(len(choice.bases), len(ops)-1)
            expected = Matrix.eye(dims[0])
            actual = expected
            for op, step in zip(ops, choice.path.steps):
                expected = Matrix(op)*expected
                actual = Matrix(step.operator)*actual
            self.assertEqual(actual, expected)
            gauge = chain_gauge(p, choice.path)
            self.assertEqual(choice.infimum, gauge.exponent)
            self.assertEqual(choice.bound, gauge.step_bound)
            if choice.attained:
                self.assertEqual(choice.bound, gauge.exponent)
            else:
                self.assertLessEqual(choice.bound, -4)

    def test_zero_product_nonzero_factors(self):
        x = path(((1,), (0,)), ((0, 1),))
        y = path(((2,),), ((1,), (0,)), ((0, 1),))
        for t in (0, -7, -25):
            for result in (balance_path(3, y, fallback=t), shared_middle(3, x, limit=t)):
                self.assertIsNone(result.infimum)
                self.assertFalse(result.attained)
                self.assertLessEqual(result.bound, t)

    def test_active_indices_and_zero_edges(self):
        x, y = example()
        z = KernelPath(0, x.steps)
        zero = WeightedKernel(x.steps[0].source, x.steps[0].target, ((0,), (0,)))
        dead = KernelPath(1, (zero, x.steps[1]))
        self.assertEqual(shared_middle(3, z, x, dead, y).active, (1, 3))
        self.assertTrue(balance_path(3, dead).attained)
        result = shared_middle(3, z, dead)
        self.assertTrue(result.attained)
        self.assertIsNone(result.infimum)
        self.assertEqual(result.active, ())

    def test_long_cycle_beats_every_pair_and_loop(self):
        weights = ((0, 2, None), (None, 0, 3), (2, None, 0))
        result = shared_middle(3, *graph_paths(weights))
        self.assertEqual(result.mean, Q(7, 3))
        self.assertEqual(result.infimum, 3)
        self.assertEqual(len(result.walk), 4)

    def test_all_two_vertex_graphs_and_seeded_larger_graphs(self):
        rng = Random(163)
        entries = (None, -2, 0, 3)
        graphs = [(g[:2], g[2:]) for g in product(entries, repeat=4)]
        for n in (3, 4):
            graphs.extend(tuple(tuple(rng.choice(entries) for _ in range(n))
                                for _ in range(n)) for _ in range(25))
        for weights in graphs:
            expected = all_cycles(weights)
            limit = -5 if expected is None else None
            answer = shared_middle(3, *graph_paths(weights), limit=limit)
            self.assertEqual(weights, answer.weights)
            self.assertEqual(answer.mean, expected)
            if expected is None:
                self.assertFalse(answer.attained)
                self.assertEqual(answer.walk, ())
                self.assertLessEqual(answer.bound, -5)
            else:
                self.assertEqual(answer.bound, ceil(expected))
                walk = answer.walk
                self.assertEqual(walk[0], walk[-1])
                cost = sum(weights[i][j] for i, j in zip(walk, walk[1:]))
                self.assertEqual(Q(cost, len(walk)-1), expected)
            # Directly check containment of every generator and the exit bound.
            for x, a in zip(answer.paths, answer.shifts):
                for step, b in zip(x.steps, (a, -5-a if expected is None else ceil(expected)-a)):
                    for row in step.operator:
                        self.assertTrue(all((Q(3)**b*z).denominator % 3 for z in row))

    def test_full_rank_hnf_search_with_off_diagonal_bases(self):
        # Exhaust every sublattice of the standard plane with index 1, 2, 4 or 8.
        # A shear moves the special lines off the preferred pair of axes.
        first = path(((1,), (1,)), ((Q(7, 8), Q(1, 8)),))
        second = path(((0,), (1,)), ((0, 1),), coefficient=-1)
        pair = first, second
        scores, bases = [], []
        for j in range(4):
            for i in range(j+1):
                for b in range(2**i):
                    basis = ((2**i, b), (0, 2**(j-i)))
                    bases.append(Matrix(basis))
                    paths = tuple(rebase_path(x, (basis,)) for x in pair)
                    scores.append(chain_gauge(2, *paths).step_bound)
        self.assertEqual(len(scores), 26)
        self.assertEqual(min(scores), 2)
        self.assertEqual(min(scores), shared_middle(2, *pair).bound)

        for t in (2, 3, 4):
            answer = shared_middle(2, *pair, limit=t)
            feasible = [b for b, score in zip(bases, scores) if score <= t]
            self.assertEqual(answer.lattice.index, min(b.det() for b in feasible))
            left = Matrix(answer.lattice.columns).inv()
            for b in feasible:
                self.assertTrue(all(x.is_Integer for x in left*b))

    def test_largest_sublattice_at_each_limit(self):
        pair = example(3, 6)
        for t in range(3, 8):
            answer = shared_middle(3, *pair, limit=t)
            self.assertEqual(answer.shifts, (0, max(0, 6-t)))
            self.assertEqual(answer.lattice.columns, ((1, 0), (0, 3**max(0, 6-t))))
            self.assertEqual(answer.bound, min(t, 6))
            self.assertEqual(answer.attained, t == 3)
        with self.assertRaisesRegex(ValueError, "minimum shared step bound 3"):
            shared_middle(3, *pair, limit=2)

    def test_safety_under_all_short_rank_one_words(self):
        # The first weighted operator already has a denominator. The third
        # direction of the middle lattice is invisible to both exits.
        pair = (path(((Q(1, 3),), (0,), (0,)), ((1, Q(1, 27), 0),)),
                path(((0,), (1,), (0,)), ((1, 1, 0),), coefficient=3))
        answer = shared_middle(3, *pair)
        self.assertEqual(answer.shifts, (1, 2))
        self.assertEqual(answer.lattice.index, 9)
        ops = [3**answer.bound*x.coefficient*Matrix(x.steps[0].operator)
               * Matrix(x.steps[1].operator) for x in pair]
        words = ops+[a*b for a, b in product(ops, repeat=2)]
        left = Matrix(answer.lattice.columns).inv()
        for v in product(range(9), range(9), range(2)):
            x = Matrix(v)
            safe = all(z.q % 3 for w in words for z in w*x)
            self.assertEqual(safe, all(z.q % 3 for z in left*x))

    def test_two_row_outputs_and_two_column_inputs(self):
        pair = (path(((1, 0), (0, 0), (0, 2)), ((1, Q(1, 9), 0), (0, 0, 1))),
                path(((0, 1), (1, 0), (0, 0)), ((0, 1, 0), (0, 0, Q(1, 3)))))
        result = shared_middle(3, *pair)
        self.assertEqual(result.weights, ((0, 2), (1, 0)))
        self.assertEqual(result.bound, 2)
        self.assertEqual(chain_gauge(3, *result.paths).combined, chain_gauge(3, *pair).combined)

    def test_validation(self):
        x, y = example()
        other = path(((1,), (0,)), ((1, 1),))
        for bases in ((), (((1,),),), (((1, 0), (0, 0)),), (((1.0, 0), (0, 1)),)):
            with self.assertRaises(ValueError):
                rebase_path(x, bases)
        for args in ((4, x), (3,), (3, x, other), (3, path(((1,),))), (3, y.steps)):
            with self.assertRaises(ValueError):
                shared_middle(*args)
        with self.assertRaises(ValueError):
            balance_path(3, x, fallback=True)
        with self.assertRaises(ValueError):
            shared_middle(3, x, limit=1.5)
