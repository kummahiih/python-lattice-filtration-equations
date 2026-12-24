"""DSP III. Check path grids using actual cascade histories and observability."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from unittest import TestCase

from sympy import Matrix, eye

from lattice_filtration_equations.filter_equations import sections
from lattice_filtration_equations.stream_swaps import SwapPath, common_domain, odds_divisors


TRIPLE = (F(1, 3), F(1, 2), F(1, 5))


def integral(matrix):
    return all(x.is_Integer for x in matrix)


def outputs(poles, state, xs):
    net = sections(poles)
    initial = {f"s{i}.delay": x for i, x in enumerate(state)}
    return net.run({"x": xs}, initial)[net.outputs[0]]


def observability(poles):
    n = len(poles)
    return Matrix([outputs(poles, tuple(map(int, row)), (0,)*n)
                   for row in eye(n).tolist()]).T


class SwapTests(TestCase):
    def test_braid_reachable_and_restart(self):
        left = SwapPath(TRIPLE, (0, 1, 0))
        right = SwapPath(TRIPLE, (1, 0, 1))
        self.assertEqual(left.transport, right.transport)
        self.assertEqual(left.order, (2, 1, 0))
        self.assertEqual(Matrix(left.endpoint), eye(3))
        self.assertEqual(Matrix(right.domain), eye(3))
        self.assertEqual(abs(Matrix(left.domain).det()), 2)
        # One integer tick reaches a state that separates the paths.
        start = sections(TRIPLE).run({"x": (15,)})
        state = tuple(start[f"s{i}"][0] for i in range(3))
        self.assertEqual(state, (10, 5, 4))
        self.assertFalse(integral(Matrix(left.domain).inv()*Matrix(state)))
        middle = sections((TRIPLE[1], TRIPLE[0], TRIPLE[2])).run({"x": (15,)})
        self.assertEqual(middle["s0"], (F(15, 2),))
        self.assertEqual(Matrix(left.transport)*Matrix(state), Matrix([12, 6, 4]))
        for xs in ((0, 0), (3, -1, 4)):
            self.assertEqual(outputs(TRIPLE, state, xs), outputs(TRIPLE[::-1], (12, 6, 4), xs))
        back = SwapPath(TRIPLE, (0, 0))
        self.assertEqual(Matrix(back.transport), eye(3))
        self.assertEqual(abs(Matrix(back.domain).det()), 2)

    def test_all_orders_against_observability(self):
        for poles in (TRIPLE, (F(-1, 2), F(2, 3), 3), (F(1, 3), F(1, 3), F(1, 2), F(1, 5))):
            n = len(poles)
            b = Matrix(common_domain(poles))
            odds = [F(a)/(1-a) for a in poles]
            self.assertEqual(abs(b.det()), prod((x/y).denominator for x, y in combinations(odds, 2)))
            source = observability(poles)
            maps = []
            for target in set(permutations(poles)):
                change = observability(target).inv()*source
                maps.append(change)
                relative = Matrix(common_domain(target)).inv()*change*b
                self.assertTrue(integral(relative))
                self.assertEqual(abs(relative.det()), 1)
            # Index via closure of the stacked fractional observation columns.
            stacked = Matrix.vstack(*maps)
            image = {(0,)*stacked.rows}
            for j in range(n):
                column = stacked[:, j]
                point = (0,)*stacked.rows
                cyclic = set()
                while point not in cyclic:
                    cyclic.add(point)
                    point = tuple((x+y) % 1 for x, y in zip(point, column))
                image = {tuple((x+y) % 1 for x, y in zip(u, v)) for u in image for v in cyclic}
            self.assertEqual(len(image), abs(b.det()))

    def test_each_prefix_by_recomputed_output_maps(self):
        poles = (F(2, 3), F(1, 4), F(1, 3))
        path = (1, 0, 1, 1, 0)
        plan = SwapPath(poles, path)
        source = observability(poles)
        permuted = list(poles)
        maps = []
        for i in path:
            permuted[i:i+2] = reversed(permuted[i:i+2])
            maps.append(observability(permuted).inv()*source)
        self.assertEqual(maps[-1], Matrix(plan.transport))
        path_test, final_test = Matrix(plan.domain).inv(), Matrix(plan.endpoint).inv()
        for state in product(range(-2, 3), repeat=3):
            s = Matrix(state)
            self.assertEqual(integral(path_test*s), all(integral(m*s) for m in maps))
            self.assertEqual(integral(final_test*s), integral(maps[-1]*s))

    def test_boundaries(self):
        self.assertEqual(odds_divisors(TRIPLE), (1, F(1, 4), F(1, 8)))
        self.assertEqual(common_domain(TRIPLE), ((1, 5, 2), (1, 1, 0), (1, 0, 0)))
        self.assertEqual(common_domain((2,)), ((1,),))
        self.assertEqual(SwapPath((2,), ()).domain, ((1,),))
        for bad in ((), (1,), (0,), (0.25,), (True,), ("2",)):
            with self.assertRaises(ValueError):
                common_domain(bad)
            with self.assertRaises(ValueError):
                SwapPath(bad, ())
        for i in (-1, 2, True, 0.5):
            with self.assertRaises(ValueError):
                SwapPath(TRIPLE, (i,))
