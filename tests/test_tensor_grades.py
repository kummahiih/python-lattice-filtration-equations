"""CCXIV. Compare rank arithmetic with direct metrics and supplied flag checks."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
import unittest

from lattice_filtration_equations.coupled_examples import certify_flag, units
from lattice_filtration_equations.filtration import canonical_filtration
from lattice_filtration_equations.tensor_geometry import tensor_product
from lattice_filtration_equations.tensor_grades import TensorGrade, quotient_data, tensor_grades
from lattice_filtration_equations.transformations import Lattice


def diagonal(xs):
    return tuple(tuple(x if i == j else 0 for j in range(len(xs))) for i, x in enumerate(xs))


class TensorGradeTests(unittest.TestCase):
    def test_six_plus_one(self):
        left = ((2, 1), (1, 4))
        right = ((1, 1), (3, 64))
        self.assertEqual(tensor_grades(left, right), (
            TensorGrade(2, 1, ((1, 1),)),
            TensorGrade(7, 4**7, ((1, 2), (2, 1))),
            TensorGrade(3, 16**3, ((2, 2),))))

    def test_direct_diagonal_flags(self):
        # The reference solver works on actual axes, never on supplied grades.
        axes = [xs for n in range(1, 4)
                for xs in combinations_with_replacement((1, 2, 4), n)]
        for x, y in product(axes, repeat=2):
            left, right = quotient_data(diagonal(x)), quotient_data(diagonal(y))
            grades = tensor_grades(left, right)
            full = diagonal([a*b for a in x for b in y])
            stages = canonical_filtration(full)
            self.assertEqual([(g.rank, g.det_squared) for g in grades],
                             [(s.quotient_rank, s.quotient_det_squared) for s in stages[1:]])
            self.assertEqual(prod(g.det_squared for g in grades), stages[-1].det_squared)
            labels = [p for g in grades for p in g.pairs]
            self.assertCountEqual(labels, product(range(1, len(left)+1), range(1, len(right)+1)))
            for g, stage in zip(grades, stages[1:]):
                self.assertEqual(g.rank, sum(left[i-1][0]*right[j-1][0] for i, j in g.pairs))
                for i, j in g.pairs:
                    weight = sorted(set(x))[i-1] * sorted(set(y))[j-1]
                    self.assertEqual(weight**g.rank, stage.quotient_det_squared)

    def test_repeated_inputs_and_irrational_weights(self):
        # Ranks 2 and 4 can represent the same irrational normalized weight.
        left = ((2, 3), (4, 9), (2, 3))
        self.assertEqual(tensor_grades(left, ((1, 1),)), (
            TensorGrade(8, 81, ((1, 1), (2, 1), (3, 1))),))
        # Equal ranks with unequal determinants must stay distinct.
        result = tensor_grades(((2, 2), (2, 3)), ((2, 2), (2, 3)))
        self.assertEqual([g.rank for g in result], [4, 8, 4])
        self.assertEqual([g.det_squared for g in result], [16, 36**2, 81])

    def test_no_rounding_and_factor_swap(self):
        a = F(2**90 + 1, 2**90)
        self.assertEqual(float(a), 1.0)
        left = ((1, a), (1, 1))
        right = ((1, F(1, 3)), (1, a/3))
        result = tensor_grades(left, right)
        self.assertEqual([g.pairs for g in result],
                         [((2, 1),), ((1, 1), (2, 2)), ((1, 2),)])
        self.assertEqual([g.det_squared for g in result], [F(1, 3), (a/3)**2, a*a/3])
        swapped = tensor_grades(right, left)
        self.assertEqual([(g.rank, g.det_squared) for g in result],
                         [(g.rank, g.det_squared) for g in swapped])
        for g, h in zip(result, swapped):
            self.assertCountEqual(g.pairs, [(j, i) for i, j in h.pairs])

    def test_nonorthogonal_flag_and_unstable_control(self):
        k = Lattice("K", ((2, 1), (1, 5)))
        h = Lattice("H", ((2, 1), (1, 2)))
        bad = Lattice("B", ((1, 0), (0, 3)))
        self.assertEqual(h.det_squared, bad.det_squared)
        self.assertEqual(quotient_data(k.gram), ((1, 2), (1, F(9, 2))))
        self.assertEqual(quotient_data(h.gram), ((2, 3),))
        self.assertEqual(quotient_data(bad.gram), ((1, 1), (1, 3)))
        prediction = tensor_grades(quotient_data(k.gram), quotient_data(h.gram))
        for factor, expected in ((h, True), (bad, False)):
            model = tensor_product(k, factor)
            flag = certify_flag(model.materialize().gram, units(4), (0, 2, 4))
            self.assertTrue(flag.verify() and flag.increasing)
            self.assertEqual([(q.rank, q.det_squared) for q in flag.quotients],
                             [(g.rank, g.det_squared) for g in prediction])
            self.assertEqual(flag.cumulative_det_squared, (1, 12, 729))
            self.assertEqual(prod(g.det_squared for g in prediction), model.det_squared())
            self.assertEqual([q.semistable for q in flag.quotients], [expected, expected])
            self.assertIs(flag.canonical, expected)

    def test_invalid_inputs_and_budgets(self):
        one = ((1, 1),)
        for bad in ((), ((0, 1),), ((True, 1),), ((F(2), 1),), ((1, False),),
                    ((1, 0),), ((1, -3),), ((1, 1.0),), ((1,),), (1,)):
            for a, b in ((bad, one), (one, bad)):
                with self.assertRaises(ValueError):
                    tensor_grades(a, b)
        for kwargs in ({"max_pairs": True}, {"max_bits": 0}):
            with self.assertRaises(ValueError):
                tensor_grades(one, one, **kwargs)
        with self.assertRaisesRegex(ValueError, "pair budget"):
            tensor_grades(one*2, one*2, max_pairs=3)
        with self.assertRaisesRegex(ValueError, "bit budget"):
            tensor_grades(((1, 2),), ((101, 1),), max_bits=64)
        with self.assertRaisesRegex(ValueError, "bit budget"):
            tensor_grades(((1, 2),)*4, one, max_bits=6)
        self.assertEqual(tensor_grades(((10**6, 1),), ((10**6, 1),))[0].rank, 10**12)
