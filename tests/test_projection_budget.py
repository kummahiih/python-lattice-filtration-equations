"""Finite controls for the trace bound and the distinction between places."""
from itertools import product
import unittest

from sympy import Matrix, Rational, eye, zeros


def projection(columns):
    """Orthogonal projection, allowing repeated columns and the empty span."""
    basis = columns.columnspace()
    if not basis:
        return zeros(columns.rows)
    basis = Matrix.hstack(*basis)
    return basis * (basis.T * basis).inv() * basis.T


class ProjectionBudgetTests(unittest.TestCase):
    def test_histories(self):
        # Four draws with unequal dimensions and one repeated outcome.
        # Cap a rank-one outer product with squared norm 1/4 below one.
        e, f, g = (eye(3)[:, i] for i in range(3))
        draws = [e / 2, f + e, Matrix.hstack(g, f), f + e]
        caps = [e * e.T / 4] + [projection(v) for v in draws[1:]]
        mean = sum(caps, zeros(3)) / len(caps)
        residual = eye(3) - mean
        first = mean.trace()
        ratio = (mean**2).trace() / first
        for k in range(4):
            missed = 0
            for history in product(draws, repeat=k):
                cols = Matrix.hstack(zeros(3, 0), *history)
                missing = eye(3) - projection(cols)
                missed += 3 - cols.rank()
                successors = [eye(3) - projection(cols.row_join(v)) for v in draws]
                compressed = missing * residual * missing
                for j in range(3):
                    weight = residual**j
                    expected = sum((p * weight).trace() for p in successors) / len(draws)
                    self.assertLessEqual(expected, (compressed * weight).trace())
                    self.assertLessEqual((compressed * weight).trace(),
                                         (missing * residual**(j+1)).trace())
            spectral = (residual**k).trace()
            self.assertLessEqual(Rational(missed, len(draws)**k), spectral)
            self.assertLessEqual(spectral, 3 - first * (1 - (1-ratio)**k) / ratio)

    def test_identical_mean_different_expected_rank(self):
        e, f = eye(2)[:, 0], eye(2)[:, 1]
        for draws, missed in (([e, f], Rational(1, 2)),
                              ([e, f, e+f, e-f], Rational(1, 4))):
            self.assertEqual(sum(map(projection, draws), zeros(2)) / len(draws), eye(2)/2)
            total = sum(2 - a.row_join(b).rank() for a, b in product(draws, repeat=2))
            self.assertEqual(Rational(total, len(draws)**2), missed)

    def test_one_place_vs_two(self):
        # Multiplication by a generator of F4* in a binary basis.
        generator = Matrix([[0, 1], [1, 1]])
        group = [generator**j % 2 for j in range(3)]
        self.assertEqual(generator**3 % 2, eye(2))
        points = [Matrix(v) for v in product(range(2), repeat=2) if any(v)]
        for action in (group, [g.inv().T % 2 for g in group]):
            fixes = [{j for j, g in enumerate(action) if (g*v) % 2 == v} for v in points]
            self.assertEqual(fixes, [{0}, {0}, {0}])
            # At one place the whole basis costs as little as a single vector.
            self.assertEqual(len(fixes[0] & fixes[1]), 1)
            # At distinct places under product weight the shares multiply.
            self.assertEqual(sum(i in fixes[0] and j in fixes[1]
                                 for i, j in product(range(3), repeat=2)), 1)
