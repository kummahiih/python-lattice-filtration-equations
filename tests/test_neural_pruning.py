"""CCXXVIII. Check the coordinate flag and refitted loss independently."""
from fractions import Fraction
from itertools import combinations
from math import prod
import unittest

from sympy import ImmutableMatrix, Integer, Matrix, Rational, diag, eye, ones, zeros

from lattice_filtration_equations.neural_fixture import walsh_layer
from lattice_filtration_equations.neural_pruning import compare, plan, refit


def exposed(minima):
    """A rank is exposed iff its log minimum lies below every strict chord."""
    return tuple(labels for r, (volume, labels) in enumerate(minima)
                 if all(volume ** (b-a) < minima[a][0] ** (b-r) * minima[b][0] ** (r-a)
                        for a in range(r) for b in range(r + 1, len(minima))))


class NeuralPruningTests(unittest.TestCase):
    def check_all(self, W, H, max_block):
        """Use full principal determinants and precision blocks, without splitting."""
        active = tuple(i for i in range(W.cols) if any(W[:, i]))
        precision = H.extract(active, active).inv()
        volumes, losses, optima = [], {}, []
        for r in range(len(active) + 1):
            level = []
            for deleted in combinations(active, r):
                volume = H.extract(deleted, deleted).det() * prod(
                    W[:, i].dot(W[:, i]) for i in deleted)
                level.append((volume, deleted))
                idx = [active.index(i) for i in deleted]
                cols = W[:, list(deleted)]
                loss = (cols * precision.extract(idx, idx).inv() * cols.T).trace()
                losses[deleted] = loss

                fitted, value = refit(W, H, deleted)
                self.assertIsInstance(fitted, ImmutableMatrix)
                self.assertIsInstance(value, Rational)
                self.assertEqual(value, loss)
                error = W - fitted
                self.assertEqual((error * H * error.T).trace(), loss)
                for i in range(W.cols):
                    if i in deleted or i not in active:
                        self.assertEqual(fitted[:, i], zeros(W.rows, 1))
                    else:
                        self.assertEqual(error * H[:, i], zeros(W.rows, 1))
            volumes.append(min(level))
            optima.append(min((losses[d], d) for _, d in level))

        policy = plan(W, H, max_block=max_block)
        self.assertEqual(policy.stages, exposed(volumes))
        self.assertEqual(policy.order, tuple(
            i for prev, stage in zip(policy.stages, policy.stages[1:])
            for i in stage if i not in prev))
        self.assertEqual(policy.score_order,
                         tuple(sorted(active, key=lambda i: (losses[i,], i))))
        rows = compare(W, H, max_block=max_block)
        self.assertEqual(tuple(row.budget for row in rows), tuple(range(len(active) + 1)))
        for r, row in enumerate(rows):
            self.assertEqual((row.oracle.loss, row.oracle.deleted), optima[r])
            for choice, order in ((row.flag, policy.order), (row.scores, policy.score_order)):
                self.assertEqual(choice.deleted, tuple(sorted(order[:r])))
                self.assertEqual(choice.loss, losses[choice.deleted])
            self.assertEqual(row.best_of_two.loss, min(row.flag.loss, row.scores.loss))

    def test_multiple_outputs_with_unused_correlated_input(self):
        W = Matrix([[1, 0, -2, 1, 2], [1, 0, 1, -1, 0]])
        H = Matrix([[3, 1, 1, 0, 1], [1, 3, 1, 1, 0], [1, 1, 6, -1, 0],
                    [0, 1, -1, 5, 2], [1, 0, 0, 2, 4]])
        self.check_all(W, H, 4)
        permutation = (3, 2, 0, 4, 1)
        remapped = plan(W[:, list(permutation)], H.extract(permutation, permutation))
        stages = tuple(tuple(sorted(permutation[i] for i in stage)) for stage in remapped.stages)
        self.assertEqual(stages, plan(W, H).stages)

    def test_interleaved_blocks_with_shared_slope(self):
        # The first pair has determinant 9, so it ties the singleton of length squared 3.
        W = Matrix([[1, 1, 1, 1, -1]])
        H = Matrix([[5, 0, 0, 4, 0], [0, 10, 0, 0, 8], [0, 0, 3, 0, 0],
                    [4, 0, 0, 5, 0], [0, 8, 0, 0, 10]])
        self.check_all(W, H, 2)
        self.assertEqual(plan(W, H).stages, ((), (0, 2, 3), tuple(range(5))))
        H[2, 2] -= Rational(1, 10**40)
        self.assertEqual(plan(W, H).stages, ((), (2,), (0, 2, 3), tuple(range(5))))

    def test_sign_orbit_preserves_volumes_but_changes_best_pair(self):
        Q = (eye(3) + ones(3)) / 2
        W = ones(1, 3)
        for i in range(3):
            signs = eye(3)
            signs[i, i] = -1
            H = signs * Q.inv() * signs
            self.assertEqual(plan(W, H), plan(W, Q.inv()))
            row = compare(W, H)[2]
            self.assertEqual(row.oracle.deleted, tuple(j for j in range(3) if j != i))
            self.assertEqual(row.oracle.loss, Rational(4, 3))
            self.assertEqual(row.flag.loss, 4 if i < 2 else Rational(4, 3))

    def test_walsh_blocks(self):
        W, H = walsh_layer()
        bad, good = tuple(range(8)), tuple(range(8, 16))
        self.assertEqual(len(set(H.diagonal())), 1)
        self.assertEqual(tuple(H.inv().diagonal()), (1,) * 16)
        policy = plan(W, H, max_block=8)
        self.assertEqual(policy.stages, ((), good, bad + good))
        row = compare(W, H, max_block=8)[8]
        self.assertEqual(row.flag, row.oracle)
        self.assertEqual(row.flag.deleted, good)
        self.assertEqual(row.scores.deleted, bad)
        self.assertEqual(row.scores.loss, 3 * row.oracle.loss)
        self.assertEqual(row.oracle.loss, Rational(16, 3))
        self.assertEqual(refit(W, H, bad)[1], row.scores.loss)
        self.assertEqual(refit(W, H, good)[1], row.flag.loss)
        for k in (0, 1, True, 1.5, "3"):
            with self.assertRaises(ValueError):
                walsh_layer(k)

    def test_exact_inputs(self):
        W = [[1, Fraction(1, 2), 0]]
        H = [[Rational(1, 4), 0, 0], [0, 1, 0], [0, 0, 2]]
        self.assertEqual(plan(W, H, max_block=1).stages, ((), (0, 1)))
        self.assertEqual(compare(W, H)[1].oracle.deleted, (0,))
        self.assertEqual(refit(W, H, [1])[1], Rational(1, 4))

    def test_fraction_with_non_native_components(self):
        # Like a bounded integer provider, but with no NumPy dependency.
        class Ratio(int):
            numerator = Integer(127)
            denominator = Integer(13)

        q = Fraction(Ratio())
        self.assertIsInstance(q.numerator, Integer)
        self.assertIsInstance(q.denominator, Integer)
        self.assertEqual(refit([[q]], [[1]], [0])[1], Rational(16129, 169))
        self.assertEqual(refit([[1]], [[q]], [0])[1], Rational(127, 13))
        native = Fraction(127, 13)
        for solve in (plan, compare):
            self.assertEqual(solve([[q, 1]], [[q, 1], [1, 2]]),
                             solve([[native, 1]], [[native, 1], [1, 2]]))

    def test_rejections(self):
        for W, H in (([[0, 0]], eye(2)), ([[1]], eye(2)), ([[1], [2, 3]], eye(2)),
                     ([[1, 1]], [[2, 1], [0, 2]]), ([[1, 1]], diag(1, -1)),
                     ([[1, 1]], ones(2)), ([[1.0]], [[1]]), ([[1]], [[1.0]]),
                     ([[True]], [[1]]), ([[1]], [["1"]])):
            with self.subTest(W=W, H=H):
                for call, args in ((plan, ()), (compare, ()), (refit, ((),))):
                    with self.assertRaises(ValueError):
                        call(W, H, *args)
        for deleted in ([0, 0], [1], [-1], [2], [False], [0.0], ["0"]):
            with self.assertRaises(ValueError):
                refit([[1, 0]], eye(2), deleted)
        for bad in (0, -1, True, 1.5, 2):
            for call in (plan, compare):
                with self.assertRaises(ValueError):
                    call([[1, 1, 1]], [[2, 1, 0], [1, 2, 1], [0, 1, 2]], max_block=bad)


if __name__ == "__main__":
    unittest.main()
