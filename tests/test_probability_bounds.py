"""CCXXX. Independent small prime flags and arithmetic replay checks."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from types import SimpleNamespace
import unittest

from lattice_filtration_equations import (
    PersistenceProbabilityBounds, canonical_small_filtration, persistence_probability_bounds,
)
from lattice_filtration_equations.dual_examples import restricted_gram
from lattice_filtration_equations.probability_bounds import _endpoint_counts


def flags(n, p):
    """Enumerate actual flags via kernels of ambient linear forms."""
    ambient = tuple(product(range(p), repeat=n))
    normals = ambient[1:]

    def descend(space):
        if len(space) == 1:
            yield (space,)
            return
        seen = set()
        for row in normals:
            child = tuple(v for v in space if sum(a*b for a, b in zip(row, v)) % p == 0)
            if child != space and child not in seen:
                seen.add(child)
                for tail in descend(child):
                    yield (space,) + tail

    yield from descend(ambient)


def dual_hit(space):
    return any(not any(column) for column in zip(*space))


def primal_hit(space):
    return any(sum(x != 0 for x in v) == 1 for v in space)


def direct_three_grades(p, reverse_last=False):
    """Actual ambient rank-four flags, with grades (1, 2, 1) at prime gaps."""
    total = passed = means = 0
    for flag in flags(4, p):
        total += 1
        safe = ordered = True
        for space in flag:
            left = {v[:1] for v in space if not any(v[1:])}
            middle = {v[1:3] for v in space if not v[3]}
            right = {v[3:] for v in space}
            if dual_hit(left) and primal_hit(middle):
                safe = False
            if (len(middle) < p*p if reverse_last else dual_hit(middle)) and primal_hit(right):
                safe = False
            if (len(left), len(middle)) == (1, p*p) or (len(middle), len(right)) == (1, p):
                ordered = False
        passed += safe
        means += ordered
    return F(passed, total), F(means, total)


def line_before_cube(n, p):
    """One-sided reference via incidence of fixed coordinate subsets."""
    def subspaces(d, k):
        if d < k:
            return 0
        return F(prod(p**d - p**j for j in range(k)),
                 prod(p**k - p**j for j in range(k)))

    total = 0
    for k in range(n + 1):
        # A k-space contains a prescribed i-space iff it extends it.
        avoid = sum((-1)**i * comb(n, i) * subspaces(n-i, k-i) for i in range(k+1))
        total += p**k * avoid / subspaces(n, k)
    return total / sum(p**k for k in range(n + 1))


def stage(rank, det, increment, quotient):
    return SimpleNamespace(rank=rank, det_squared=det, quotient_rank=increment,
                           quotient_det_squared=quotient)


bounds = PersistenceProbabilityBounds.from_quotients


class ProbabilityBoundsTests(unittest.TestCase):
    def test_joint_endpoint_table_against_actual_flags(self):
        for p, n in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 3)):
            counts = Counter()
            for flag in flags(n, p):
                a = min(h for h, space in enumerate(flag) if dual_hit(space))
                b = max(h for h, space in enumerate(flag) if primal_hit(space))
                counts[a, b] += 1
            self.assertEqual(_endpoint_counts(n, p), counts)
        # In a binary plane each marginal has two possible outcomes,
        # but their product puts mass on impossible joint outcomes.
        self.assertEqual(_endpoint_counts(2, 2), {(1, 1): 2, (2, 0): 1})

    def test_two_incident_boundaries_and_partial_comparison(self):
        cert = bounds(((1, 1), (2, 16), (1, 16)), prime=2)
        self.assertEqual((cert.lower, cert.upper), direct_three_grades(2))
        self.assertTrue(cert.cubic_minimum_certified)
        self.assertFalse(cert.exact)
        mixed = bounds(((1, 1), (2, 16), (1, 9)), prime=2)
        # Gap log2(3/2) is outside the cutoff but above half a bit.
        # Its mean test is unchanged. The lower bound forces reverse
        # order just at the last cut, and improves the reverse word.
        self.assertEqual((mixed.lower, mixed.upper), direct_three_grades(2, True))
        self.assertGreater(mixed.lower, F(1, 105))
        self.assertFalse(mixed.cubic_minimum_certified)
        dual = bounds(((1, F(1, 9)), (2, F(1, 16)), (1, 1)), prime=2)
        self.assertEqual((dual.lower, dual.upper), (mixed.lower, mixed.upper))

    def test_strict_cutoff_and_mean_tie(self):
        for sign in (-1, 0, 1):
            # theta = c_2 at determinant 12. Tiny displacements are exact.
            cert = bounds(((1, 1), (2, 12 + F(sign, 10**80))), prime=2)
            self.assertEqual(cert.cubic_minimum_certified, sign > 0)
            self.assertEqual(cert.lower, F(5 if sign > 0 else 3, 21))
            self.assertEqual(cert.upper, F(3, 7))
        tied = bounds(((2, 1), (1, 2)), prime=2)
        self.assertEqual(tied.lower, F(1, 7))
        self.assertTrue(tied.exact)
        self.assertTrue(tied.cubic_minimum_certified)

    def test_equality_uses_one_maximum_per_side(self):
        # CCXXX §6.1. The left squared length a/4 sets theta = log2(a)/2.
        # Both right axes cost theta in the oblique plane. Their sum
        # exceeds theta, but the left dual line has normalized cost zero.
        a, b = F(17, 15), F(8, 15)
        chains = tuple(flags(3, 2))
        self.assertEqual(len(chains), 21)
        for diag, off in ((a, b), (1, 0)):
            gram = ((a/4, 0, 0), (0, diag, off), (0, off, diag))
            original = canonical_small_filtration(gram)
            self.assertEqual(original.vertices, (0, 1, 3))
            cert = persistence_probability_bounds(original.stages, prime=2)
            self.assertTrue(cert.cubic_minimum_certified)

            # Lift each actual residual space to a triangular integral basis.
            # A missing last pivot doubles that coordinate. The first row
            # therefore always spans the old line, even after its index changes.
            survives = {}
            for space in {s for chain in chains for s in chain}:
                doubles = ((2, 0, 0), (0, 2, 0), (0, 0, 2))
                rows = tuple(next((v for v in space if v[i] and not any(v[i+1:])), doubled)
                             for i, doubled in enumerate(doubles))
                first = canonical_small_filtration(restricted_gram(gram, rows)).stages[1]
                survives[space] = first.rank == 1 and not any(first.basis[0][1:])
            passed = sum(all(survives[s] for s in chain) for chain in chains)
            self.assertEqual(passed, 5)
            self.assertEqual(cert.lower, F(passed, len(chains)))

    def test_selected_adjacent_test_can_miss_a_lost_plane(self):
        # CCXXX §6.1. In the deletion word (1, 3, 2), the second
        # adjacent comparison passes even when the first one fails.
        original = ((1, 0, 0), (0, 2, 0), (0, 0, 3))
        scales = [1, 1, 1]
        planes = []
        for step in (None, 1, 3, 2):
            if step is not None:
                scales[step - 1] *= 2
            rows = tuple(tuple(a if j == i else 0 for j in range(3))
                         for i, a in enumerate(scales))
            gram = restricted_gram(original, rows)
            # Orthogonal grades stay lines. Compare their squared lengths.
            self.assertLess(gram[1][1], gram[2][2])
            result = canonical_small_filtration(gram)
            self.assertEqual(result.vertices, (0, 1, 2, 3))
            # The diagonal basis change preserves coordinate supports.
            planes.append({i + 1 for i, col in enumerate(zip(*result.stages[2].basis))
                           if any(col)})
        self.assertEqual(planes, [{1, 2}, {2, 3}, {1, 2}, {1, 2}])

    def test_rank_seven_and_odd_prime(self):
        for p in (2, 3):
            values = ((1, 1), (7, F(9, 10) * p**14))
            cert = bounds(values, prime=p)
            self.assertTrue(cert.cubic_minimum_certified)
            self.assertEqual(cert.lower, line_before_cube(7, p))
            self.assertEqual(cert.upper, F(p**7 - 1, p**8 - 1))
            self.assertTrue(cert.verify())
            # This allowance exceeds c_2/6 and uses the intersection term.
            wider = bounds(((1, 1), (7, F(5, 6) * p**14)), prime=p)
            self.assertTrue(wider.cubic_minimum_certified)
            self.assertEqual(wider.lower, cert.lower)
            outside = bounds(((1, 1), (7, F(4, 5) * p**14)), prime=p)
            self.assertFalse(outside.cubic_minimum_certified)
            self.assertEqual(outside.lower, F(p-1, p**8 - 1))

    def test_guaranteed_factorization_and_empty_cases(self):
        for data in ((), ((3, 2),), ((1, 1), (2, 25))):
            cert = bounds(data, prime=2)
            self.assertTrue(cert.exact and cert.verify())
            self.assertEqual(cert.lower, F(1))
        cert = bounds(((2, 1), (1, 4), (1, 25), (1, 50), (1, 100)), prime=2)
        self.assertEqual(cert.profile.guaranteed_ranks, (3,))
        self.assertEqual((cert.lower, cert.upper), (F(5, 21**2), F(9, 21**2)))
        self.assertTrue(cert.cubic_minimum_certified)

    def test_replay_and_invalid_inputs(self):
        stages = (stage(0, 1, 0, None), stage(2, 1, 2, 1), stage(3, 4, 1, 4))
        cert = persistence_probability_bounds(iter(stages), prime=2)
        self.assertEqual(cert, bounds(((2, 1), (1, 4)), prime=2))
        self.assertEqual(cert.prime, 2)
        self.assertTrue(cert.verify())
        self.assertTrue(cert.verify(stages, prime=2))
        self.assertFalse(cert.verify(stages, prime=3))
        self.assertFalse(cert.verify(stages[:-1]))
        self.assertFalse(cert.verify(stages[1:]))
        self.assertFalse(replace(cert, lower=cert.upper).verify())
        self.assertFalse(replace(cert, upper=F(1)).verify())
        self.assertFalse(replace(cert, cubic_minimum_certified=False).verify())
        self.assertFalse(replace(cert, profile=replace(cert.profile, modulus=4)).verify())
        for p in (True, False, -3, 0, 1, 4, 9, 49, 341, 2.0, F(2), "2"):
            with self.assertRaises(ValueError):
                bounds((), prime=p)
            with self.assertRaises(ValueError):
                persistence_probability_bounds(stages, prime=p)
            self.assertFalse(cert.verify(stages, prime=p))
        with self.assertRaises(ValueError):
            persistence_probability_bounds(stages[1:], prime=2)
        with self.assertRaises(ValueError):
            bounds(((1, 1), (1, 1)), prime=2)
        with self.assertRaises(ValueError):
            bounds(((1, 1.0),), prime=2)


if __name__ == "__main__":
    unittest.main()
