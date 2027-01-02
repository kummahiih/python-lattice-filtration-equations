"""CCXXX. Independent small prime flags and arithmetic replay checks."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations, product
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


def ambient_histories(chains, ranks, p):
    """Observe all cuts on one ambient flag, before counting repeated traces."""
    histories = Counter()
    for chain in chains:
        history = []
        for space in chain:
            start = 0
            row = []
            for n in ranks:
                stop = start + n
                grade = {v[start:stop] for v in space if not any(v[stop:])}
                drops = next(h for h in range(n + 1) if p**(n-h) == len(grade))
                row.append((drops, dual_hit(grade), primal_hit(grade)))
                start = stop
            history.append(tuple(row))
        histories[tuple(history)] += 1
    return histories


def direct_bounds(histories, ranks, p, squares):
    """Apply the reference tests without insertion words or component splitting."""
    tests = []
    for i, (r, s) in enumerate(zip(ranks, ranks[1:])):
        q = F(squares[i+1]**r, squares[i]**s)
        m = max(r, s)
        if q > p**(2*r*s):
            tests.append("free")
        elif m == 1 or (p**(2*r*s) / q)**(5*m-4) < F(4, 3)**(3*r*s):
            tests.append("axes")
        else:
            tests.append("reverse")
    lo = hi = 0
    for history, count in histories.items():
        safe = ordered = True
        for row in history:
            for i, test in enumerate(tests):
                x, dual, _ = row[i]
                y, _, primal = row[i+1]
                left = squares[i] * p**(2*x)
                right = squares[i+1] * p**(2*y)
                ordered &= left**ranks[i+1] < right**ranks[i]
                if test == "axes":
                    safe &= not (dual and primal)
                elif test == "reverse":
                    safe &= x == 0 or y == ranks[i+1]
        lo += count * safe
        hi += count * ordered
    total = sum(histories.values())
    return F(lo, total), F(hi, total), "reverse" not in tests


def two_runs(p, independent=False):
    """Enumerate all words and internal flags, with no component splitting.

    Grade widths are (2,1) | (1,2,1). The first plane has only an
    outgoing test. The second plane sees both tests.
    """
    line = ((0, False, True), (1, True, False))
    planes = [tuple((i, dual_hit(space), primal_hit(space))
                    for i, space in enumerate(flag)) for flag in flags(2, p)]
    middle = planes
    if independent:
        # Keep each marginal but deliberately break the common history.
        middle = [tuple((h, d, z) for (h, d, _), (_, _, z) in zip(f, g))
                  for f, g in product(planes, repeat=2)]
    choices = tuple(product(Counter(planes).items(), Counter(middle).items()))
    histories = Counter()
    for word in set(permutations((0, 0, 1, 2, 3, 3, 4))):
        # The lift exponent counts increasing pairs in deletion order.
        lifts = p**sum(x < y for i, x in enumerate(word) for y in word[i+1:])
        prefixes = [tuple(word[:k].count(i) for i in range(5)) for k in range(8)]
        for (first, m), (inner, n) in choices:
            history = tuple((first[a], line[b], line[c], inner[d], line[e])
                            for a, b, c, d, e in prefixes)
            histories[history] += lifts * m * n
    return histories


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

    def test_bounds_against_complete_ambient_histories(self):
        for p in (2, 3):
            chains = {n: tuple(flags(n, p)) for n in (2, 3, 4)}
            self.assertEqual(len(chains[4]), 315 if p == 2 else 2080)
            ratios = (F(5, 4), p, p*p, F(19, 20)*p*p, p*p+1)
            for ranks in ((1, 1), (2, 1), (1, 2), (2, 2), (1, 1, 1),
                          (1, 2, 1), (1, 1, 2), (2, 1, 1)):
                histories = ambient_histories(chains[sum(ranks)], ranks, p)
                for gaps in product(ratios, repeat=len(ranks)-1):
                    scale = [F(1)]
                    for gap in gaps:
                        scale.append(scale[-1] * gap)
                    squares = tuple(x**n for x, n in zip(scale, ranks))
                    with self.subTest(p=p, ranks=ranks, squares=squares):
                        lo, hi, all_cuts = direct_bounds(histories, ranks, p, squares)
                        cert = bounds(zip(ranks, squares), prime=p)
                        self.assertEqual((cert.lower, cert.upper), (lo, hi))
                        self.assertEqual(cert.exact, lo == hi)
                        self.assertTrue(cert.verify())
                        # At most three grades give at most one run of exposed
                        # cuts. In general equality is tested per component.
                        self.assertEqual(cert.cubic_minimum_certified,
                                         all_cuts or lo == hi)

    def test_shared_plane_and_componentwise_cubic_certificate(self):
        for p in (2, 3):
            ranks = (2, 1, 1, 2, 1)
            # At the first cut a left drop before the right one ties
            # the means. Thus this run is exact despite missing the cutoff.
            # The other run has certified cuts and unequal endpoints.
            scale = (p+1) * (p*p + 1)
            squares = (1, p, scale, (scale*p*p)**2, scale*p**4)
            histories = two_runs(p)
            self.assertEqual(sum(histories.values()),
                             prod((p**k - 1) // (p - 1) for k in range(1, 8)))
            lo, hi, all_cuts = direct_bounds(histories, ranks, p, squares)
            wrong, same_hi, _ = direct_bounds(two_runs(p, independent=True), ranks, p, squares)
            if p == 2:
                self.assertEqual((lo, hi, wrong), (F(19, 2205), F(17, 735), F(11, 2205)))
            self.assertNotEqual(wrong, lo)
            self.assertEqual(same_hi, hi)
            self.assertFalse(all_cuts)
            self.assertLess(lo, hi)
            cert = bounds(zip(ranks, squares), prime=p)
            self.assertEqual((cert.lower, cert.upper), (lo, hi))
            self.assertTrue(cert.cubic_minimum_certified)
            self.assertTrue(cert.verify())

            # Relax just the tie. One component now has neither reason
            # to certify attainment, although the guaranteed cut remains.
            relaxed = (1, p+1, *squares[2:])
            lo2, hi2, _ = direct_bounds(histories, ranks, p, relaxed)
            self.assertEqual(lo2, lo)
            self.assertGreater(hi2, hi)
            changed = bounds(zip(ranks, relaxed), prime=p)
            self.assertEqual((changed.lower, changed.upper), (lo2, hi2))
            self.assertFalse(changed.cubic_minimum_certified)

    def test_strict_cutoff_and_mean_tie(self):
        for sign in (-1, 0, 1):
            # theta = c_2 at determinant 12. Tiny displacements are exact.
            cert = bounds(((1, 1), (2, 12 + F(sign, 10**80))), prime=2)
            self.assertEqual(cert.cubic_minimum_certified, sign > 0)
            self.assertEqual(cert.lower, F(5 if sign > 0 else 3, 21))
            self.assertEqual(cert.upper, F(3, 7))
        histories = ambient_histories(flags(3, 2), (2, 1), 2)
        self.assertEqual(direct_bounds(histories, (2, 1), 2, (1, 2)),
                         (F(1, 7), F(1, 7), False))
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
