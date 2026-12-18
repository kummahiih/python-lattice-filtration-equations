"""Cross-check the lattice construction against direct divisibility and counting."""
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path
import subprocess
import sys
import unittest

from lattice_filtration_equations import sieve_family as family
from lattice_filtration_equations.divisibility_walk import network as original


def is_prime(i):
    return i > 1 and all(i % a for a in range(2, isqrt(i) + 1))


class FamilyTests(unittest.TestCase):
    def test_strikes_from_independent_divisor_lists(self):
        for n in range(2, 101):
            divisors = {j: [i for i in range(2, j) if j % i == 0]
                        for j in range(2, n + 1)}
            for t in (0, 2, 3, 5, 7, n):
                rows = family.stage_rows(n, t)
                for j, ds in divisors.items():
                    expect = ds[:1] if ds and ds[0] <= t else ds
                    self.assertEqual([i for i in rows if j in rows[i]], expect)
            self.assertEqual(rows, family.ranked_rows(n))
            self.assertEqual(rows, family.allocation(n, 1))
            for p, children in rows.items():
                self.assertEqual(min(children), p*p)

    def test_grams_and_category_boundaries(self):
        for n in (2, 4, 9, 12, 16):
            ref = original(n)
            uncut = family.network(n, 0)
            self.assertEqual(uncut.arcs, ref.arcs)
            self.assertEqual(uncut.lattice.gram, ref.lattice.gram)
            prev = uncut
            for t in (2, 3, n):
                walk = family.network(n, t)
                self.assertLessEqual(walk.arcs, prev.arcs)
                self.assertEqual(walk.term.sinks, set(range(1, n + 1)))
                self.assertEqual(walk.term.sources, walk.term.sinks)
                mass = sum(d*d for d in walk.degrees)
                for p in (2, 3, 6):
                    selected = sum(d*d for d in walk.degrees[p-1::p])
                    self.assertEqual(walk.mass(p), Fraction(selected, mass))
                prev = walk
            active = sum(is_prime(p) for p in range(2, isqrt(n) + 1))
            self.assertEqual(family.products(walk.term), 2*active + 2)

    def test_allocation_extremes_and_intermediate(self):
        n = 120
        for theta in (0, Fraction(2, 5), 1):
            rows = family.allocation(n, theta)
            children = [j for items in rows.values() for j in items]
            self.assertEqual(sorted(children), [j for j in range(2, n + 1) if not is_prime(j)])
            for p, items in rows.items():
                self.assertTrue(is_prime(p))
                for j in items:
                    self.assertEqual(j % p, 0)
                    self.assertLessEqual(p*p, j)
        self.assertIn(30, family.allocation(30, 0)[5])
        self.assertIn(30, family.allocation(30, 1)[2])

    def test_small_exhaustive_prefix_bounds(self):
        for n in (9, 12, 18, 25, 30):
            rows = family.ranked_rows(n)
            loads = sorted(map(len, rows.values()), reverse=True)
            options = [[p for p in rows if j % p == 0]
                       for j in range(4, n + 1) if not is_prime(j)]
            for choice in product(*options):
                other = sorted((choice.count(p) for p in rows), reverse=True)
                for k in range(1, len(loads) + 1):
                    self.assertLessEqual(sum(other[:k]), sum(loads[:k]))

    def test_six_and_coefficients(self):
        a = family.network(12, 3)
        b = family.network(12, 3, move_to_three=(6,))
        self.assertEqual((family.products(a.term), family.products(b.term)), (6, 6))
        self.assertEqual((a.mass(2), b.mass(2)), (Fraction(14, 47), Fraction(45, 182)))
        self.assertEqual(family.coefficients(0), (0, 1, 1))
        self.assertEqual(family.coefficients(3), (Fraction(7, 6), Fraction(2, 27), Fraction(1, 9)))
        for k in (2, 3, 5):
            for t in (2, 5, 7):
                ps = [p for p in range(2, t + 1) if is_prime(p)]
                # Count residues in one exact period, independently of the Euler product.
                period = prod(ps)
                counts = [0] * (len(ps) + 1)
                for i in range(1, period + 1):
                    j = next((j for j, p in enumerate(ps) if i % p == 0), len(ps))
                    counts[j] += 1
                w = Fraction(counts[-1], period)
                a, b, residue = family.coefficients(t, k)
                self.assertEqual(residue, w*w)
                self.assertEqual(a + w**k, 1 + sum(Fraction(c, period)**k for c in counts[:-1]))
                self.assertEqual(b, w**k * prod(1 - Fraction(1, p**k) for p in ps))

    def test_invalid_assignments(self):
        for transfer in ((3,), (6, 6), (0,), (18,), (6.0,)):
            with self.assertRaises(ValueError):
                family.network(12, 3, move_to_three=transfer)
        for args in ((12, 0), (8, 8)):
            with self.assertRaises(ValueError):
                family.network(*args, move_to_three=(6,))
        for args in ((-1, 2), (2, True), (2, 1), (3.0, 2)):
            with self.assertRaises(ValueError):
                family.coefficients(*args)
        for theta in (True, 0.5, 2, -1):
            with self.assertRaises(ValueError):
                family.allocation(12, theta)

    def test_offline_manuscript_replay(self):
        script = Path(__file__).resolve().parents[1] / "verify_sieve_family.py"
        run = subprocess.run([sys.executable, "-I", "-S", "-B", str(script)],
                             check=True, stdout=subprocess.PIPE, text=True)
        self.assertIn("1/2 1/6 1/15 4/105 8/385 16/1001 192/17017", run.stdout)
        self.assertIn("All enclosures and sign tests passed.", run.stdout)

    def test_completed_degree_sum(self):
        for n in range(2, 101):
            degrees = [n-1] + [1]*(n-1)
            for parent, children in family.stage_rows(n, isqrt(n)).items():
                degrees[parent-1] += len(children)
                for child in children:
                    degrees[child-1] += 1
            if n in (2, 3, 4, 6, 12, 25, 32):
                self.assertEqual(tuple(degrees), family.network(n, isqrt(n)).degrees)
            primes = [p for p in range(2, n+1) if is_prime(p)]
            labels = [next(p for p in primes if j % p == 0)
                      for j in range(2, n+1)]
            for k in (1, 2, 3, 6):
                by_label = sum(d**k for d in degrees)
                by_row = sum(labels.count(p)**k for p in primes)
                self.assertEqual(by_label, (n-1)**k + by_row
                                 + (n-1-len(primes))*2**k)


if __name__ == "__main__":
    unittest.main()
