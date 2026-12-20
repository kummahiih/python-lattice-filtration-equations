"""Cross-check the replay with Ramanujan traces and explicit error images.

Run python -m unittest discover -s tests -p test_quantum_sieve_verifier.py -v.
"""
from functools import cache
from itertools import combinations, product
from math import gcd
import unittest

import verify_quantum_sieve as v


@cache
def ramanujan(n, exponent):
    """Integer trace of a root power, by the divisor formula."""
    total = 0
    g = gcd(n, exponent)
    for d in range(1, g+1):
        if g % d:
            continue
        quotient = n//d
        sign = 1
        for p in range(2, quotient+1):
            if quotient % p == 0:
                quotient //= p
                sign *= -1
                if quotient % p == 0:
                    sign = 0
                    break
        total += d*sign
    return total


def trace_square(n, terms):
    """Sum of absolute squares over the Galois conjugates."""
    return sum(c*f*ramanujan(n, (e-b) % n)
               for e, c in terms for b, f in terms)


def images(n, words, radius):
    for w in words:
        for a, b in product(range(-radius, radius+1), range(-1, 2)):
            yield {(x+a) % n: [(e+b*x, c) for e, c in w[x]] for x in w}


class ExactChecks(unittest.TestCase):
    def test_basis_against_trace(self):
        for n in (1, 2, 4, 6, 15, 30, 180, 420, 450):
            for m in range(1, n+1):
                if n % m:
                    continue
                terms = [(i*n//m, 1) for i in range(m)]
                for extra in ([], [(-1, -3), (2*n, 1)]):
                    polynomial = terms + extra
                    r = v.reduce_root(n, polynomial)
                    self.assertEqual(not r, trace_square(n, polynomial) == 0)
                    residual = polynomial + [(i, -c) for i, c in r.items()]
                    self.assertEqual(trace_square(n, residual), 0)

    def test_site_basis_gram(self):
        for q, periods, kind, a in ((5, 6, "frequency", 1), (7, 2, "golden", 1),
                                     (5, 6, "radius", 4), (5, 6, "chirp", 4)):
            n, words = v.sample(q, periods, kind)
            states = list(images(n, words, a))
            self.assertEqual(len(states), 6*(2*a+1))
            for w in states:
                self.assertTrue(all(trace_square(n, t) > 0 for t in w.values()))
            for u, w in combinations(states, 2):
                terms = [(e-f, c*d) for x in u.keys() & w.keys()
                         for e, c in u[x] for f, d in w[x]]
                self.assertEqual(trace_square(n, terms), 0)

    def test_first_uniform_obstruction(self):
        n, (u, w) = v.sample(5, 6, "frequency")
        self.assertEqual(v.failures(n, (u, w), 2, 1), set())
        self.assertEqual(v.failures(n, (u, w), 3, 1),
                         {(0, 0, 6, 0), (0, 0, -6, 0)})
        self.assertEqual(v.overlap(n, u, u, 6, 0), {0: len(u)})
        self.assertEqual(v.overlap(n, w, w, 6, 0), {})

    def test_radial_hypothesis(self):
        u, w = (v.constant(range(r, 90, 30)) for r in (21, 5))
        for a in range(1, 7):
            self.assertEqual(v.failures(90, (u, w), a, 1), set())
        self.assertIn((0, 1, 14, 0), v.failures(90, (u, w), 7, 1))

    def test_bad_sites(self):
        n, words = v.sample(5, 6, "frequency")
        words[0][3] = ((0, 1), (n//2, 1))
        with self.assertRaises(ArithmeticError):
            v.failures(n, words)
        del words[0][3]
        with self.assertRaises(ArithmeticError):
            v.check_supports(n, words, 5)

    def test_flat_counterexample(self):
        n, (u, w) = v.sample(7, 2, "signs")
        self.assertEqual(v.overlap(n, u, u, 0, 2), {})
        self.assertEqual(v.overlap(n, w, w, 0, 2), {0: -2})
        self.assertEqual(len(w), 16)

    def test_crossings_and_ranks(self):
        n, (u, w) = v.sample(7, 2, "golden")
        self.assertEqual([x for x in w if x < n//2 and x-2 in u], [77, 119, 161, 203])
        self.assertEqual([x for x in w if x < n//2 and x+2 in u], [7, 49, 91, 133])
        self.assertEqual(v.crossing_lattice(7), (4, [0, 0, 3], 108))
        self.assertEqual(v.crossing_lattice(11), (24, [0, 0, 23], 24*3**23))
        self.assertEqual(v.rank([{0: 6, 1: 9}, {0: 4, 1: 6}, {}]), 1)

    def test_short_frequency_and_flipped_sign(self):
        for periods in range(1, 6):
            with self.assertRaises(ArithmeticError):
                v.decoder(periods)
            bad = v.failures(*v.sample(5, periods, "frequency"))
            self.assertTrue(any(i != j for i, j, _, _ in bad))
        n, (u, w) = v.sample(5, 6, "frequency")
        w[35] = v.ONE
        self.assertIn((0, 1, 2, 0), v.failures(n, (u, w)))

    def test_wide_shifts(self):
        for b in (1, 2):
            n, (u, w) = v.three_bands(b)
            self.assertFalse(v.failures(n, (u, w), 14, b))
            self.assertEqual(v.overlap(n, u, u, 30, 0), {0: len(u)})
            self.assertEqual(v.overlap(n, w, w, 30, 0), {0: -len(w)//2})


if __name__ == "__main__":
    unittest.main()
