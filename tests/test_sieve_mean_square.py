"""Independent small cases and isolated replay of the Chapter CXCIII checks."""
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import unittest

import verify_sieve_mean_square as ms


class SieveMeanSquare(unittest.TestCase):
    def test_arrival_filter(self):
        self.assertEqual(ms.row_counts(12, 3), (2, 2, 8, 8))
        self.assertEqual(ms.row_counts(12, 3, hub=False), (1, 2, 5, 4))
        for n in (1, 2, 4, 13):
            with self.assertRaises(ValueError):
                ms.row_counts(12, n)

    def test_dyadic_endpoints(self):
        self.assertEqual(ms.digit_sum(Fraction(15, 8), 3), Fraction(7, 8))
        self.assertEqual(ms.digit_sum(2, 9), 0)

    def test_strict_jumps(self):
        # X=4, labels 3,5,7. Multiples strictly in (4,8) are 6,5,7.
        self.assertEqual(ms.jump_gram(4, 2), (3, -1))
        self.assertEqual(ms.jump_gram(12, 2), (10, -4))
        self.assertEqual(ms.jump_gram(12, 4), (15, -5))
        self.assertEqual(ms.jump_gram(12, 16), (15, -5))
        with self.assertRaises(ValueError):
            ms.jump_gram(4, 1)

    def test_integral(self):
        K, lo, hi = ms.jump_bounds(Fraction(1, 10))
        self.assertEqual(K, 10)
        self.assertLess(Fraction(202276465788, 10**12), lo)
        self.assertLess(hi, Fraction(202276465789, 10**12))
        for bad in (0, -1, 2):
            with self.assertRaises(ValueError):
                ms.jump_bounds(bad)

    def test_isolated_replay(self):
        script = Path(ms.__file__).resolve()
        outputs = []
        for args in ([], ["-O"]):
            replay = subprocess.run(
                [sys.executable, "-I", "-S", "-B", *args, str(script)],
                check=True, capture_output=True, text=True, timeout=60,
            )
            self.assertTrue(replay.stdout.endswith("All checks passed.\n"))
            self.assertIn("145 jump Gram comparisons", replay.stdout)
            outputs.append(replay.stdout)
        self.assertEqual(*outputs)
