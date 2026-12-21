"""Independent small cases and isolated replay of the Chapter CXCIII checks."""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import subprocess
import sys
import unittest

import verify_sieve_mean_square as ms


class SieveMeanSquare(unittest.TestCase):
    def test_signed_meetings_for_k_walkers(self):
        # Every ordered k-tuple has the same stationary mass 1/L_N**k.
        # Work in units of that mass, allowing repeated origins.
        for n in (3, 9):
            for m in range(1, 7):
                _, rows = ms._graph(n*m)
                row = rows[n]
                self.assertEqual(len(row), m)
                leftover = row[-1:] if row[-1][1] else []
                for k in range(1, 6):
                    with self.subTest(n=n, m=m, k=k):
                        signed = unpaired = positive = 0
                        for steps in product(row, repeat=k):
                            signed += prod(1 if kept else -1 for _, kept in steps)
                            unpaired += all(step in leftover for step in steps)
                            positive += 1
                        self.assertEqual(unpaired, m % 2)
                        self.assertEqual(signed, unpaired)
                        # Giving every tuple score +1 loses the uniform bound.
                        self.assertEqual(positive, m**k)
                        if m in (3, 5):
                            self.assertGreater(positive, 1)

    def test_arrival_filter(self):
        self.assertEqual(ms.row_counts(12, 3), (2, 2, 8, 8))
        self.assertEqual(ms.row_counts(12, 3, hub=False), (1, 2, 5, 4))
        self.assertEqual(ms.row_counts(12, 9), (1, 0, 1, 0))
        for n in (1, 2, 4, 13):
            with self.assertRaises(ValueError):
                ms.row_counts(12, n)

    def test_histogram(self):
        # Three equally likely labels. Every bin has density 2 and width 1/6.
        self.assertEqual(ms.meeting_histogram(12), {
            7: (Fraction(1, 2), Fraction(2, 3), 2),
            9: (Fraction(2, 3), Fraction(5, 6), 2),
            11: (Fraction(5, 6), 1, 2),
        })
        # Retain the last cell in full even when the ratio exceeds one.
        self.assertEqual(ms.meeting_histogram(3), {
            3: (Fraction(2, 3), Fraction(4, 3), Fraction(3, 2)),
        })
        for bad in (2, 3.5):
            with self.assertRaises(ValueError):
                ms.meeting_histogram(bad)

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

    def test_window_endpoints(self):
        # At X=4 each of the rows 3,5,7 contributes one interior jump.
        # Row 3 starts active. Only rows 5 and 7 end active.
        excess = {(N, n): ms.row_counts(N, n)[2] - ms.row_counts(N, n)[3]
                  for N in range(4, 8) for n in range(3, N+1, 2)}
        self.assertEqual(ms._bit_jumps(excess, 4), (3, 1, 2))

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
            self.assertIn("144 distinct pairs", replay.stdout)
            self.assertIn("62 conditional laws", replay.stdout)
            self.assertIn("15 interior, 3 left and 8 right jumps", replay.stdout)
            outputs.append(replay.stdout)
        self.assertEqual(*outputs)
