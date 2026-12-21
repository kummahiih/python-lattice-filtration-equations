"""Independent checks for the full-integral calculation in Chapter CXCIII."""

from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys
import unittest

import check_autocorrelation as ac


class Autocorrelation(unittest.TestCase):
    def test_exact_moments(self):
        # At p=q=1 the integrand is u^2*(2u-1)^r. Odd moments do not vanish.
        cells = ac._cells(1, 1)
        for r in range(ac.MOMENTS):
            if r % 2:
                target = F(1, 2*(r+2))
            else:
                target = (F(1, r+1) + F(1, r+3))/4
            self.assertEqual(ac._moment(1, 1, cells, r), target)

    def test_base_value(self):
        # Compare with log(2*pi)-EulerGamma, used only as a regression check.
        lo, hi = ac.autocorrelation(1, 1)
        self.assertLess(F("1.260661401507812"), lo)
        self.assertLessEqual(lo, hi)
        self.assertLess(hi, F("1.260661401507813"))

    def test_change_of_period_and_reciprocity(self):
        # The same integral can use a longer period or y -> y/lambda.
        for p, q in [(3, 2), (7, 5), (11, 10)]:
            lo, hi = ac.autocorrelation(p, q)
            a, b = ac.autocorrelation(2*p, 2*q)
            c, d = ac.autocorrelation(q, p)
            self.assertLessEqual(max(lo, a, F(p, q)*c), min(hi, b, F(p, q)*d))

    def test_full_integral_coefficient(self):
        # Separate the two candidate constants at these three finite scales.
        for n in (10, 100, 1000):
            lo, hi = ac.coefficient(n)
            self.assertLessEqual(lo, hi)
            self.assertLess(hi-lo, F(4, 10**11))
            self.assertLess(-F(3, 4), lo)
            self.assertLess(hi, -F(3, 4) + F(1, n))
            self.assertGreater(-F(1, 4) - hi, F(2, 5))

    def test_invalid_inputs(self):
        for bad in (0, -1, 1.5, True):
            with self.assertRaises(ValueError):
                ac.autocorrelation(bad, 1)
            with self.assertRaises(ValueError):
                ac.autocorrelation(1, bad)
            with self.assertRaises(ValueError):
                ac.coefficient(bad)

    def test_isolated_replay(self):
        for flags in ([], ["-O"]):
            replay = subprocess.run(
                [sys.executable, "-I", "-S", "-B", *flags, str(Path(ac.__file__).resolve())],
                check=True, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(replay.stdout.splitlines(), [
                "-0.706172 < C(1/10) < -0.706171",
                "-0.745331 < C(1/100) < -0.745330",
                "-0.749530 < C(1/1000) < -0.749529",
                "All checks passed.",
            ])


if __name__ == "__main__":
    unittest.main()
