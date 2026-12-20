"""CXCII. Regression checks for the two proofs and the walker experiment."""

import cmath
from fractions import Fraction as F
import importlib.util
import math
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "src" / "lattice_filtration_equations" / "sieve_zero_certificate.py"
spec = importlib.util.spec_from_file_location("sieve_zero_certificate", SCRIPT)
cert = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cert)


class TestWalkerAmplitudes(unittest.TestCase):
    def test_three_four_one(self):
        for x, y in ((1, 0), (-1, 0), (0, 1), (F(3, 5), F(-4, 5))):
            # For z = x + iy on the unit circle, evaluate (1 + z)^2.
            self.assertEqual(x*x + y*y, 1)
            real = 1 + 2*x + x*x - y*y
            imag = 2*y + 2*x*y
            self.assertEqual(real**2 + imag**2, 2 * (3 + 4*x + x*x - y*y))

    def test_disk(self):
        bounds = cert.certify()
        self.assertTrue(all(isinstance(x, F) for x in bounds.values()))
        self.assertEqual(bounds["center_real"], F(1, 2))
        t, r = bounds["center_imag"], bounds["radius"]
        self.assertEqual((t-r, t+r), (F(14125, 1000), F(14145, 1000)))
        self.assertEqual(bounds["contraction_upper"], F(41, 100))
        self.assertEqual(2 * bounds["quadratic_lower"], F(1, 3000))
        self.assertLess(bounds["value_upper"] / bounds["slope_lower"]
                        + bounds["contraction_upper"] * r, r)
        self.assertLess(bounds["value_upper"] + bounds["remainder_upper"],
                        bounds["slope_lower"] * r)

    def test_insufficient_precision_and_asymmetry_fail(self):
        for key, value, reason in (("TERMS", 4, "log series error"),
                                   ("DEGREE", 8, "exponential series error"),
                                   ("REAL", 99, "reflected disk")):
            with self.subTest(key=key), patch.object(cert, key, value):
                with self.assertRaisesRegex(ArithmeticError, reason):
                    cert.certify()

    def test_powers_against_standard_library(self):
        # A floating-point cross-check only. The proof uses rational bounds.
        c = complex(cert.REAL, cert.IMAG) / cert.DEN
        log_two = cert._log_series(F(1, 3))
        for n in (1, 2, 3, 100, 256, 397, 399):
            ell = cert._scaled_log(n, log_two)
            self.assertLess(abs(ell / cert.SCALE - math.log(n)), 2.2e-14)
            a, b = cert._scaled_power(ell)
            approx = complex(a, b) / cert.SCALE
            self.assertLess(abs(approx - cmath.exp(-c * math.log(n))), 4e-13)

    def test_chapter_examples(self):
        output = subprocess.run(
            [sys.executable, "-I", "-S", "-B", str(ROOT / "verify_sieve_amplitudes.py")],
            check=True, text=True, capture_output=True,
        )
        self.assertTrue(output.stdout.rstrip().endswith("All checks passed."))


if __name__ == "__main__":
    unittest.main()
