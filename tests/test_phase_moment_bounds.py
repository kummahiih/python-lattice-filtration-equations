"""Rational bounds for the common phase moments of the 150-site example."""
from fractions import Fraction as Q
import unittest


def cos6(t):
    return 1 - t**2 / 2 + t**4 / 24 - t**6 / 720


class PhaseMomentBoundsTests(unittest.TestCase):
    def cosine_box(self, multiple, scale, low, high):
        """Enclose scale * cos(multiple * pi) by alternating partial sums."""
        a = multiple * Q("3.14159")
        b = multiple * Q("3.14160")
        self.assertTrue(0 < a < b and b**2 < 2)
        # Cosine decreases on this interval. Use opposite endpoints.
        self.assertLess(Q(low), scale * cos6(b))
        self.assertLess(scale * (cos6(a) + a**8 / 40320), Q(high))
        return Q(low), Q(high)

    def test_five_period_phase_block(self):
        x0, x1 = self.cosine_box(Q(9, 25), 2, "0.85", "0.86")
        y0, y1 = self.cosine_box(Q(4, 15), 2, "1.33", "1.34")
        t0, t1 = self.cosine_box(Q(1, 15), 1, "0.978", "0.979")

        # t = Re(w). Bound D = |1+w|, C = |x-yw| and R = |x+y-1-w|.
        d0, d1 = Q("1.98"), 2
        c0, c1 = Q("0.47"), Q("0.55")
        r1 = Q("0.31")
        self.assertTrue(d0**2 < 2 + 2 * t0 < 2 + 2 * t1 < d1**2)
        self.assertTrue(0 < x0 < x1 < y0 < y1 and 0 < t0 < t1 < 1)
        self.assertLess(c0**2, (y0 - x1)**2 + 2 * x0 * y0 * (1 - t1))
        self.assertLess((y1 - x0)**2 + 2 * x1 * y1 * (1 - t0), c1**2)
        self.assertGreater(x0 + y0 - 1 - t1, 0)
        self.assertLess((x1 + y1 - 1 - t0)**2 + 1 - t0**2, r1**2)

        # Triangle inequalities for the two averaged cubic identities.
        m1_low, m1_high, m2_high = Q("0.20"), Q("0.33"), Q("0.25")
        self.assertLess(m1_low, c0 / (d1 + r1))
        self.assertGreater(d0, r1)
        self.assertLess(c1 / (d0 - r1), m1_high)
        self.assertLess((c1 * m1_high + r1) / d0, m2_high)

        # Squared Frobenius norm of the three-by-three phase Gram matrix.
        self.assertEqual(3 + 4 * m1_low**2, Q("3.16"))
        upper = 3 + 4 * m1_high**2 + 2 * m2_high**2
        self.assertEqual(upper, Q("3.5606"))
        self.assertLess(upper, Q("3.6"))
