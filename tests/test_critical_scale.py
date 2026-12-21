import unittest
from cmath import exp
from fractions import Fraction as F
from math import isqrt, log

from lattice_filtration_equations import critical_scale as c


class CriticalScaleTests(unittest.TestCase):
    def test_graph_roots_and_halving(self):
        for N in range(3, 33):
            for n in range(3, N+1, 2):
                L, rr, dd = c.walker_probabilities(N, n)
                # The numerator and denominator are perfect squares.
                r = F(isqrt(rr.numerator), isqrt(rr.denominator))
                d = F(isqrt(dd.numerator), isqrt(dd.denominator))
                self.assertEqual((r*r, d*d), (rr, dd))
                self.assertEqual(L*(r-d), (N//n) % 2)

    def test_full_period_gram_and_reset(self):
        for d in range(1, 11):
            P = 1 << d
            expected = tuple(P//(1 << j) for j in range(d)) + (P,)
            self.assertEqual(c.period_gram(d), tuple(
                tuple(expected[i] if i == j else 0 for j in range(d+1))
                for i in range(d+1)))
            for k in range(1, 2*P+1):
                self.assertEqual(sum((1 << j)*x for j, x in enumerate(c.direct_jumps(k, d))),
                                 1-P*int(k % P == 0))

    def test_three_independent_counts(self):
        for X in range(4, 65):
            for T in (2, 5, F(11, 3), X):
                E = c.row_energies(X, T, 5)
                w = c.cofactor_classes(X, T, 5)
                self.assertEqual(E, c.brute_energies(X, T, 5))
                self.assertEqual(E, tuple(sum(w[j:]) for j in range(6)))
                self.assertTrue(all(E[j] >= 2*E[j+1] for j in range(5)))
        # No positive tail, so an unconditional limiting ratio is invalid.
        self.assertEqual(c.row_energies(24, 2, 4)[-2:], (0, 0))

    def test_bulk_and_boundary_controls(self):
        logs = []
        for X, T in ((256, 32), (4096, 256), (65536, 4096)):
            E = c.row_energies(X, T, 3)
            logs.append(abs(F(E[1], E[0])-F(1, 2)))
        self.assertGreater(logs[0], logs[-1])
        self.assertEqual(c.row_energies(24, 8, 3), (40, 15, 5, 1))
        for q in (6, 10, 14):
            E = c.row_energies(1 << q, 1 << q, q)
            w = c.cofactor_classes(1 << q, 1 << q, q)
            self.assertEqual(E, tuple(sum(w[j:]) for j in range(q+1)))
            self.assertEqual(F(E[q-1], E[q-2]), F(1, 3))

    def test_mersenne_prime_and_composite(self):
        for d, is_prime in ((2, True), (3, True), (4, False),
                            (5, True), (6, False), (7, True), (11, False)):
            P = 1 << d
            m = P-1
            self.assertEqual(c.prime(m), is_prime)
            self.assertEqual(c.walsh_sums(d), (m,) + (-1,)*m)
            self.assertEqual(F(m, P)+m*F(1, m*P), 1)
            self.assertEqual(c.period_gram(d)[1][1]*2, P)

    def test_refinements(self):
        for X, T in ((25, 9), (23, F(23, 11)), (63, F(63, 31)), (100, 25)):
            for d in range(1, 6):
                a = c.cofactor_classes(X, T, d)
                b = c.cofactor_classes(X, T, d+1)
                if min(b) == 0:
                    continue
                self.assertEqual(a[-1], sum(b[-2:]))
                gain = c.parity_ratio(b)-c.parity_ratio(a)
                self.assertEqual(gain, c.refinement_gain(a[0], *b[-2:], d))
                self.assertEqual(gain == 0, b[-2] == b[-1])
        self.assertEqual(c.parity_ratio((14, 5, 1)), F(21, 5))
        self.assertEqual(c.refinement_gain(14, 5, 1, 1), F(28, 15))

    def test_dyadic_approximation_obstruction(self):
        for j in range(16):
            for denom in range(2, 13):
                for numer in range(1, denom):
                    self.assertEqual(c.dyadic_cell_control(j, F(numer, denom)), (0, 0))
        self.assertEqual(c.four_cell_defect((0, 1, 1, 1)), -1)
        # Non-dyadic scale 3 violates the annihilator: the floor changes
        # only in the fourth cell, so this is not a full Nyman-Beurling obstruction.
        u = F(2, 5)
        vals = tuple((k+u)/3 - (k+u)//3 for k in range(4))
        self.assertEqual(c.four_cell_defect(vals), -1)

    def test_polynomial_off_line(self):
        for z in (F(-2, 3), F(-3, 4)):
            self.assertEqual(c.scale_polynomial(z), 0)
            self.assertNotEqual(2*z*z, 1)
        for sigma, t in c.control_ordinates():
            self.assertTrue(0 < sigma < 1 and sigma != 0.5)
            self.assertLess(abs(c.scale_polynomial(exp(-complex(sigma, t)*log(2)))), 1e-12)

        sigma, t = c.indicator_control_ordinate()
        self.assertTrue(0.5 < sigma < 1)
        z = exp(-complex(sigma, t)*log(2))
        self.assertLess(abs(1+z+z**3), 1e-12)

    def test_histogram_and_paired_formula(self):
        # N=12 occupied cells are exactly [1/2,1), and M_12=1/2.
        s = complex(0.6, 2)
        expected = (1-exp(-s*log(2)))/(s*(0.5**0.6))
        self.assertAlmostEqual(c.histogram_power(12, s.real, s.imag), expected)
        for sigma in (0.4, 0.5, 0.6):
            t = 14.134725141734695
            v = c.paired_mellin(sigma, t, 30000)/log(2)**sigma
            tail = (60001**(-sigma)/sigma)/log(2)**sigma
            f = c.histogram_power(120000, sigma, t)
            # Analytic symmetric-difference bound; no assumption on zeros.
            delta = 5/(120000**0.5)
            mass = log(2)
            norm_error = delta**sigma/(sigma*(mass-delta)**sigma)
            norm_error += sigma*delta/(mass-delta)**(sigma+1)/sigma
            self.assertLessEqual(abs(f-v), tail+norm_error+1e-10)


if __name__ == "__main__":
    unittest.main()
