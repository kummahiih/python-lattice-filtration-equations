"""CLXXVIII. Erase whole readings, not individual scalar coordinates."""
from itertools import combinations, product
from unittest import TestCase

from sympy import Matrix

from lattice_filtration_equations.quarter_shell import analyse, channels, excess, sample
from lattice_filtration_equations.shell_erasures import deletion_excess, resilient


class ErasureTests(TestCase):
    def test_sizes_and_all_deletions(self):
        for n in range(1, 13):
            quick, parity = resilient(n), resilient(n, parity_only=True)
            self.assertEqual(len(quick), max(4, n+1))
            self.assertEqual(len(parity), 4 if n == 1 else n+1+(n % 2 == 0))
            extra = (1, 1, 1, 2, 2)+(1,)*(n-4) if n >= 4 and n % 2 == 0 else (1,)*len(quick)
            self.assertEqual(deletion_excess(quick), extra)
            self.assertEqual(deletion_excess(parity), (1,)*len(parity))
            self.assertEqual(excess(quick), 1)

    def test_cofactor_certificates(self):
        for n in range(3, 11):
            a, b = channels(resilient(n))
            c = [1]*n + [-1] if n % 2 else [1]*(n+1)
            if n % 2:
                c[1:n:2] = [-1]*(n//2)
            d = c if n % 2 else [1, 1, 1, 2, 2]+[1]*(n-4)
            for block, coeffs in ((a, c), (b, d)):
                self.assertEqual(Matrix([coeffs])*block, Matrix.zeros(1, n))
                signed = [(-1)**i * block.extract([j for j in range(n+1) if j != i],
                                                  range(n)).det() for i in range(n+1)]
                self.assertEqual([x*signed[0] for x in signed], coeffs)

    def test_recover_every_puncture(self):
        for n in range(1, 7):
            w = tuple(j*j-8*j+1 for j in range(2*n))
            for rows in {resilient(n), resilient(n, parity_only=True)}:
                readings = sample(rows, w)
                for i, cost in enumerate(deletion_excess(rows)):
                    chart = analyse(rows[:i]+rows[i+1:])
                    self.assertEqual(chart.recover(readings[:i]+readings[i+1:]), w)
                    self.assertEqual(chart.factors, (1,)*n+(2,)*(n-1)+(2*cost,))

    def test_small_exceptions(self):
        for n in (1, 2):
            # A repeated row cannot help if the other rows do not span.
            for rows in combinations(product(range(4), repeat=n), 3):
                self.assertIn(None, deletion_excess(rows))
        self.assertEqual(deletion_excess(((2,),)), (None,))
        self.assertEqual(deletion_excess(((2,), (1,))), (None, None))
        for bad in (0, -1, True, 4.0):
            with self.assertRaises(ValueError):
                resilient(bad)
        with self.assertRaises(ValueError):
            resilient(4, parity_only=1)
