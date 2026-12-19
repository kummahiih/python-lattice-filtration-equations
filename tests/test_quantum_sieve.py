"""Exact and adversarial checks for chapter CLXXXVIII."""
import unittest
from collections import Counter

from sympy import Matrix

from lattice_filtration_equations.quantum_sieve import (
    ERRORS, gram_failures, moment_matrix, sieve_words, supports, syndrome_table,
)


class QuantumSieveTests(unittest.TestCase):
    def test_sieve_crossings(self):
        a, b = supports()
        self.assertEqual(a, (3, 9, 15, 21, 27))
        self.assertEqual(b, (5, 25))
        self.assertEqual([(x, y) for x in a for y in b if abs(x-y) <= 2],
                         [(3, 5), (27, 25)])
        for cells in (6, 7):
            u, v = sieve_words(cells)
            self.assertEqual((len(u), len(v)), (5*cells, 2*cells))
            self.assertEqual(set(u), {x for x in range(30*cells) if x % 6 == 3})
            self.assertEqual(set(v), {x for x in range(30*cells)
                                      if x % 5 == 0 and x % 6 in (1, 5)})

    def test_five_frequencies_and_primitive_generator(self):
        for cells in range(1, 6):
            self.assertEqual(moment_matrix(cells).rank(), cells)
            with self.assertRaises(ValueError):
                syndrome_table(cells)
            self.assertTrue(any(u[0] != v[0] for u, v in
                                gram_failures(30*cells, sieve_words(cells))))
        m = moment_matrix(6)
        g = Matrix([1, -1, 1, -1, 1, -1])
        self.assertEqual(m.rank(), 5)
        self.assertTrue((m*g).is_zero_matrix)
        self.assertEqual(g.dot(g), 6)

    def test_decoder_without_logical_output(self):
        self.assertEqual(len(set(ERRORS)), 9)
        for cells in (6, 7, 11):
            lookup = syndrome_table(cells)
            self.assertEqual(Counter(lookup.values()), Counter({e: 7 for e in ERRORS}))
            for j, residues in enumerate(supports()):
                for a, b in ERRORS:
                    for r in residues:
                        key = ((3*j+b) % cells, r+a)
                        self.assertEqual(lookup[key], (a, b))
        # Two different logical origins reach the same shifted residue 4.
        self.assertEqual(syndrome_table(6)[0, 4], (1, 0))
        self.assertEqual(syndrome_table(6)[3, 4], (-1, 0))

    def test_full_gram_and_bad_signs(self):
        for cells in (6, 7):
            self.assertEqual(gram_failures(30*cells, sieve_words(cells)), ())
        positive = gram_failures(180, sieve_words(6, 0))
        self.assertEqual(len(positive), 12)
        self.assertIn(((1, -1, 0), (0, 1, 0)), positive)
        words = sieve_words(6)
        self.assertEqual([words[1][5+30*t] for t in range(6)], [0, 90]*3)
        words[1][35] = 0  # Flip a single negative sign.
        self.assertIn(((1, -1, 0), (0, 1, 0)), gram_failures(180, words))

    def test_gkp_control(self):
        control = ({0: 0, 6: 0, 12: 0}, {3: 0, 9: 0, 15: 0})
        self.assertEqual(gram_failures(18, control), ())
        self.assertTrue(gram_failures(18, (control[0], control[0])))

    def test_reject_invalid_data(self):
        for bad in (False, 0, -1, 6.0):
            for fn in (sieve_words, syndrome_table, moment_matrix):
                with self.assertRaises(ValueError):
                    fn(bad)
        with self.assertRaises(ValueError):
            sieve_words(6, 0.5)
        for word in ({}, {18: 0}, {-1: 0}, {1: 0.5}, {False: 0}):
            with self.assertRaises(ValueError):
                gram_failures(18, ({0: 0}, word))


if __name__ == "__main__":
    unittest.main()
