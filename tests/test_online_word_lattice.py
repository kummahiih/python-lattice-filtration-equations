"""Regression controls for the online word-lattice example."""
import unittest

from lattice_filtration_equations.online_word_lattice import OnlineWordLattice, verify


class OnlineWordLatticeTests(unittest.TestCase):
    def test_prefixes(self):
        lattice = OnlineWordLattice()
        self.assertEqual((lattice.determinant, lattice.minimum_squared), (1, None))
        results = [(1, 1), (2, 1), (5, 1), (13, 2), (13, 2), (10, 2)]
        for letter, expected in zip("abcabc", results):
            self.assertEqual(lattice.append(letter), expected)
        self.assertEqual(lattice.tridiagonal, (2, 2, 4))

    def test_exhaustive_small(self):
        count, _ = verify(alphabet_size=3, max_length=5)
        self.assertEqual(count, sum(n * 3**n for n in range(1, 6)))

    def test_preallocated_and_repeated_letter(self):
        lattice = OnlineWordLattice(capacity=8)
        self.assertEqual(lattice.append("a"), (1, 1))
        self.assertEqual(lattice.append("a"), (2, 2))
        self.assertEqual(lattice.append("a"), (2, 2))


if __name__ == "__main__":
    unittest.main()
