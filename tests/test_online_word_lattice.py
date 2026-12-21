"""Regression controls for the online word-lattice example."""
import unittest

from lattice_filtration_equations.online_word_lattice import OnlineWordLattice, verify
from lattice_filtration_equations.structured_svp_examples import worked_svp


class OnlineWordLatticeTests(unittest.TestCase):
    def test_prefixes(self):
        lattice = OnlineWordLattice()
        self.assertEqual((lattice.determinant, lattice.minimum_squared), (1, None))
        results = [(1, 1), (2, 1), (5, 1), (13, 2), (13, 2), (10, 2)]
        for letter, expected in zip("abcabc", results):
            self.assertEqual(lattice.append(letter), expected)
        self.assertEqual(lattice.tridiagonal, (2, 2, 4))

    def test_reference_gram_accepts_single_pass_words(self):
        from lattice_filtration_equations.online_word_lattice import reference_gram

        self.assertEqual(reference_gram(iter("ab")), ([[2, 0], [0, 1]], (3, 1)))
        for word in ("", "a", "aa", "ab", "abcabc"):
            with self.subTest(word=word):
                expected = reference_gram(word)
                self.assertEqual(reference_gram(tuple(word)), expected)
                self.assertEqual(reference_gram(iter(word)), expected)

    def test_worked_svp(self):
        result = worked_svp()
        self.assertEqual(result["adjacency"], ((1, 1, 1), (1, 1, 1), (1, 1, 0)))
        self.assertEqual(result["degrees"], (3, 3, 2))
        self.assertEqual(result["gram"], ((4, 3, 2), (3, 4, 2), (2, 2, 3)))
        self.assertEqual(result["diagonal"], (2, 3, 3))
        self.assertEqual(result["determinant"], 13)
        self.assertEqual(result["coefficients"], (1, -1, 0))
        self.assertEqual(result["shortest_vector"], (1, -1, 0, 0, 0, 0))
        self.assertEqual(result["minimum_squared"], 2)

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
