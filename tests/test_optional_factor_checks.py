"""Finite-check coverage must not depend on alphabet iteration semantics."""
import unittest

from lattice_filtration_equations.optional_factor_examples import (
    exhaustive_check, degree_root_check, min_gram_check,
)


class OptionalFactorChecks(unittest.TestCase):
    def test_reusable_single_pass_and_explicit_counts(self):
        for check in (exhaustive_check, degree_root_check, min_gram_check):
            for alphabet in ("a", "ab", "abc"):
                for depth in (0, 1, 2):
                    expected = sum(len(alphabet)**n for n in range(depth+1))
                    reference = check(alphabet, depth)
                    count = reference if check is min_gram_check else reference[0]
                    self.assertEqual(count, expected-int(check is min_gram_check))
                    for source in (tuple(alphabet), iter(alphabet), (x for x in alphabet)):
                        with self.subTest(check=check.__name__, alphabet=alphabet, depth=depth):
                            self.assertEqual(check(source, depth), reference)

    def test_zero_and_empty_domain(self):
        # An empty alphabet has only the empty word; min-Gram checks nonempty words.
        for source in ((), iter(())):
            self.assertEqual(exhaustive_check(source, 2), (1, 1))
        self.assertEqual(degree_root_check((), 2), (1, 1))
        self.assertEqual(min_gram_check((), 2), 0)
        self.assertEqual(exhaustive_check("ab", 0), (1, 1))
        self.assertEqual(degree_root_check("ab", 0), (1, 1))
        self.assertEqual(min_gram_check("ab", 0), 0)

    def test_malformed_bounds_and_duplicate_labels_rejected(self):
        for check in (exhaustive_check, degree_root_check, min_gram_check):
            for length in (-1, True, 2.0):
                with self.subTest(check=check.__name__, length=length), self.assertRaises(ValueError):
                    check("ab", length)
            with self.assertRaises(ValueError):
                check(iter("aa"), 2)


if __name__ == "__main__":
    unittest.main()
