"""Cross-check category cuts by direct enumeration of positions."""
from itertools import combinations, product
import unittest

from lattice_filtration_equations.word_cuts import (
    cut_count, cut_term, gap_counts, reconstruct, run_blocks,
)
from lattice_filtration_equations.word_origins import experiment


class WordCutTests(unittest.TestCase):
    def test_duplicates_and_hidden_positions(self):
        self.assertEqual(cut_count("abba"), 2)
        self.assertEqual(len(cut_term("abba", tagged=False).operations), 1)
        u, v = "abbaaab", "baaabba"
        for anchor in "ab":
            self.assertEqual(experiment(u, anchor).reports, experiment(v, anchor).reports)
        self.assertEqual(gap_counts(u), (2, 0, 0))
        self.assertEqual(gap_counts(v), (0, 0, 2))
        self.assertEqual(run_blocks(u), ((0,), (1, 2, 3)))

    def test_selection_oracle(self):
        checked = 0
        for n in range(2, 7):
            for letters in product("ab", repeat=n):
                if len(set(letters)) != 2:
                    continue
                w = "".join(letters)
                a = [i for i, c in enumerate(w) if c == "a"]
                b = [i for i, c in enumerate(w) if c == "b"]
                roots = set()
                for size in range(len(a)+1):
                    for x in combinations(range(len(a)), size):
                        checked += 1
                        expected = {((j, r), (j, l)) for l, r in combinations(x, 2)
                                    for j, p in enumerate(b) if a[l] < p < a[r]}
                        term = cut_term(w, x)
                        self.assertFalse(term.sinks or term.sources)
                        self.assertEqual({(e.source, e.sink) for e in term.operations}, expected)
                        if not expected:
                            roots.add(frozenset(x))
                maximal = {x for x in roots if not any(x < y for y in roots)}
                self.assertEqual(maximal, set(map(frozenset, run_blocks(w))))
                self.assertEqual(len(roots), 1 + sum(2**len(s)-1 for s in w.split("b")))
                gram = experiment(w).filtration().gram
                self.assertEqual(cut_count(w), gram[0][1])
                ab = sum(i < j for i in a for j in b)
                self.assertEqual(reconstruct(len(a), len(b), ab, gap_counts(w)), w)
        self.assertEqual(checked, 960)

    def test_invalid_inputs(self):
        for word in ("", "b", "aac", 7):
            with self.assertRaises(ValueError):
                cut_term(word)
        for selection in ((0, 0), (False,), (-1,), (2,)):
            with self.assertRaises(ValueError):
                cut_term("aba", selection)
        for args in ((1, 0, 0, ()), (2, 1, 1, ()), (2, 1, True, (1,)),
                     (2, 1, 1, (-1,)), (2, 1, 1, (0,)), (2, 1, 4, (0,)),
                     (2, 1, 0, (2,))):
            with self.assertRaises(ValueError):
                reconstruct(*args)


if __name__ == "__main__":
    unittest.main()
