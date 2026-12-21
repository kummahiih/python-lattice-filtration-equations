"""Oracles use actual choices of positions, independent of the Gram formulas."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import unittest

from lattice_filtration_equations.word_origins import (
    experiment, four_counts, report_filter, triple_counts,
)


def direct_counts(w, n):
    counts = Counter(map("".join, combinations(w, n)))
    return {"".join(key): counts["".join(key)] for key in product("ab", repeat=n)}


def words(stop):
    for n in range(2, stop+1):
        for letters in product("ab", repeat=n):
            if len(set(letters)) == 2:
                yield "".join(letters)


def reports_by_position(w, anchor):
    a = [i for i, c in enumerate(w) if c != anchor]
    b = [i for i, c in enumerate(w) if c == anchor]
    outcomes = Counter((i > j, k > j) for j in b for i, k in product(a, repeat=2))
    return tuple(tuple(F(outcomes[u, v], len(b)*len(a)**2) for v in (0, 1))
                 for u in (0, 1))


def first_line(table):
    """Independent check using the variance at a random anchor."""
    mu = sum(table[0])
    variance = mu*(1-mu) - table[0][1]
    if not variance:
        return None  # The image has rank one.
    k = 1
    while k**4 * variance < 1:
        h = round(k*mu)
        norm = k*k*variance + (k*mu-h)**2
        if norm**2 < variance:
            # First success is primitive. A proper divisor would pass earlier.
            return (k-h, -h) if k != h else (0, 1)
        k += 1
    return None


class WordOriginsTests(unittest.TestCase):
    def test_examples(self):
        exp = experiment("ababa")
        self.assertEqual(exp.rows, ((1, 2), (2, 1)))
        self.assertEqual(exp.roots, ((F(1, 3), F(2, 3)), (F(2, 3), F(1, 3))))
        self.assertEqual(exp.disagreement, F(4, 9))
        f = exp.filtration()
        self.assertEqual(f.gram, ((5, 4), (4, 5)))
        self.assertEqual(f.stages[1].basis, ((1, -1),))
        eq = f.equations
        self.assertEqual(eq.chain_edges, {("L0", "L1"), ("L1", "L2")})
        self.assertEqual(eq.adjacent_edges, eq.chain_edges)
        self.assertEqual(eq.transitive_edges, eq.chain_edges | {("L0", "L2")})
        self.assertEqual(eq.stages["L1"].det_squared, 2)
        self.assertEqual(len(exp.term.operations), 10)
        self.assertEqual({(op.source[0], op.sink[0]) for op in exp.term.operations},
                         set(combinations(range(5), 2)))
        other = experiment("baaab")
        self.assertEqual(other.disagreement, 0)
        self.assertEqual(other.filtration().gram, ((9, 0), (0, 9)))
        self.assertEqual(direct_counts("ababa", 2), direct_counts("baaab", 2))

    def test_exact_boundary_and_singular_image(self):
        exp = experiment("abaaba")
        self.assertEqual(exp.disagreement, F(3, 8))
        self.assertEqual([s.rank for s in exp.filtration().stages], [0, 2])
        for w, norm in [("aba", 1), ("aabbaa", 8), ("aaaabbaaaaaa", 8),
                        ("aabb", 8), ("bbaa", 8)]:
            f = experiment(w).filtration()
            self.assertEqual(f.basis_gram, ((norm,),))
            self.assertEqual([s.rank for s in f.stages], [0, 1])

    def test_oracles(self):
        for w in words(8):
            self.assertEqual(triple_counts(w), direct_counts(w, 3), w)
            self.assertEqual(four_counts(w), direct_counts(w, 4), w)
            for y in "ab":
                exp = experiment(w, y)
                table = reports_by_position(w, y)
                self.assertEqual(exp.reports, table, (w, y))
                f = report_filter(len(w)-w.count(y), w.count(y), table)
                (q, m), (_, s) = f.gram
                # Independent area from the two-column minors.
                minors = sum((l*v-r*u)**2 for (l, r), (u, v) in combinations(exp.rows, 2))
                self.assertEqual(q*s-m*m, minors)
                line = f.stages[1].basis[0] if len(f.stages) == 3 else None
                self.assertEqual(first_line(table), line, (w, y))
                if q == s and minors:
                    split = f.stages[1].rank == 1
                    self.assertEqual(split, exp.disagreement > F(3, 8), w)
                    if split:
                        self.assertEqual(f.stages[1].basis, ((1, -1),))

    def test_unequal_sides(self):
        for word, left, line in (("aabaabba", F(2, 3), (0, 1)),
                                 ("abaababa", F(8, 15), None)):
            e = experiment(word)
            self.assertEqual(e.disagreement, F(28, 75))
            self.assertEqual(sum(e.reports[0]), left)
            self.assertEqual(first_line(e.reports), line)

    def test_information_losses(self):
        u, v = "abbaabab", "baaabbba"
        self.assertEqual(experiment(u).reports, experiment(v).reports)
        self.assertEqual([triple_counts(w)["bab"] for w in (u, v)], [11, 9])
        u, v = "abbaaab", "baaabba"
        for y in "ab":
            self.assertEqual(experiment(u, y).reports, experiment(v, y).reports)
        self.assertEqual([experiment(w).all_left(3) for w in (u, v)], [F(11, 32), F(9, 32)])
        self.assertEqual([direct_counts(w, 4)["abab"] for w in (u, v)], [6, 0])

    def test_mixed_probe(self):
        u, v = "abababbbaaabaababba", "baaabbbaabbabaaabab"
        for y in "ab":
            for k in (1, 2, 3):
                self.assertEqual(experiment(u, y).all_left(k), experiment(v, y).all_left(k))
        for w, expected in ((u, 189), (v, 190)):
            self.assertEqual(four_counts(w), direct_counts(w, 4))
            self.assertEqual(four_counts(w)["aabb"], expected)
            a = [i for i, c in enumerate(w) if c == "a"]
            b = [i for i, c in enumerate(w) if c == "b"]
            hits = sum(i < j < k and h < j for i, h, j, k in product(a, a, b, b))
            self.assertEqual(experiment(w).mixed_report(), F(hits, len(a)**2*len(b)**2))

    def test_invalid_inputs(self):
        for w in ("", "aaa", "bbb", "abc", 11):
            with self.assertRaises(ValueError):
                experiment(w)
        with self.assertRaises(ValueError):
            experiment("ab", "c")
        for d in (0, True, 1.5):
            with self.assertRaises(ValueError):
                experiment("ab").all_left(d)
        for t in [((1,),), ((1.0, 0), (0, 0)), ((0, 1), (0, 0)), ((1, 1), (1, 1)),
                  ((0, F(1, 2)), (F(1, 2), 0)), ((-1, 0), (0, 2)),
                  ((F(1, 7), 0), (0, F(6, 7)))]:
            with self.assertRaises(ValueError):
                report_filter(2, 2, t)


if __name__ == "__main__":
    unittest.main()
