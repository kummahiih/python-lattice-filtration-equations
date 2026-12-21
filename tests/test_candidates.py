import unittest
from itertools import product

from category_equations import from_operator
from lattice_filtration_equations import (
    embed_equation, lattice_candidates, intersection_candidates,
)


class CandidateTests(unittest.TestCase):
    def setUp(self):
        self.edges = set()
        self.I, self.O, self.C = from_operator(
            lambda a, b: self.edges.add((a, b)))

    def example(self):
        C = self.C
        return C("a") * C(1,2,3,4,5,6,7) + C("b") * C(1,2,3,4,5,6,8)

    def test_exact_embedding(self):
        e = embed_equation(self.example())
        self.assertEqual(e.rows, ("a", "b"))
        self.assertEqual(e.columns, tuple(range(1, 9)))
        self.assertEqual(e.adjacency, ((1,1,1,1,1,1,1,0),
                                       (1,1,1,1,1,1,0,1)))
        self.assertEqual(e.gram, ((8,6),(6,8)))
        self.assertEqual(e.pair_gram(0, 1), e.gram)
        self.assertEqual(embed_equation(self.example(), 3).gram, ((10,6),(6,10)))
        self.assertFalse(self.edges)

    def test_pair_gram_uses_distinct_row_positions(self):
        C = self.C
        one = embed_equation(C("a") * C(1))
        with self.assertRaises(ValueError):
            one.pair_gram(0, -1)
        term = C("a") * C(1) + C("b") * C(1, 2) + C("c") * C(2, 3, 4)
        embedding = embed_equation(term, regularizer=3)
        dense = embedding.gram
        n = len(dense)
        for i, j in product(range(-n, n), repeat=2):
            with self.subTest(i=i, j=j):
                if i % n == j % n:
                    with self.assertRaises(ValueError):
                        embedding.pair_gram(i, j)
                else:
                    block = tuple(tuple(dense[r][c] for c in (i, j)) for r in (i, j))
                    self.assertEqual(embedding.pair_gram(i, j), block)
        for i, j in ((-n-1, 0), (0, n), (n, n)):
            with self.assertRaises(IndexError):
                embedding.pair_gram(i, j)
        with self.assertRaises(TypeError):
            embedding.pair_gram(slice(1), 0)

    def test_candidate_certificate_and_actual_edges(self):
        term = self.example()
        candidate, = lattice_candidates(term)
        self.assertEqual(candidate.rows, ("a", "b"))
        self.assertEqual(candidate.shared, frozenset(range(1, 7)))
        self.assertEqual(candidate.filtration[1].basis, ((1,-1),))
        self.assertEqual(candidate.filtration[1].det_squared, 4)
        self.assertEqual(candidate.expression, term)
        self.assertGreater(candidate.savings, 0)
        self.assertFalse(self.edges)
        term.evaluate()
        expected = set(self.edges)
        self.edges.clear()
        candidate.expression.evaluate()
        self.assertEqual(self.edges, expected)

    def test_control_and_semistable_filter(self):
        C = self.C
        term = C("a") * C(1,2) + C("b") * C(2,3)
        self.assertEqual(embed_equation(term).gram, ((3,1),(1,3)))
        self.assertEqual(lattice_candidates(term), ())
        control, = intersection_candidates(term)
        self.assertIsNone(control.filtration)
        self.assertEqual(control.expression, term)

    def test_other_rows_preserved(self):
        term = self.example() + self.C("c") * self.C(9,10)
        candidate, = lattice_candidates(term)
        self.assertEqual(candidate.expression, term)

    def test_identical_disjoint_and_empty(self):
        C = self.C
        same = C("a") * C(1,2,3,4) + C("b") * C(1,2,3,4)
        candidate, = lattice_candidates(same)
        self.assertEqual(candidate.expression, C("a","b") * C(1,2,3,4))
        disjoint = C("a") * C(1) + C("b") * C(2)
        self.assertEqual(lattice_candidates(disjoint), ())
        self.assertEqual(intersection_candidates(disjoint), ())
        self.assertEqual(lattice_candidates(self.O), ())

    def test_reject_incompatible_endpoints_and_regularizer(self):
        C = self.C
        self.assertEqual(lattice_candidates(C(1) * C(2) * C(3)), ())
        for value in (0, -1, 0.5, True):
            with self.assertRaises(ValueError):
                embed_equation(self.example(), value)

    def test_boundary_repair_uses_upstream_operators(self):
        from lattice_filtration_equations import context_equal
        C, I, O = self.C, self.I, self.O
        original = self.example() * O + O * C(9) + C(I)
        candidate, = lattice_candidates(original)
        self.assertTrue(context_equal(candidate.expression, original))
        self.assertEqual(candidate.expression.sinks, original.sinks)
        self.assertEqual(candidate.expression.sources, original.sources)
        self.assertEqual(candidate.expression.operations, original.operations)
        embedding = embed_equation(original)
        self.assertEqual(embedding.sinks, frozenset(original.sinks))
        self.assertEqual(embedding.sources, frozenset(original.sources))
        self.assertIn(I, embedding.sinks)
        self.assertTrue(embed_equation(I).is_identity)
        self.assertTrue(embed_equation(O).is_zero)

    def test_exhaustive_small_row_pairs(self):
        C = self.C
        sets = [frozenset(i for i, bit in enumerate(bits) if bit)
                for bits in product((0, 1), repeat=4) if any(bits)]
        guided_count = 0
        for a, b in product(sets, repeat=2):
            term = C("a") * C(*a) + C("b") * C(*b)
            guided = lattice_candidates(term)
            control = intersection_candidates(term)
            self.assertEqual(bool(control), bool(a & b))
            self.assertLessEqual(len(guided), len(control))
            for candidate in guided + control:
                self.assertEqual(candidate.expression, term)
            if guided:
                guided_count += 1
                self.assertEqual(guided[0].expression, control[0].expression)
                self.assertLess(guided[0].filtration[1].det_squared ** 2,
                                guided[0].filtration[-1].det_squared)
        self.assertGreater(guided_count, 0)


if __name__ == "__main__":
    unittest.main()
