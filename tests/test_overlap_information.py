"""Cross-check the category equation against direct comparisons of cases."""
from collections import Counter
from itertools import product
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.embedding import embed_equation
from lattice_filtration_equations.overlap_information import (
    answer_equation, answer_table, determines, parity_example,
)


class ObservationTests(unittest.TestCase):
    def test_all_binary_tables_on_four_cases(self):
        cases = range(4)
        tables = tuple(product(range(2), repeat=4))
        for read, target in product(tables, repeat=2):
            expected = all(read[i] != read[j] or target[i] == target[j]
                           for i, j in product(cases, repeat=2))
            self.assertEqual(determines(cases, read.__getitem__, target.__getitem__),
                             expected)
            graph = embed_equation(answer_equation(cases, read.__getitem__, target.__getitem__))
            self.assertEqual({(r[1], y[1]) for r, ys in zip(graph.rows, graph.neighborhoods)
                              for y in ys}, set(zip(read, target)))

    def test_repeated_cases_have_one_edge_but_several_counts(self):
        cases = [0, 0, 0, 1]
        read = lambda x: 0
        target = lambda x: x
        self.assertEqual(answer_table(cases, read, target), {0: Counter({0: 3, 1: 1})})
        self.assertEqual(len(answer_equation(cases, read, target).operations), 2)
        self.assertEqual(answer_table([], read, target), {})
        self.assertTrue(determines([], read, target))

    def test_shared_or_independent_middle_bit(self):
        self.assertEqual(parity_example(), (False, False, True))
        cases = tuple(product(range(2), repeat=4))
        read = lambda w: (w[0] ^ w[1], w[2] ^ w[3])
        target = lambda w: w[0] ^ w[3]
        self.assertFalse(determines(cases, read, target))
        self.assertTrue(determines([w for w in cases if w[1] == w[2]], read, target))

    def test_label_overlap_and_new_coordinates(self):
        frame = Frame(range(1, 8))
        C = frame.C
        a, b = C(1, 2, 4), C(2, 3, 5)
        for x, common, new in [(C(1, 3, 6), set(), {6}), (C(2, 6, 7), {2}, {6, 7})]:
            self.assertEqual(frame.meet(frame.meet(a, b), x).sources, common)
            self.assertEqual((x - (a+b)).sources, new)
            self.assertEqual(len((a+b+x).sources), 6 + len(common))
