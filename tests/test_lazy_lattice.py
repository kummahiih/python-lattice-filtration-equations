"""Exact lazy category geometry, including non-cancellation controls."""
import unittest
from fractions import Fraction as F
from itertools import product
from category_equations import from_operator
from lattice_filtration_equations import lazy_lattice, lazy_pair_lattice
from lattice_filtration_equations.graph_relations import example as explicit_example
from lattice_filtration_equations.lazy_lattice_examples import (
    example, pair_example, degree_law_example,
)


class LazyLatticeTests(unittest.TestCase):
    def test_chapter_xiii(self):
        lattice = example()
        v = lattice.bipartite_relation()
        self.assertEqual(v, dict(zip("abcd", (1, 1, -1, -1))))
        self.assertTrue(lattice.cancels(v))
        self.assertEqual(lattice.norm_squared(v), 4)
        self.assertEqual(lattice.pairing(v, {"c": 1}), -1)
        self.assertEqual(lattice.pairing({"a": 1, "b": -1}, {"c": 1}), 0)
        self.assertEqual(lattice.entry("a", "a"), 7)
        self.assertEqual(lattice.entry("a", "b"), 0)
        self.assertEqual(lattice.entry("a", "c"), 3)
        q = lattice.quotient(v)
        self.assertEqual(q.rows, ("b", "c", "d"))
        self.assertEqual(q.coordinates(v), dict.fromkeys(q.rows, 0))
        self.assertEqual(q.coordinates({"a": 1}), {"b": -1, "c": 1, "d": 1})
        self.assertEqual(q.entry("b", "b"), F(27, 4))
        self.assertEqual(q.entry("b", "c"), F(13, 4))
        self.assertEqual(q.entry("c", "d"), F(-1, 4))
        self.assertEqual(q.norm_squared({"b": 1, "c": -1}), 7)
        # Bounded regression, not a proof of global shortest-vector bounds.
        self.assertEqual(min(lattice.norm_squared(dict(zip(lattice.rows, x)))
                             for x in product(range(-1, 2), repeat=4) if any(x)), 4)
        self.assertEqual(min(q.norm_squared(dict(zip(q.rows, x)))
                             for x in product(range(-1, 2), repeat=3) if any(x)), F(27, 4))

    def test_explicit_and_pair_controls(self):
        symbolic, explicit, pair = example(), lazy_lattice(explicit_example()), pair_example()
        for i in symbolic.rows:
            for j in symbolic.rows:
                self.assertEqual(symbolic.entry(i, j), explicit.entry(i, j))
                self.assertEqual(symbolic.entry(i, j), pair.entry(i, j))
        self.assertEqual(pair.bipartite_relation(), symbolic.bipartite_relation())

    def test_large_cardinality(self):
        lattice = example(1_000_000)
        self.assertEqual(len(lattice.groups), 4)
        self.assertEqual(sum(len(g.support) for g in lattice.groups), 8)
        self.assertEqual(lattice.logical_destinations, 4_000_000)
        self.assertEqual(lattice.norm_squared(lattice.bipartite_relation()), 4)
        self.assertEqual(lattice.quotient(lattice.bipartite_relation()).entry("b", "b"),
                         F(8_000_003, 4))

    def test_same_destination_union(self):
        _, _, C = from_operator(lambda a, b: None)
        shared = lazy_lattice(C("a", "b")*C("X") + C("b", "c")*C("X"))
        separate = lazy_lattice(C("a", "b")*C("X") + C("b", "c")*C("Y"))
        self.assertEqual(shared.entry("b", "b"), 2)
        self.assertEqual(separate.entry("b", "b"), 3)
        self.assertEqual(shared.entry("a", "c"), 1)
        self.assertEqual(separate.entry("a", "c"), 0)

    def test_perturbation_and_ordinary_quotient(self):
        lattice = example(perturb=True)
        v = dict(zip("abcd", (1, 1, -1, -1)))
        self.assertFalse(lattice.cancels(v))
        self.assertEqual(lattice.norm_squared(v), 5)
        self.assertEqual(lattice.quotient(v).entry("b", "c"), F(16, 5))
        with self.assertRaises(ValueError):
            lattice.bipartite_relation()
        ordinary = example().quotient({"a": 1})
        self.assertEqual(ordinary.entry("c", "d"), F(-9, 7))
        q, pivot = example().as_oracle().project_away("a")
        self.assertEqual(pivot, 7)
        self.assertEqual(q.entry("c", "d"), ordinary.entry("c", "d"))

    def test_restriction_nested_and_weighted(self):
        lattice = example()
        restricted = lattice.restrict(("a", "c", "d"))
        self.assertEqual(restricted.entry("c", "c"), 7)
        self.assertEqual(restricted.entry("a", "c"), 3)
        q = lattice.quotient({"a": 1})
        q2 = q.quotient({"b": 1})
        self.assertEqual(q2.entry("c", "d"), F(-18, 7))
        self.assertEqual(q2.entry("c", "c"), F(31, 7))
        _, _, C = from_operator(lambda a, b: None)
        w = lazy_lattice(C("a", "b")*C("X"), cardinalities={"X": 3},
                         weights={"X": F(1, 2)}, regularizer=F(1, 4),
                         rows=("a", "b", "isolated"))
        self.assertEqual(w.entry("a", "b"), F(3, 2))
        self.assertEqual(w.entry("isolated", "isolated"), F(1, 4))
        self.assertEqual(w.norm_squared({"a": 1, "b": -1}), F(1, 2))

    def test_validation(self):
        _, _, C = from_operator(lambda a, b: None)
        term = C("a")*C("X")
        for kwargs in ({"regularizer": 0}, {"cardinalities": {"X": 0}},
                       {"cardinalities": {"absent": 2}}, {"weights": {"X": -1}},
                       {"rows": ("a", "a")}, {"rows": ("a", "X")}):
            with self.assertRaises(ValueError):
                lazy_lattice(term, **kwargs)
        with self.assertRaises(TypeError):
            lazy_lattice(term, regularizer=1.0)
        with self.assertRaises(TypeError):
            lazy_lattice(term).norm_squared({"a": 1.0})
        with self.assertRaises(ValueError):
            lazy_lattice(term).entry("missing", "a")
        with self.assertRaises(ValueError):
            example().quotient({"a": 2, "b": 3})
        with self.assertRaises(ValueError):
            example().quotient({"a": F(1, 2), "b": 1})
        with self.assertRaises(ValueError):
            lazy_pair_lattice(C("a")*C("b") + C("b")*C("c")
                              + C("c")*C("a")).bipartite_relation()

    def test_paper_example(self):
        self.assertEqual(degree_law_example(), (3, F(8, 3)))


if __name__ == "__main__":
    unittest.main()
