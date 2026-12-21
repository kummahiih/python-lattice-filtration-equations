"""Check the real category operations against sets and finite truth tables."""
from itertools import combinations, product
import unittest

from lattice_filtration_equations.categorical_foundations import Frame, State
from lattice_filtration_equations.discard_roots import (
    ForcedRoot, compile_roots, delta, from_probes, meet, missing_arrows,
    probe_sets, raw_product, recover_two_roots, seal, tagged_test, two_roots,
)
from lattice_filtration_equations.graph_completion import framed_gram
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.transformations import Lattice


def subsets(items):
    for k in range(len(items)+1):
        yield from map(frozenset, combinations(items, k))


def majority_closure(family):
    """Independent, repeated closure, not the compiler's projection test."""
    result = set(family)
    while True:
        before = len(result)
        for group in combinations(list(result), 3):
            result.add(frozenset(v for v in set.union(*map(set, group))
                                 if sum(v in s for s in group) >= 2))
        if len(result) == before:
            return result


class DiscardRootsTests(unittest.TestCase):
    def test_flat_products_and_lattice(self):
        f = Frame("abc")
        for x, a, b in product(subsets(f.labels), repeat=3):
            terms = tuple(f.C(*s) for s in (x, a, b))
            raw = raw_product(f, *terms)
            self.assertEqual(f.state(raw), State(x-a, x-b, frozenset(product(x-a, x-b))))
            self.assertEqual(not raw.operations, x <= a or x <= b)
            self.assertEqual(context_equal(raw, f.C()), x <= a & b)
            exact = two_roots(f, *terms)
            self.assertEqual(context_equal(exact, f.C()), x == a or x == b)
            self.assertEqual(f.state(exact).edges, frozenset(product(x ^ a, x ^ b)))
            gram = framed_gram(exact, f.labels, f.labels)
            self.assertEqual(Lattice("test", gram).det_squared, 1 + len(x ^ a)*len(x ^ b))

    def test_recover_two_roots_by_counts(self):
        f = Frame("abc")
        for start, a, b in product(subsets(f.labels), repeat=3):
            reads = []
            left, right = f.C(*a), f.C(*b)

            def count(s):
                reads.append(s)
                return len(two_roots(f, f.C(*s), left, right).operations)

            x, y = recover_two_roots(f, count, start)
            self.assertEqual({x, y}, {a, b})
            self.assertEqual(len(start ^ x), min(len(start ^ a), len(start ^ b)))
            self.assertLessEqual(len(reads), 2*len(f.labels)+2)

        # The same two roots can come from a different count function.
        # At zero and at every singleton this expression gives two.
        ab, c = f.C("a", "b"), f.C("c")

        def plateau(s):
            x = f.C(*s)
            return len(((ab-x)*(c+meet(x, ab))).operations)

        self.assertEqual({s for s in subsets(f.labels) if not plateau(s)},
                         {frozenset("ab"), frozenset("abc")})
        with self.assertRaises(ValueError):
            recover_two_roots(f, plateau)
        for invalid in (False, -1, 0.5, 10):
            with self.assertRaises(ValueError):
                recover_two_roots(f, lambda s: invalid)
        with self.assertRaises(ValueError):
            recover_two_roots(f, lambda s: 0, "z")

    def test_whole_graphs(self):
        f = Frame("u")
        states = [State(*p) for p in product(subsets(f.labels), subsets(f.labels),
                                             subsets((("u", "u"),)))]
        terms = {s: f.term(s) for s in states}
        for x, a, b in product(states, repeat=3):
            values = terms[x], terms[a], terms[b]
            term = raw_product(f, *values)
            empty = x.edges <= a.edges & b.edges and (
                x.sources <= a.sources or x.sinks <= b.sinks)
            self.assertEqual(not term.operations, empty)
            self.assertEqual(context_equal(term, f.C()),
                             empty and x.sinks <= a.sinks and x.sources <= b.sources)
            obs, test = tagged_test(f, *values)
            self.assertEqual(context_equal(test, obs.C()), x in (a, b))
        obs, test = tagged_test(f, f.unit, f.C(), f.C("u"))
        self.assertIn((("pass",), ("pass",)), obs.state(test).edges)
        self.assertTrue(test.operations)

    def test_difference_tricks(self):
        f = Frame("abc")
        a, b, c = map(f.C, f.labels)
        x, y = a*b, c*a
        self.assertEqual(f.state(x*y - (x+y)).edges, {("b", "c")})
        self.assertEqual(f.state(x-seal(f, x)), State({"a"}, {"b"}, set()))
        self.assertEqual(f.state(meet(x+y, x)), f.state(x))
        self.assertEqual(f.state(delta(x+y, x)).edges, {("c", "a")})
        graph = a*b + b*a + a*c
        self.assertEqual(f.state(missing_arrows(f, a+b+c, graph)).edges,
                         {("b", "c"), ("c", "a"), ("c", "b")})
        self.assertTrue(context_equal(missing_arrows(f, a+b, graph), f.C()))
        self.assertTrue(context_equal(missing_arrows(f, f.C(), graph), f.C()))
        self.assertFalse(context_equal(f.C(), f.O))

    def test_all_root_lists_on_three_labels(self):
        f = Frame("abc")
        candidates = tuple(subsets(f.labels))
        representable = 0
        for family in subsets(candidates):
            closure = majority_closure(family)
            if closure != family:
                with self.assertRaises(ForcedRoot) as caught:
                    compile_roots(f, family)
                err = caught.exception
                self.assertTrue(set(err.witnesses) <= family)
                self.assertIn(err.forced, closure - family)
            else:
                representable += 1
            p = compile_roots(f, closure)
            actual = {s for s in candidates if context_equal(p(f.C(*s)), f.C())}
            self.assertEqual(actual, closure)
        self.assertEqual(representable, 166)

    def test_probe_coverage_and_recovery(self):
        for n, k in [(1, 2), (2, 4), (3, 4), (4, 5), (8, 6), (32, 8)]:
            f = Frame(range(n))
            rows = list(probe_sets(f))
            self.assertEqual(len(set(rows)), k)
            for u, v in product(f.labels, repeat=2):
                answers = {(u in s, v in s) for s in rows}
                self.assertEqual(len(answers), 2 if u == v else 4)
        f = Frame("abcdefgh")
        a, b, c, d = map(f.C, "abcd")
        all_labels = f.C(*f.labels)

        def example(x):
            return ((x-a)*(x-b) + (all_labels-x)*c + d*a) - (b*x)

        p = from_probes(f, [(s, example(f.C(*s))) for s in probe_sets(f)])
        for s in subsets(f.labels):
            self.assertTrue(context_equal(p(f.C(*s)), example(f.C(*s))))

    def test_invalid_inputs(self):
        f = Frame("ab")
        a, b = map(f.C, f.labels)
        with self.assertRaises(ValueError):
            two_roots(f, a*b, a, b)
        for x in (f.I, f.O, f.unit, Frame("ab").C("a"), f.C("z")):
            with self.assertRaises(ValueError):
                raw_product(f, x, a, b)
        for frame, family in ((Frame(()), []), (f, ["z"])):
            with self.assertRaises(ValueError):
                compile_roots(frame, family)
        samples = [(s, f.C(*s)) for s in probe_sets(f)]
        with self.assertRaises(ValueError):
            from_probes(f, samples[:-1])
        with self.assertRaises(ValueError):
            from_probes(f, samples + [(f.universe, f.C())])


if __name__ == "__main__":
    unittest.main()
