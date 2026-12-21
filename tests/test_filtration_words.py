"""Independent finite checks for the word and probability constructions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.filtration_words import (
    experiment, from_graph, from_roots, legal_cuts, read_word,
)
from lattice_filtration_equations.filter_arrows import sieve_network, stage_network
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.word_origins import experiment as reports


def subsets(items):
    for n in range(len(items)+1):
        yield from map(frozenset, combinations(items, n))


def zeros(labels, edges):
    return tuple(s for s in subsets(labels)
                 if all(v not in s or u in s for u, v in edges))


class FiltrationWordTests(unittest.TestCase):
    def test_graph_minima_and_all_four_label_chains(self):
        f = Frame("abcd")
        pairs = tuple(permutations(f.labels, 2))
        bits = {e: f.C(e[0])*f.C(e[1]) for e in pairs}
        minima = {}
        # Every loop-free graph, regardless of connectivity or transitivity.
        for edges in subsets(pairs):
            roots = zeros(f.labels, edges)
            graph = f.C()
            for e in edges:
                graph = graph + bits[e]
            if not all(a < b for a, b in zip(roots, roots[1:])):
                with self.assertRaises(ValueError):
                    from_graph(f, graph)
                continue
            word = from_graph(f, graph)
            self.assertEqual(word.stages, roots)
            minima[roots] = min(minima.get(roots, 13), len(edges))
        self.assertEqual(len(minima), 75)
        for roots, minimum in minima.items():
            w = from_roots(f, reversed(roots))
            self.assertEqual(w.stages, roots)
            ties = sum(len(b-a) > 1 for a, b in zip(roots, roots[1:]))
            self.assertEqual(len(w.letters), 4+ties)
            self.assertEqual(minimum, len(w.letters)-1)
            self.assertEqual(len(w.term.operations), minimum)
            m = experiment(f, roots)
            self.assertEqual(m.network.prefixes, roots)
            self.assertEqual(m.network.edges,
                             {(u, v) for u, v in product(f.labels, repeat=2)
                              if all(v not in s or u in s for s in roots)})
            self.assertEqual(from_graph(f, w.term).letters, w.letters)
            for x in subsets(f.labels):
                for equation in (w, m.network):
                    self.assertEqual(context_equal(equation.violations(x), f.C()),
                                     x in roots)

    def test_legal_positions_and_shortest_lengths(self):
        f = Frame("abcd")
        best = {}
        for length in (4, 5, 6):
            for word in product("abcd", repeat=length):
                if len(set(word)) != 4:
                    continue
                cuts = tuple(i for i in range(length+1)
                             if set(word[:i]).isdisjoint(word[i:]))
                self.assertEqual(legal_cuts(word), cuts)
                edges = set(zip(word, word[1:]))
                roots = zeros("abcd", edges)
                self.assertEqual(roots, tuple(frozenset(word[:i]) for i in cuts))
                compiled = read_word(f, word)
                state = f.state(compiled.term)
                self.assertEqual(state.edges, edges)
                self.assertFalse(state.sinks or state.sources or state.passes)
                self.assertEqual(compiled.stages, roots)
                best.setdefault(roots, length)
        self.assertEqual(Counter(best.values()), {4: 24, 5: 45, 6: 6})
        for roots, length in best.items():
            self.assertEqual(len(from_roots(f, roots).letters), length)

    def test_private_outcomes_and_weight_changes(self):
        f = Frame("cadb")
        roots = ("", "a", "ab", "abcd")
        for weights in product((0, 1, 2), (1, 2), (1, 2)):
            m = experiment(f, roots, weights=weights, population=23)
            counts = tuple(sum(weights[:j]) for j in (3, 1, 3, 2))
            self.assertEqual(m.counts, counts)
            self.assertEqual(m.network.prefixes, tuple(map(frozenset, roots)))
            self.assertEqual(m.gram, tuple(tuple(1+h if i == j else 0 for j in range(4))
                                           for i, h in enumerate(counts)))
            edges = m.outcome_frame.state(m.incidence).edges
            self.assertEqual(len(edges), len({v for _, v in edges}))
            self.assertEqual(len(edges), sum(counts))
            outcomes = [u[1] for u, _ in edges] + [None]*(m.population-len(edges))
            same = Counter(x for x, y in product(outcomes, repeat=2) if x == y)
            self.assertEqual(tuple(p*p for p in m.probability_roots),
                             tuple(Fraction(same[v], 23**2) for v in f.labels))

    def test_sieve_compression_and_reconstruction(self):
        f = Frame(((7, "D"), (7, "R"), (5, "R"), (5, "D")))
        a, b, c, d = f.labels
        full = []
        words = []
        for t, last, weights in ((1, b, (0, 1)), (2, c, (0, 1, 1))):
            h = sieve_network(12, [5, 7], draws=t, frame=f)
            w = from_graph(f, h.term)
            self.assertEqual(w.letters, (a, b, c, d, last))
            self.assertEqual(w.stages, h.prefixes)
            unit = experiment(f, w.stages)
            self.assertTrue(context_equal(h.term, unit.network.term))
            model = experiment(f, w.stages, weights=weights, population=46**t)
            self.assertEqual(model.probability_roots,
                             tuple(h.roots(n)[int(s == "D")] for n, s in f.labels))
            self.assertNotEqual(unit.probability_roots, model.probability_roots)
            self.assertEqual([s.det_squared for s in h.equations.stages.values()],
                             [s.det_squared for s in model.network.equations.stages.values()])
            full.append(h.term)
            words.append(w.term)
        self.assertEqual(f.state(words[1]-words[0]).edges, {(d, c)})
        self.assertFalse(f.state(full[1]-full[0]).edges)
        self.assertEqual(f.state(full[0]-full[1]).edges, {(c, b), (d, b)})

    def test_mixed_basis_and_zero_case(self):
        original = stage_network(reports("aaabbaba").filtration().stages)
        w = from_graph(original.frame, original.term)
        self.assertEqual(w.stages[1], {(1, -2)})
        self.assertEqual(experiment(original.frame, w.stages).network.prefixes, w.stages)
        f = Frame(["z"])
        self.assertEqual(read_word(f, "zzz").cuts, (0, 3))
        self.assertEqual(from_graph(f, f.C()).letters, ("z",))
        m = experiment(f, ("", "z"), weights=(0,), population=8)
        self.assertEqual(m.gram, ((1,),))
        self.assertEqual(m.probability_roots, (0,))

    def test_graph_requires_one_connector(self):
        f = Frame("ab")
        other = Frame("ab")
        # Multiplication takes the term's connector from the right, but
        # freezes the new arrow with the connector on the left.
        mixed = other.C("a") * f.C("b")
        self.assertIs(mixed.operator, f.connector)
        with self.assertRaises(ValueError):
            from_graph(f, mixed)

        shared = Frame("ba", connector=f.connector)
        self.assertEqual(from_graph(f, shared.C("a") * f.C("b")).letters, ("a", "b"))

    def test_invalid_claims(self):
        f = Frame("ab")
        for roots in ((), ("",), ("a", "ab"), ("", "a", "b", "ab"), ("", "z", "ab")):
            with self.assertRaises(ValueError):
                from_roots(f, roots)
        for letters in ("", "a", "abc"):
            with self.assertRaises(ValueError):
                read_word(f, letters)
        for weights in ((0,), (True, 1), (-1, 1), (2, 0), (1, 1.0)):
            with self.assertRaises(ValueError):
                experiment(f, ("", "a", "ab"), weights=weights)
        for n in (False, 0, 2, 4.0):
            with self.assertRaises(ValueError):
                experiment(f, ("", "a", "ab"), population=n)
        with self.assertRaises(ValueError):
            read_word(f, "ab").violations("c")
        with self.assertRaises(ValueError):
            from_graph(f, f.unit)
        with self.assertRaises(ValueError):
            from_roots(Frame(()), [()])
        with self.assertRaises(ValueError):
            experiment(f, ("", "ab"), weights=(0,))


if __name__ == "__main__":
    unittest.main()
