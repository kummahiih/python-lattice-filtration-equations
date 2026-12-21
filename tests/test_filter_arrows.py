"""Independent finite checks for the two readings of a filtration."""
from fractions import Fraction
from itertools import combinations, product
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.discard_roots import two_roots
from lattice_filtration_equations.filter_arrows import sieve_network, stage_network
from lattice_filtration_equations.filtration import canonical_filtration
from lattice_filtration_equations.graph_completion import framed_gram
from lattice_filtration_equations.probability_root import root_filter
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.word_origins import experiment


class FilterArrowsTests(unittest.TestCase):
    def test_every_ordered_partition_on_four_labels(self):
        labels = tuple(range(4))
        frame = Frame(labels)
        c = frame.C
        nets = []
        for j in product(range(1, 5), repeat=4):
            if set(j) != set(range(1, max(j)+1)):
                continue
            gram = tuple(tuple(j[i] if i == k else 0 for k in labels) for i in labels)
            names = tuple(sorted(labels, key=j.__getitem__))
            net = stage_network(canonical_filtration(gram), names=names, frame=frame)
            nets.append(net)
            self.assertEqual(net.edges, {(u, v) for u, v in product(labels, repeat=2)
                                         if j[u] <= j[v]})
            for v in labels:
                self.assertEqual(net.entry_rank(v), sum(t <= j[v] for t in j))
            zeros = set()
            for k in range(5):
                lower = max(r for r in net.ranks if r <= k)
                upper = min(r for r in net.ranks if r >= k)
                counts = []
                lo, hi = frozenset(names[:lower]), frozenset(names[:upper])
                for s in combinations(labels, k):
                    x = frozenset(s)
                    term = net.violations(x)
                    state = frame.state(term)
                    self.assertFalse(state.sinks or state.sources or state.passes)
                    self.assertEqual(state.edges, {(u, v) for u in labels for v in x
                                                   if u not in x and j[u] <= j[v]})
                    counts.append(len(state.edges))
                    if not state.edges:
                        zeros.add(x)
                    if lo <= x <= hi:
                        exact = two_roots(frame, c(*x), c(*hi), c(*lo))
                        self.assertTrue(context_equal(term, exact))
                self.assertEqual(min(counts), (k-lower)*(upper-k))
            self.assertEqual(zeros, set(net.prefixes))
        self.assertEqual(len(nets), 75)
        # Compare actual terms on the same connector, even for crossed orders.
        for old in nets:
            cuts = {x: old.violations(x) for k in range(5)
                    for x in map(frozenset, combinations(labels, k))}
            for new in nets:
                union = c()
                for x in new.prefixes:
                    union = union + cuts[x]
                self.assertTrue(context_equal(old.term - new.term, union))
                self.assertEqual(new.edges <= old.edges,
                                 set(old.prefixes) <= set(new.prefixes))

    def test_marked_sieve_and_powers(self):
        for size in range(3, 25):
            first = sieve_network(size)
            two = sieve_network(size, draws=2, frame=first.frame)
            self.assertTrue(two.edges <= first.edges)
            for draws in (1, 2, 3, 4, 7):
                net = first if draws == 1 else two if draws == 2 else sieve_network(
                    size, draws=draws, frame=first.frame)
                if draws >= 2:
                    self.assertTrue(context_equal(two.term, net.term))
                missing = set()
                for n in range(3, size+1, 2):
                    # Enumerate original multiples, with the hub occupying slot one.
                    slots = tuple(range(1, size//n+1))
                    a, b = 1, 0
                    for _ in range(draws):
                        a, b = (sum(b if i%2 == 0 else a for i in slots),
                                sum(a if i%2 == 0 else b for i in slots))
                    p, q = net.roots(n)
                    self.assertEqual((p, q), (Fraction(a, first.mass**draws),
                                               Fraction(b, first.mass**draws)))
                    self.assertEqual((p-q)*first.mass**draws, len(slots)%2)
                    if len(slots)%2:
                        missing.add(((n, "R"), (n, "D")))
                self.assertEqual(first.frame.state(net.excess()).edges, missing)

    def test_draws_and_diagram(self):
        first = sieve_network(12, [5, 7])
        two = sieve_network(12, [5, 7], draws=2, frame=first.frame)
        self.assertEqual((first.ranks, two.ranks), ((0, 1, 4), (0, 1, 2, 4)))
        self.assertEqual((len(first.edges), len(two.edges)), (13, 11))
        self.assertEqual(first.edges-two.edges, {((5, s), (7, "R")) for s in "RD"})
        self.assertTrue(context_equal(first.term-two.term, first.violations(two.prefixes[2])))
        self.assertTrue(context_equal(first.excess(), two.excess()))
        self.assertEqual(first.mass, 46)
        self.assertEqual(first.roots(7), (Fraction(1, 46), 0))
        for size in (12, 15, 18):
            r = root_filter(size, [3])
            net = sieve_network(size, [3])
            self.assertEqual(tuple(x*x for x in net.roots(3)), r.probabilities(3))

    def test_arrow_order_loses_metric(self):
        u = sieve_network(12, [3])
        v = sieve_network(18, [3], frame=u.frame)
        self.assertTrue(context_equal(u.term, v.term))
        self.assertNotEqual(u.roots(3), v.roots(3))
        g = framed_gram(u.term, u.frame.labels, u.frame.labels)
        self.assertEqual(g, ((3, 2), (2, 3)))
        self.assertEqual(canonical_filtration(g)[1].basis, ((1, -1),))
        self.assertEqual(u.ranks, (0, 2))

    def test_word_columns_and_whole_stages(self):
        for word, ranks, line in (("ababb", (0, 1, 2), (0, 1)),
                                  ("babab", (0, 2), None),
                                  ("bbaba", (0, 1, 2), (1, 0)),
                                  ("aaabbaba", (0, 1, 2), (1, -2)),
                                  ("aba", (0, 1), (1,))):
            f = experiment(word).filtration()
            net = stage_network(f.stages)
            self.assertEqual(net.ranks, ranks)
            self.assertEqual(net.equations.chain_edges, f.equations.chain_edges)
            if line:
                self.assertEqual(net.prefixes[1], {line})
            self.assertEqual({(u, v) for u, v in net.edges if u != v},
                             {(x, y) for x, y in product(net.frame.labels, repeat=2)
                              if x != y and all(y not in s or x in s for s in net.prefixes)})

    def test_a_gram_forgets_direction(self):
        frame = Frame("abc")
        a, b, c = map(frame.C, frame.labels)
        forward, reverse = a*b+b*c+c*a, b*a+c*b+a*c
        self.assertNotEqual(frame.state(forward).edges, frame.state(reverse).edges)
        for t in (forward, reverse):
            g = framed_gram(t, frame.labels, frame.labels)
            self.assertEqual(g, ((2, 0, 0), (0, 2, 0), (0, 0, 2)))
            self.assertEqual(stage_network(canonical_filtration(g)).ranks, (0, 3))

    def test_sweep_can_stop_too_early(self):
        net = sieve_network(9)
        self.assertEqual(net.ranks, (0, 3, 7, 8))
        a, b, c, d = sorted(net.prefixes[2]-net.prefixes[1])
        e, = net.prefixes[3]-net.prefixes[2]
        x = net.prefixes[1] | {c, d, e}
        for v in (c, e, d, a, b, *net.prefixes[1]):
            if len(net.violations(x ^ {v}).operations) < len(net.violations(x).operations):
                x = x ^ {v}
        self.assertEqual(x, net.prefixes[1] | {c})
        self.assertEqual(len(net.violations(x).operations), 3)
        self.assertFalse(net.violations(x - {c}).operations)

    def test_bad_inputs(self):
        for invalid in (False, 0, -1, 1.5):
            with self.assertRaises(ValueError):
                sieve_network(12, [5, 7], draws=invalid)
        net = sieve_network(12, [5, 7])
        with self.assertRaises(ValueError):
            sieve_network(12, [5], frame=net.frame)
        with self.assertRaises(ValueError):
            net.roots(3)
        with self.assertRaises(ValueError):
            net.missing([((5, "R"), (7, "absent"))])
        with self.assertRaises(ValueError):
            stage_network((), names=())
        with self.assertRaises(ValueError):
            stage_network(experiment("ababa").filtration().stages, names=("a", "a"))


if __name__ == "__main__":
    unittest.main()
