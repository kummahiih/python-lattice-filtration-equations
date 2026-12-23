"""Independent checks for CCX using subsets, product weights and merged strict flags."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, prod
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.discard_roots import meet
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.tensor_filters import census, cycle_tests, tensor_filter, trial_flag


def merged_orders():
    """Rank the seven interior entries strictly, then erase arbitrary rank boundaries."""
    def increasing(t):
        return all(t[k] < t[k+1] for k in (0, 1, 3, 4, 6, 7)) and all(
            t[k] < t[k+3] for k in range(6))

    orders = set()
    for middle in permutations(range(2, 9)):
        strict = (1,) + middle + (9,)
        if increasing(strict):
            for mask in range(256):
                t = tuple(1 + (mask & ((1 << (r-1))-1)).bit_count() for r in strict)
                if increasing(t):
                    orders.add(t)
    return orders


class TensorFilterTests(unittest.TestCase):
    def test_all_subsets_and_all_stage_witnesses(self):
        for a, b in [((1,), (1,)), ((1, 4), (1, 4)), ((4, 1, 1), (3, 2)),
                     ((1, 2), (3, 3, 1)), ((1, 2, 3), (1, 3, 9))]:
            f = tensor_filter(a, b)
            frame = f.metric.frame
            values = {(i, j): p*q for i, p in enumerate(a, 1) for j, q in enumerate(b, 1)}
            grid = {((i, j), (k, l)) for (i, j), (k, l) in product(values, repeat=2)
                    if a[i-1] <= a[k-1] and b[j-1] <= b[l-1]}
            self.assertEqual(frame.state(f.grid).edges, grid)
            self.assertEqual(f.metric.edges, {(u, v) for u, v in product(values, repeat=2)
                                              if values[u] <= values[v]})
            self.assertTrue(context_equal(f.grid - f.metric.term, frame.C()))
            for stage, prefix in zip(f.metric.equations.stages.values(), f.metric.prefixes):
                self.assertEqual(stage.det_squared, prod(values[c] for c in prefix))
            roots = set()
            common = f.metric.term
            for size in range(len(values)+1):
                for x in map(frozenset, combinations(values, size)):
                    term = f.violations(x)
                    state = frame.state(term)
                    self.assertFalse(state.sinks or state.sources or state.passes)
                    self.assertEqual(state.edges, {(u, v) for u, v in grid if u not in x and v in x})
                    if not context_equal(term, frame.C()):
                        continue
                    roots.add(x)
                    p, q, cutoff = f.realize(x)
                    self.assertEqual(x, {(i, j) for i, j in values if p[i-1]*q[j-1] <= cutoff})
                    witness = tensor_filter(p, q, frame=frame)
                    self.assertEqual(witness.left.prefixes, f.left.prefixes)
                    self.assertEqual(witness.right.prefixes, f.right.prefixes)
                    self.assertIn(x, witness.metric.prefixes)
                    common = meet(common, witness.metric.term)
            self.assertTrue(context_equal(common, f.grid))
            self.assertLessEqual(set(f.metric.prefixes), roots)
            n, m = len(set(a)), len(set(b))
            self.assertEqual(len(roots), comb(n+m, n))

    def test_crossing_and_tie(self):
        frame = Frame(product((1, 2), repeat=2))
        low, tie, high = (tensor_filter((1, 4), (1, t), frame=frame) for t in (2, 4, 8))
        self.assertTrue(context_equal(low.grid, high.grid))
        self.assertTrue(context_equal(low.grid, tie.grid))
        self.assertTrue(context_equal(low.metric.term + high.metric.term, tie.metric.term))
        self.assertTrue(context_equal(meet(low.metric.term, high.metric.term), tie.grid))
        row = {(1, 1), (1, 2)}
        self.assertIn(row, low.metric.prefixes)
        for f in (tie, high):
            self.assertEqual(frame.state(f.metric.violations(row)).edges, {((2, 1), (1, 2))})
        self.assertEqual(tie.metric.ranks, (0, 1, 3, 4))
        self.assertEqual(tie.metric.equations.stages["L2"].quotient_det_squared, 16)

    def test_two_metrics_recover_the_grid(self):
        # All marked orders on one to three axes, including permutations and ties.
        orders = [a for n in range(1, 4) for a in product(range(1, n+1), repeat=n)
                  if set(a) == set(range(1, max(a)+1))]
        self.assertEqual(len(orders), 17)
        for a, b in product(orders, repeat=2):
            n, m = max(a), max(b)
            rows = tensor_filter([2**(m*i) for i in a], [2**j for j in b])
            cols = tensor_filter([2**i for i in a], [2**(n*j) for j in b],
                                 frame=rows.metric.frame)
            self.assertTrue(context_equal(rows.grid, cols.grid))
            self.assertTrue(context_equal(meet(rows.metric.term, cols.metric.term), rows.grid))

    def test_every_three_by_three_flag(self):
        flags = census()
        self.assertEqual(set(flags), merged_orders())
        self.assertEqual(Counter(map(max, flags)), {5: 1, 6: 14, 7: 56, 8: 84, 9: 42})
        self.assertEqual(Counter(max(t) for t, w in flags.items() if w),
                         {5: 1, 6: 6, 7: 32, 8: 64, 9: 36})
        self.assertIsNone(flags[1, 2, 3, 2, 4, 5, 4, 5, 6])
        cells = tuple(product(range(1, 4), repeat=2))
        for times, witness in flags.items():
            if witness is None:
                # The two triples have equal products by their row and column counts.
                gaps = (times[1]-times[3], times[5]-times[7], times[6]-times[2])
                self.assertTrue(any(gaps))
                self.assertTrue(max(gaps) <= 0 or min(gaps) >= 0)
                continue
            a, b = witness
            self.assertTrue(a[0] < a[1] < a[2] and b[0] < b[1] < b[2])
            net = tensor_filter(a, b).metric
            expected = tuple(frozenset(c for c, t in zip(cells, times) if t <= k)
                             for k in range(max(times)+1))
            self.assertEqual(net.prefixes, expected)
            forward, backward = cycle_tests(net)
            self.assertEqual(forward, backward)

    def test_invalid_inputs(self):
        for a in ((), (0,), (-3,), (True,), (1.0,)):
            for pair in ((a, (1,)), ((1,), a)):
                with self.assertRaises(ValueError):
                    tensor_filter(*pair)
        with self.assertRaises(ValueError):
            tensor_filter((1, 2), (3, 4), max_cells=3)
        with self.assertRaises(ValueError):
            tensor_filter((1,), (1,), frame=Frame([1]))
        f = tensor_filter((1, 1), (1, 2))
        with self.assertRaises(ValueError):
            f.violations({(0, 1)})
        with self.assertRaises(ValueError):
            f.realize({(1, 1)})
        with self.assertRaises(ValueError):
            cycle_tests(f.metric)
        for times in ((), (1,)*9, (1, 2, 3, 2, 3, 4, 3, 4, 6), (True, 2, 3, 2, 3, 4, 3, 4, 5)):
            with self.assertRaises(ValueError):
                trial_flag(times)
