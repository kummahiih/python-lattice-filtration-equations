"""CCV differential tests. Run with the project installed, Python 3.10+."""
from collections import Counter
from itertools import product
from random import Random
from unittest import TestCase, main

import root_replay as ref
from lattice_filtration_equations.component_roots import (
    compile_fiber, compile_sieve, fiber_equation, prime_eligibility, sieve_decision,
)
from lattice_filtration_equations.discard_roots import ForcedRoot
from lattice_filtration_equations.semantics import context_equal


def example_169():
    graph = ref.sieve(169)
    groups = ({2}, {3, 13}, {5, 7, 11})
    ties = {39: 3, 117: 13, 35: 5, 77: 7, 55: 11}
    chosen = {}
    for j, options in graph.items():
        first = next(group.intersection(options) for group in groups
                     if not group.isdisjoint(options))
        chosen[j] = ties[j] if j in ties else min(first)
    return graph, frozenset((p, j) for j, p in chosen.items())


def expands(base, blocks):
    return {base ^ frozenset().union(*part) for part in ref.subsets(blocks)}


class ComponentTests(TestCase):
    def compare(self, graph, family, base, closed, n=None):
        if n is not None:
            self.assertEqual(sieve_decision(n, base), closed)
        cycles = ref.residual_cycles(graph, base)
        try:
            plan = compile_fiber(graph, base) if n is None else compile_sieve(n, base)
        except ForcedRoot as error:
            self.assertFalse(closed)
            a, b, c = error.witnesses
            self.assertEqual(a, base)
            self.assertEqual(len({a, b, c}), 3)
            self.assertTrue({a, b, c} <= family)
            self.assertIn(a ^ b, cycles)
            self.assertIn(a ^ c, cycles)
            self.assertTrue((a ^ b) & (a ^ c))
            self.assertEqual(error.forced, ref.majority(a, b, c))
            self.assertNotIn(error.forced, family)
            return None
        self.assertTrue(closed)
        self.assertEqual(set(plan.blocks), cycles)
        self.assertEqual(len(plan.blocks), len(cycles))
        self.assertEqual(expands(base, plan.blocks), family)
        self.assertTrue(all(plan.accepts(row) for row in family))
        self.assertEqual(len(family), 1 << len(plan.blocks))
        return plan

    def test_census(self):
        graphs = total = closed = accepted = rejected = 0
        for p in range(1, 4):
            options = [s for s in ref.subsets(range(p)) if s]
            for c in range(1, 5):
                for columns in product(options, repeat=c):
                    graph = dict(enumerate(columns))
                    graphs += 1
                    for family in ref.fibers(graph):
                        total += 1
                        ok = ref.majority_closed(family)
                        closed += ok
                        for base in family:
                            if self.compare(graph, family, base, ok) is None:
                                rejected += 1
                            else:
                                accepted += 1
        self.assertEqual((graphs, total, closed, total-closed, accepted+rejected),
                         (2924, 14844, 12764, 2080, 22964))
        print(f"census: {graphs} graphs, {total} fibres, {closed} closed, "
              f"{accepted} accepted bases, {rejected} verified ForcedRoot certificates")

    def test_sieve(self):
        for n in range(2, 301):
            self.assertEqual(prime_eligibility(n), ref.sieve(n))
        counts = Counter()
        for n in range(2, 31):
            graph = ref.sieve(n)
            for family in ref.fibers(graph):
                ok = ref.majority_closed(family)
                for base in family:
                    plan = self.compare(graph, family, base, ok, n)
                    counts[ok] += 1
                    if plan is not None:
                        self.assertTrue(set(plan.gram_diagonal) <= {4, 6})
        print(f"sieve 2..30: {counts[True]} accepted, {counts[False]} rejected bases")

    def test_actual_terms(self):
        total = 0
        graph = ref.sieve(12)
        for family in ref.fibers(graph):
            for base in family:
                plan = compile_sieve(12, base)
                for sparse, (frame, evaluate) in enumerate(
                        (fiber_equation(graph, base), plan.equation())):
                    for subset in ref.subsets(frame.labels):
                        x = frozenset(subset)
                        expected = x in family
                        self.assertEqual(plan.accepts(x), expected)
                        term = evaluate(x)
                        self.assertEqual(context_equal(term, frame.C()), expected)
                        state = frame.state(term)
                        self.assertFalse(state.passes or state.sources or state.sinks)
                        if not sparse:
                            changed = x ^ base
                            fixed = changed - plan.free
                            edges = set(product(fixed, fixed))
                            for block in ref.residual_cycles(graph, base):
                                row = [e for e in frame.labels if e in block]
                                edges.update((u, v) for u, v in zip(row, row[1:] + row[:1])
                                             if u not in changed and v in changed)
                            self.assertEqual(state.edges, edges)
                        total += 1
        self.assertEqual(total, 2048)
        print(f"N=12: {total} actual terms across both modes and all bases")

    def test_18(self):
        graph = ref.sieve(18)
        base = frozenset((3 if j == 6 else min(opts), j) for j, opts in graph.items())
        with self.assertRaises(ForcedRoot) as failure:
            compile_sieve(18, base)
        self.assertEqual(failure.exception.forced,
                         frozenset((min(opts), j) for j, opts in graph.items()))
        self.assertEqual({next(j for p, j in row if p == 3 and j % 6 == 0)
                          for row in failure.exception.witnesses}, {6, 12, 18})

    def test_169(self):
        graph, base = example_169()
        cycles = ref.residual_cycles(graph, base)
        family = expands(base, cycles)
        self.assertEqual(len(family), 4)
        for a in family:
            plan = self.compare(graph, family, a, True, 169)
            self.assertEqual(plan.components, ({2}, {3, 13}, {5, 7, 11}))
            self.assertEqual(plan.gram_diagonal, (4, 6))
            d = ref.degrees(169, a)
            self.assertEqual(tuple(d[p] for p in (2, 3, 5, 7, 11, 13)),
                             (84, 27, 9, 6, 3, 6))
            frame, evaluate = plan.equation()
            for row in family:
                self.assertTrue(context_equal(evaluate(row), frame.C()))
            for label in plan.labels:
                x = a ^ {label}
                self.assertFalse(plan.accepts(x))
                self.assertFalse(context_equal(evaluate(x), frame.C()))
        print(f"N=169: {len(plan.labels)} labels, {len(family)} roots, "
              f"Gram diagonal {plan.gram_diagonal}")

    def test_sample(self):
        rng = Random(347)
        count = 0
        for _ in range(250):
            p = rng.randint(4, 6)
            graph = {j: tuple(rng.sample(range(p), rng.randint(1, 3)))
                     for j in range(rng.randint(2, 7))}
            for family in ref.fibers(graph):
                closed = ref.majority_closed(family)
                for base in family:
                    self.compare(graph, family, base, closed)
                    count += 1
        print(f"sample: {count} bases on 250 graphs, seed 347")

    def test_large_sieve(self):
        n = 10000
        graph = prime_eligibility(n)
        base = frozenset((opts[0], j) for j, opts in graph.items())
        self.assertTrue(sieve_decision(n, base))
        plan = compile_sieve(n, base)
        self.assertFalse(plan.blocks)
        frame, evaluate = plan.equation()
        self.assertTrue(context_equal(evaluate(base), frame.C()))
        self.assertFalse(context_equal(evaluate(()), frame.C()))
        # Reverse one arc between the first and last active primes.
        q = max(p for p, _ in base)
        changed = base ^ {(2, 2*q), (q, 2*q)}
        self.assertFalse(sieve_decision(n, changed))
        with self.assertRaises(ForcedRoot) as failure:
            compile_sieve(n, changed)
        error = failure.exception
        totals = Counter(p for p, _ in changed)

        def valid(row):
            return (row <= plan.universe and Counter(p for p, _ in row) == totals
                    and Counter(j for _, j in row) == Counter(graph.keys()))

        self.assertTrue(all(valid(row) for row in error.witnesses))
        self.assertEqual(error.forced, ref.majority(*error.witnesses))
        self.assertFalse(valid(error.forced))

    def test_general(self):
        # A long cycle and two cycles sharing a vertex are valid off the sieve.
        # The last graph reuses a chosen incidence across two distinct exits.
        for graph in (
            {0: (0, 1), 1: (1, 2), 2: (2, 3), 3: (3, 0)},
            {0: (0, 1), 1: (1, 0), 2: (0, 2), 3: (2, 0)},
            {0: (0, 1, 2), 1: (1, 0), 2: (2, 0)},
        ):
            for family in ref.fibers(graph):
                for a in family:
                    self.compare(graph, family, a, ref.majority_closed(family))
        size = 5000
        cycle = {j: (j, (j+1) % size) for j in range(size)}
        plan = compile_fiber(cycle, ((j, j) for j in cycle))
        self.assertEqual(plan.gram_diagonal, (2*size,))

    def test_invalid_and_empty(self):
        for graph, base in (({0: (1,)}, ()), ({0: (1,)}, [(2, 0)]),
                            ({0: (1, 2)}, [(1, 0), (2, 0)]),
                            ({0: (1, 1)}, [(1, 0)]), ({}, [(0, 0)])):
            with self.assertRaises(ValueError):
                compile_fiber(graph, base)
        for n in (2, 3):
            plan = compile_sieve(n, ())
            self.assertTrue(plan.accepts(()))
            frame, evaluate = plan.equation()
            self.assertTrue(context_equal(evaluate(()), frame.C()))
            for check in (plan.accepts, evaluate):
                with self.assertRaises(ValueError):
                    check([(2, 4)])


if __name__ == "__main__":
    main(verbosity=2)
