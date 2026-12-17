"""Independent finite lower bounds, connection and filtration checks."""
from fractions import Fraction
from itertools import combinations, product
import unittest

from category_equations import from_operator
from sympy import Matrix

from lattice_filtration_equations.compositional_deduction import expression_cost
from lattice_filtration_equations.divisibility_minimum import (
    count_products, minimum_connections, minimum_hub_tree,
)
from lattice_filtration_equations.divisibility_walk import network
from lattice_filtration_equations.filtration import canonical_filtration
from lattice_filtration_equations.semantics import context_equal


def adjacency(n):
    v = range(1, n+1)
    return {(i, j) for i in v for j in v if i != j and (not i % j or not j % i)}


def subsets(items):
    for k in range(1, len(items)+1):
        yield from combinations(items, k)


def rectangles(n):
    """Enumerate all oriented rectangles, without closing or peeling."""
    arcs = adjacency(n)
    v = range(1, n+1)
    for s in subsets(v):
        common = [j for j in v if all((i, j) in arcs for i in s)]
        for t in subsets(common):
            yield s, t


def price(i, j):
    edge = min(i, j), max(i, j)
    if edge in {(1, 2), (1, 6), (1, 12), (4, 12)}:
        return 0
    if edge in {(1, 7), (3, 9), (4, 8), (5, 10)}:
        return 4
    if edge == (6, 12):
        return 3
    return 2 if edge == (2, 6) else 1


class MinimumTest(unittest.TestCase):
    def test_exact_twelve(self):
        w = network(12)
        a, b = minimum_connections(w), minimum_hub_tree(w)
        self.assertEqual((count_products(w.term), expression_cost(w.term)), (12, 115))
        self.assertEqual((a.products, b.products, b.cost), (10, 10, 44))
        self.assertEqual(tuple(p.unit for p in a.peels), ((7, 11), (5, 9), (9,)))
        self.assertEqual(tuple(p.center for p in a.peels), (1, 10, 3))
        self.assertEqual(set(b.blocks), {((3,), (6, 9, 12)), ((10,), (2, 5)),
                                         ((8, 12), (2, 4)), ((4, 6), (2, 12))})
        self.assertEqual(b.repair, (2, 5, 7, 9, 11))
        self.assertTrue(context_equal(a.term, b.term))
        self.assertTrue(context_equal(w.term, b.term))
        # Replay the exact term from the Lean file on a fresh connector.
        seen = []
        I, _, C = from_operator(lambda i, j: seen.append((i, j)))
        def both(s, t):
            return C(*s)*C(*t)*C(*s)
        middle = ((both([3], [6, 9, 12]) + both([10], [2, 5])) +
                  (both([8, 12], [2, 4]) + (both([4, 6], [2, 12]) + C(2, 5, 7, 9, 11))))
        term = C(1, I)*middle*C(1, I)
        term.evaluate()
        self.assertEqual(len(seen), 46)
        self.assertEqual(set(seen), adjacency(12))
        self.assertEqual(term.sinks, set(range(1, 13)))
        self.assertEqual(term.sources, term.sinks)
        self.assertEqual(expression_cost(term), 44)
        self.assertEqual(count_products(term), 10)

    def test_packing_and_weight_certificates(self):
        arcs = adjacency(12)
        witness = {(1, 7), (7, 1), (3, 9), (9, 3), (5, 10), (10, 5),
                   (2, 8), (8, 2), (6, 12), (12, 6)}
        self.assertTrue(witness <= arcs)
        self.assertEqual(len(witness), 10)
        for (i, j), (k, l) in combinations(witness, 2):
            self.assertFalse((i, l) in arcs and (k, j) in arcs)
        self.assertEqual(sum(price(*e) for e in arcs), 68)
        self.assertEqual(sum(price(i, j) for i, j in arcs if 1 < i < j), 23)
        count = 0
        for s, t in rectangles(12):
            self.assertLessEqual(sum(price(i, j) for i in s for j in t), len(s)+len(t)+2)
            count += 1
        self.assertEqual(count, 4490)
        # Tightness of the flat-form bound, independent of the two solvers.
        flat = [((1,), (3, 4, 7, 10, 11)), ((1, 3), (6, 9, 12)),
                ((1, 10), (2, 5)), ((2, 12), (4, 6)), ((1, 2, 4), (8, 12))]
        w = network(12)
        _, _, C = from_operator(w.term.operator)
        parts = [C(*s)*C(*t) + C(*t)*C(*s) for s, t in flat]
        term = parts[0]
        for x in parts[1:]:
            term = term+x
        self.assertTrue(context_equal(term, w.term))
        self.assertEqual(expression_cost(term), 67)

    def test_union_is_essential(self):
        w = network(12)
        b = minimum_hub_tree(w)
        covered = [(i, j) for s, t in b.blocks for i, j in product(s, t)]
        naive = covered+[(j, i) for i, j in covered]
        self.assertEqual({e for e in naive if naive.count(e) == 2}, {(4, 12), (12, 4)})
        self.assertEqual(len(naive)+22, 48)
        self.assertEqual(len(b.term.operations), 46)
        # A disjoint rectangle partition would need at least rational rank.
        A = Matrix(12, 12, lambda i, j: int((int(i)+1, int(j)+1) in w.arcs))
        self.assertEqual(A.rank(), 11)

    def test_canonical_and_walk_replay(self):
        for n in range(2, 21):
            w = network(n)
            forms = [minimum_connections(w)]
            if n <= 14:
                forms.append(minimum_hub_tree(w))
            for form in forms:
                self.assertTrue(context_equal(w.term, form.term))
                arcs = {(op.source, op.sink) for op in form.term.operations}
                self.assertEqual(arcs, adjacency(n))
                degrees = [sum(i == u for u, _ in arcs) for i in range(1, n+1)]
                self.assertEqual(tuple(degrees), w.degrees)
                gram = tuple(tuple(d*d if i == j else 0 for j in range(n))
                             for i, d in enumerate(degrees))
                self.assertEqual(canonical_filtration(gram), w.stages)
                for m in range(1, n+1):
                    self.assertEqual(w.mass(m), Fraction(sum(d*d for d in degrees[m-1::m]),
                                                        sum(d*d for d in degrees)))
            if n >= 3:
                large_primes = tuple(i for i in range(n//2+1, n+1)
                                     if all(i % j for j in range(2, i)))
                self.assertEqual(forms[0].peels[0].unit, large_primes)
        for k in (1, 3, 5):
            w = network(12, k)
            self.assertEqual(minimum_hub_tree(w).cost, 44)
            self.assertEqual(minimum_connections(w).products, 10)

    def test_distinct_objectives_and_boundaries(self):
        w = network(8)
        self.assertEqual(minimum_connections(w).products, 7)
        self.assertEqual(minimum_hub_tree(w).products, 8)
        w = network(12)
        I, _, C = from_operator(w.term.operator)
        b = minimum_hub_tree(w)
        terms = [C(*s)*C(*t)*C(*s) for s, t in b.blocks]
        middle = terms[0]+terms[1]+terms[2]+terms[3]
        incomplete = C(1, I)*middle*C(1, I)
        self.assertFalse(context_equal(w.term, incomplete))
        self.assertNotIn(7, incomplete.sinks)
        wrong_ports = C(1)*(middle+C(*b.repair))*C(1)
        self.assertEqual(wrong_ports.operations, w.term.operations)
        self.assertFalse(context_equal(w.term, wrong_ports))
        self.assertEqual(wrong_ports.sinks, {1})

    def test_independent_minimum_by_all_rectangles(self):
        for n in range(2, 8):
            todo = frozenset(adjacency(n))
            # Breadth-first over covered edge sets, with inclusion domination.
            candidates = [frozenset(product(s, t)) for s, t in rectangles(n)]
            frontier = {frozenset()}
            depth = 0
            while todo not in frontier:
                next_sets = {a | b for a in frontier for b in candidates}
                frontier = {a for a in next_sets if not any(a < b for b in next_sets)}
                depth += 1
            self.assertEqual(minimum_connections(network(n)).products, depth)

    def test_search_limits(self):
        with self.assertRaises(ValueError):
            minimum_connections(network(21))
        with self.assertRaises(ValueError):
            minimum_hub_tree(network(16))
        with self.assertRaises(TypeError):
            minimum_hub_tree(12)


if __name__ == "__main__":
    unittest.main()
