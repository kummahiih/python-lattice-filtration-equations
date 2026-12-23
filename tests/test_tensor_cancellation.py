"""CCXII. Compare the category operations with direct inequalities and lattice flags."""
from collections import Counter
from itertools import product
from math import factorial, prod
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.discard_roots import seal
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.tensor_cancellation import (
    CELLS, SIX, CancellationEquation, balanced_sides, failures, network,
    obstruction, realize, refinement, rules,
)
from lattice_filtration_equations.tensor_census import census
from lattice_filtration_equations.tensor_subgrids import Certificate, subgrids

BAD = ((1, 2, 6, 12, 14), (3, 4, 9, 13, 15),
       (5, 7, 11, 17, 18), (8, 10, 16, 19, 20))


class CancellationTests(unittest.TestCase):
    def test_three_factors_with_multiplicities_and_shared_cells(self):
        order = ("000", "010", "100", "001", "101", "110", "011", "111")
        cells = tuple(tuple(map(int, word)) for word in order)
        frame = Frame(cells)
        _, a, b, c, d, e, f, _ = cells
        pairs = ((a, b), (a, b), (b, c), (d, e), (d, f))

        def graph(score):
            term = frame.C()
            for u, v in product(cells, repeat=2):
                if score(u) <= score(v):
                    term = term + frame.C(u)*frame.C(v)
            return seal(frame, term)

        bad = graph(cells.index)
        lhs, rhs = balanced_sides(frame, bad, pairs)
        self.assertEqual(frame.state(lhs).edges, {(a, b)})
        self.assertTrue(context_equal(rhs, frame.C()))
        self.assertFalse(context_equal(lhs, rhs))
        with self.assertRaises(ValueError):
            balanced_sides(frame, bad, pairs[1:])
        for weights in product((1, 2, 3), repeat=3):
            good = graph(lambda u: sum(i*w for i, w in zip(u, weights)))
            self.assertTrue(context_equal(*balanced_sides(frame, good, pairs)), weights)
        # A disjoint rule can also be evaluated with the cyclic construction.
        eq = CancellationEquation(frame, ((a, b), (d, f)))
        self.assertEqual(frame.state(eq(bad)).edges, {(b, a), (f, d)})

    def test_strict_census_and_tied_coarsenings(self):
        counts, wide = census()
        self.assertEqual(sum(counts.values()),
                         factorial(20)//prod(8-i-j for i in range(4) for j in range(5)))
        self.assertEqual(counts, {3: 1459657, 4: 50186, 6: 28, 0: 152933})
        self.assertEqual(wide, dict(enumerate((24, 228, 500, 620, 444, 172, 28), 14)))
        self.assertEqual(sum(wide.values()), 2016)

    def test_strict_repairs_and_deletions(self):
        self.assertEqual(refinement("++++++"), BAD)
        cert = obstruction(BAD)
        self.assertEqual(cert.arrows, SIX[0])
        self.assertTrue(cert.verify(BAD))
        original = network(BAD)
        repairs = []
        for i, (u, v) in enumerate(SIX[0]):
            word = "+"*i+"-"+"+"*(5-i)
            table, weights = refinement(word), realize(word)
            self.assertTrue(weights.verify(table))
            self.assertEqual(network(table).edges ^ original.edges, {(u, v), (v, u)})
            repairs.append(weights.weights)
        # Delete one row or column. Reverse a pair that lost an endpoint,
        # then restrict the working Gram diagonals from that repair.
        for axis, shape in enumerate(((3, 5), (4, 4))):
            parts = list(subgrids(BAD, *shape))
            self.assertEqual(len(parts), 4+axis)
            for k, table in enumerate(reversed(parts), 1):
                i = next(i for i, (u, v) in enumerate(SIX[0]) if k in (u[axis], v[axis]))
                w = list(repairs[i])
                w[axis] = w[axis][:k-1]+w[axis][k:]
                self.assertTrue(Certificate(weights=tuple(w)).verify(table))

    def test_every_refinement(self):
        frame = Frame(CELLS)
        eq = CancellationEquation(frame, SIX[0])
        cases = Counter()
        for signs in product("+-0", repeat=6):
            word = "".join(signs)
            table = refinement(word)
            t = dict(zip(CELLS, (x for row in table for x in row)))
            # Supply just the twelve masked edge bits, derived from the table.
            graph = frame.C()
            for u, v in SIX[0]:
                if t[u] <= t[v]:
                    graph = graph + frame.C(u)*frame.C(v)
                if t[v] <= t[u]:
                    graph = graph + frame.C(v)*frame.C(u)
            error = eq(seal(frame, graph))
            ok = ("+" in signs) == ("-" in signs)
            self.assertEqual(context_equal(error, frame.C()), ok, word)
            witness = obstruction(table)
            self.assertEqual(witness is None, ok, word)
            cases[ok, "0" in signs] += 1
            if ok:
                a, b = realize(word).weights
                values = {(i, j): a[i-1]*b[j-1] for i, j in CELLS}
                for u, v in product(CELLS, repeat=2):
                    self.assertEqual(t[u] <= t[v], values[u] <= values[v], word)
            else:
                expected = {(v, u) for u, v in witness.arrows if t[u] < t[v]}
                self.assertEqual(frame.state(error).edges, expected, word)
                with self.assertRaises(ValueError):
                    realize(word)
        self.assertEqual(cases, {(True, False): 62, (False, False): 2,
                                 (True, True): 541, (False, True): 124})

    def test_all_rules_on_full_graphs(self):
        self.assertEqual(Counter(map(len, rules())), {3: 40, 4: 230, 6: 6})
        frame = Frame(CELLS)
        for word in ("000000", "++++++"):
            net = network(refinement(word), frame)
            failed = [pairs for pairs, error in failures(net)]
            self.assertEqual(failed, [] if word == "000000" else [SIX[0]])
            self.assertEqual(context_equal(*balanced_sides(frame, net.term, SIX[0])),
                             word == "000000")
        # Passing the one six-pair equation alone is not a general test.
        other = ((1, 2, 6, 7, 8), (3, 5, 9, 10, 11),
                 (4, 12, 13, 14, 15), (16, 17, 18, 19, 20))
        self.assertTrue(context_equal(CancellationEquation(frame, SIX[0])(
            network(other, frame).term), frame.C()))
        self.assertTrue(obstruction(other).verify(other))

    def test_invalid_inputs(self):
        f = Frame(CELLS)
        for pairs in ((), SIX[0][1:], SIX[0]*2, (((1, 1), (6, 1)),)):
            with self.assertRaises(ValueError):
                CancellationEquation(f, pairs)
        eq = CancellationEquation(f, SIX[0])
        for term in (f.C((1, 1)), f.unit, Frame(CELLS).C()):
            with self.assertRaises(ValueError):
                eq(term)
        for word in ("+", "+0000?", "0"*7, None):
            with self.assertRaises(ValueError):
                refinement(word)
        for table in (BAD[:3], BAD[:3]+(BAD[2],), BAD[:3]+((16,),)):
            with self.assertRaises(ValueError):
                obstruction(table)
