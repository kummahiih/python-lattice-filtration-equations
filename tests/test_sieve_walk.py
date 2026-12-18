"""CLXXXV. Controls across the graph, lattice, and walk interpretations."""
import csv
from fractions import Fraction as F
import json
from pathlib import Path
import unittest

from sympy import Matrix

import verify_sieve_walk as verifier
from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.divisibility_minimum import minimum_connections
from lattice_filtration_equations.divisibility_walk import network
from lattice_filtration_equations.sieve_walk import (
    HIGHER, LOWER, SIEVE, STAR, V, hub_interval, marker_check, mean_returns, switched_walk,
)


class SieveTests(unittest.TestCase):
    def test_degree_switches_preserve_flag_and_coincidence_laws(self):
        for r in (1, 2, 4):
            w = network(12, r)
            for edges, price in ((LOWER, 8), (SIEVE, 10), (HIGHER, 11)):
                g = switched_walk(w, edges)
                d = [sum(i in edge for edge in edges) for i in V]
                self.assertEqual(len(g.arcs), 46)
                self.assertEqual(g.blocks(), w.blocks())
                self.assertEqual(g.lattice.gram, tuple(
                    tuple(x**r if i == j else 0 for j in V) for i, x in enumerate(d, 1)))
                self.assertEqual(minimum_connections(g).products, price)
                weights = [x**r for x in d]
                for m in V:
                    self.assertEqual(g.mass(m), F(sum(weights[m-1::m]), sum(weights)))

    def test_invalid_switches_cannot_reuse_the_lattice(self):
        w = network(12)
        for edges in (SIEVE - {(1, 2)}, SIEVE | {(3, 5)}, [*SIEVE, (2, 4)],
                      SIEVE | {(2, 2)}, SIEVE | {(1, 13)}):
            with self.assertRaises(ValueError):
                switched_walk(w, edges)

    def test_marker_and_hub(self):
        self.assertEqual(marker_check(), 512)
        low, high = hub_interval()
        self.assertEqual((len(low.edges), len(high.edges)), (24, 46))
        self.assertEqual(low.sinks, low.sources)
        self.assertEqual(low.sinks, set(V[1:]))
        self.assertFalse(low.passes)
        self.assertEqual(high.edges - low.edges, STAR | {(j, i) for i, j in STAR})
        frame = Frame(V)
        hub = frame.C(1, frame.I)
        self.assertEqual(frame.state(hub * frame.term(low) * hub),
                         frame.state(hub * frame.term(high) * hub))
        # Freshness fails at a label that is already an endpoint.
        x = frame.C(2)
        y = x + frame.C()*frame.C(1)*frame.C(2)
        self.assertNotEqual(frame.state(x), frame.state(y))
        self.assertEqual(frame.state(hub*x*hub), frame.state(hub*y*hub))

    def test_matrix_powers_and_triangle_weights(self):
        for edges, third in ((LOWER, F(899, 15840)), (SIEVE, F(29, 495)),
                             (HIGHER, F(1801, 31680))):
            a = Matrix([[int((min(i, j), max(i, j)) in edges) for j in V] for i in V])
            p = Matrix.diag(*(sum(row) for row in a.tolist())).inv()*a
            readings = mean_returns(edges)
            self.assertEqual(readings, tuple(F((p**t).trace()/12) for t in range(1, 6)))
            self.assertEqual(readings[2], third)
            self.assertEqual(verifier.triangle_return(edges), third)
        self.assertEqual(mean_returns(HIGHER)[1], mean_returns(SIEVE)[1])

    def test_collisions_in_published_rows(self):
        path = Path(__file__).resolve().parents[1] / "doc" / "data" / "sieve-census.csv"
        with path.open(encoding="utf-8", newline="") as f:
            rows = {int(r["class"]): r for r in csv.DictReader(f)}
        for left, right, steps, prices in ((22, 64, (1, 2, 3), (9, 10)),
                                            (30, 32, (4,), (11, 10))):
            a, b = rows[left], rows[right]
            self.assertEqual((int(a["products"]), int(b["products"])), prices)
            for t in steps:
                self.assertEqual(a[f"return_{t}"], b[f"return_{t}"])
            self.assertNotEqual(a["return_5"], b["return_5"])
            for row in (a, b):
                edges = STAR | {tuple(e) for e in json.loads(row["core_edges"])}
                self.assertEqual(mean_returns(edges), verifier.moments(edges))

    def test_cover_verifier_rejects_redundant_and_missing_rectangles(self):
        answer = minimum_connections(network(12))
        verifier.check_cover(SIEVE, answer.blocks)
        for boxes in (answer.blocks[:-1], answer.blocks + answer.blocks[:1]):
            with self.assertRaises(AssertionError):
                verifier.check_cover(SIEVE, boxes)


if __name__ == "__main__":
    unittest.main()
