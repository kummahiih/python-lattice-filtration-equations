from dataclasses import replace
import unittest

from lattice_filtration_equations.shortest_path_benchmark import (
    METHODS, benchmark_cases, route,
)
from lattice_filtration_equations.symbolic_shortest_path import (
    SymbolicPathGraph, compare_lengths, shortest_path,
)
from lattice_filtration_equations.transformations import Lattice


class RoutingBenchmarkTests(unittest.TestCase):
    def test_matched_cases_and_original_full_source_oracle(self):
        expected = {
            "rectangle": ((74, 760, 263), (47, 491, 170), (15, 194, 49)),
            "wall": ((52, 215, 168), (43, 165, 138), (37, 336, 120)),
            "three-dimensional": ((125, 2883, 597), (114, 2756, 556), (13, 246, 45)),
            "irrational": ((23, 80, 72), (14, 77, 45), (8, 50, 23)),
            "tied-slopes": ((24, 119, 75), (14, 78, 45), (14, 78, 45)),
        }
        for name, graph, start, goal, methods in benchmark_cases():
            with self.subTest(case=name):
                original = shortest_path(graph, start, goal)
                self.assertTrue(original.verify())
                runs = [route(graph, start, goal, m) for m in methods]
                self.assertEqual(tuple((r.expanded, r.comparisons, r.relaxations)
                                       for r in runs), expected[name])
                for run in runs:
                    self.assertTrue(run.certificate.verify())
                    self.assertEqual(compare_lengths(run.certificate.squared_edges,
                                                     original.squared_edges), 0)
                    self.assertLessEqual(run.expanded, len(graph.points))
                if name == "rectangle":
                    self.assertEqual(runs[2].certificate.length, 19)
                    self.assertLess(runs[2].expanded, runs[0].expanded)
                    self.assertLess(runs[2].expanded, runs[1].expanded)
                if name == "three-dimensional":
                    self.assertEqual(runs[2].certificate.length, 24)
                if name == "tied-slopes":
                    self.assertEqual(runs[1].certificate.settled,
                                     runs[2].certificate.settled)
                    self.assertEqual(runs[1].comparisons, runs[2].comparisons)

    def test_mixed_edge_and_unreachable(self):
        g = SymbolicPathGraph(Lattice("L", ((1, 0), (0, 4))),
                              (("s", (0, 0)), ("a", (1, 0)), ("t", (1, 1))),
                              (("s", "a"), ("a", "t"), ("s", "t")))
        with self.assertRaisesRegex(ValueError, "multiple"):
            route(g, "s", "t", "canonical-stages")
        for m in METHODS[:2]:
            c = route(g, "s", "t", m).certificate
            self.assertTrue(c.verify())
            self.assertEqual(c.path, ("s", "t"))
            self.assertEqual(c.squared_edges, (5,))
            self.assertFalse(replace(c, method="canonical-stages").verify())
        g = SymbolicPathGraph(g.lattice, g.points, (("s", "a"),))
        for m in METHODS:
            c = route(g, "s", "t", m).certificate
            self.assertTrue(c.verify())
            self.assertIsNone(c.path)
            self.assertFalse(replace(c, settled=(("s", ("s",)),)).verify())
            same = route(g, "s", "s", m).certificate
            self.assertTrue(same.verify())
            self.assertEqual(same.path, ("s",))

    def test_immutable_goal_witnesses_and_precision(self):
        g = SymbolicPathGraph(Lattice("line", ((1,),)),
                              (("s", (0,)), ("t", (1,))), ())
        for method in METHODS:
            c = route(g, "s", "t", method).certificate
            self.assertTrue(c.verify())
            for bits in (True, 0, 1025, 1.0):
                self.assertFalse(c.verify(max_bits=bits))
            for bad in (list(c.settled), tuple(list(r) for r in c.settled),
                        dict(c.settled), iter(c.settled)):
                forged = replace(c, settled=bad)
                self.assertFalse(forged.verify())
                self.assertFalse(forged.verify())

    def test_reject_incomplete_cut_and_suboptimal_witness(self):
        g = SymbolicPathGraph(Lattice("L", ((1, 0), (0, 4))),
                              (("s", (0, 0)), ("a", (0, 1)), ("t", (2, 0))),
                              (("s", "a"), ("a", "t"), ("s", "t")))
        c = route(g, "s", "t", "euclidean").certificate
        self.assertTrue(c.verify())
        self.assertFalse(replace(c, settled=(("s", ("s",)),
                            ("t", ("s", "a", "t")))).verify())
        self.assertFalse(replace(c, settled=(("s", ("s",)),)).verify())
        with self.assertRaises(ValueError):
            route(g, "s", "t", "unknown")
        with self.assertRaises(ValueError):
            route(g, "s", "t", max_bits=True)


if __name__ == "__main__":
    unittest.main()
