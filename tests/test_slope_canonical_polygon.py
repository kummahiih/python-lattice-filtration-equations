import unittest
from fractions import Fraction as F
from itertools import combinations_with_replacement

from lattice_filtration_equations.slope_canonical_polygon import polygon_slice


class CanonicalPolygonTests(unittest.TestCase):
    def test_collinear_tie_and_dual_endpoint(self):
        p = polygon_slice((0, -2, -2), (-2, -1, 0, 1))
        self.assertEqual(p.polygon, (0, 0, -2, -4))
        self.assertEqual(p.vertices, (0, 1, 3))
        self.assertEqual(p.support_ranks, ((1, 2, 3), (1,), (0, 1), (0,)))
        self.assertEqual(p.dual_closed[0], (0, 1))
        self.assertEqual(p.dual_strict[0], ())

    def test_dual_relations_against_direct_prefix(self):
        ts = (-3, -2, F(-1, 2), 0, F(1, 2), 1, 3)
        for xs in combinations_with_replacement((-2, -1, 0, 1), 4):
            p = polygon_slice(xs[::-1], ts)
            ds = tuple(-s for s in xs)
            d = polygon_slice(ds, tuple(-t for t in ts))
            self.assertEqual(d.polygon, tuple(p.polygon[4-k]-p.polygon[-1] for k in range(5)))
            self.assertEqual(p.dual_closed, tuple(tuple(i for i, s in enumerate(ds) if s >= -t) for t in ts))
            self.assertEqual(p.dual_strict, tuple(tuple(i for i, s in enumerate(ds) if s > -t) for t in ts))

    def test_domain_and_empty_queries(self):
        for slopes in ((), (1, 2), (1.0,)):
            with self.assertRaises(ValueError):
                polygon_slice(slopes, (0,))
        self.assertEqual(polygon_slice((1,), ()).vertices, (0, 1))
