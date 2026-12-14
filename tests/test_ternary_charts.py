from itertools import permutations, product
from math import prod
import unittest

from sympy import Matrix

from lattice_filtration_equations.ternary_charts import (
    all_charts, chart, chart_level, exact_cover,
)
from lattice_filtration_equations.ternary_fourier import (
    POINTS, left_plane, plane_keys, probe_matrices, right_plane,
)


def rank_mod_three(rows):
    # Independent sparse elimination, without the implementation's finite-field RREF.
    basis = {}
    for row in rows:
        v = {i: x % 3 for i, x in row.items() if x % 3}
        while v:
            lead = min(v)
            if lead not in basis:
                basis[lead] = {i: x*v[lead] % 3 for i, x in v.items()}
                break
            c = v[lead]
            for i, x in basis[lead].items():
                a = (v.get(i, 0) - c*x) % 3
                if a:
                    v[i] = a
                else:
                    v.pop(i, None)
    return len(basis)


def restrictions():
    indices = {k: i for i, k in enumerate(plane_keys())}
    return tuple(tuple((s, indices[k]) for s, k in ch.points) for ch in all_charts())


def direct_rows(probes):
    for frame in restrictions():
        for row in probes:
            yield {k: s*a for (s, k), a in zip(frame, row)}


def check_columns(level, probes, modulus):
    # Project the actual columns to each chart and test every point datum.
    seen = set()
    for frame in restrictions():
        for column in level.columns:
            v = tuple(s*column[k] % modulus for s, k in frame)
            if v in seen:
                continue
            seen.add(v)
            if any(sum(a*b for a, b in zip(row, v)) % modulus for row in probes):
                return False
    return True


class TernaryChartTests(unittest.TestCase):
    def test_flag_enumeration_and_cover_by_incidence(self):
        # Reconstruct a plane by the set of its nine vectors.
        vectors = tuple(product(range(3), repeat=4))
        spaces = {}
        for u, v in product(vectors, repeat=2):
            sign, k = right_plane(zip(u, v))
            if sign and k not in spaces:
                spaces[k] = {tuple((a*x+b*y) % 3 for x, y in zip(u, v))
                             for a, b in POINTS}
        self.assertEqual(len(spaces), 130)
        supports = set()
        for ch in all_charts():
            a, b, c, _ = zip(*ch.matrix)
            hyperplane = {tuple((i*x+j*y+k*z) % 3 for x, y, z in zip(a, b, c))
                          for i, j, k in product(range(3), repeat=3)}
            support = frozenset(k for k, plane in spaces.items()
                                if plane <= hyperplane and a not in plane)
            self.assertEqual(len(support), 9)
            self.assertEqual(support, {key for _, key in ch.points})
            supports.add(support)
        self.assertEqual(len(supports), 520)
        cover = exact_cover()
        self.assertEqual(len(cover), 18)
        self.assertEqual({k for ch in cover for _, k in ch.points}, set(spaces))
        for omitted in cover:
            self.assertLess(len({k for ch in cover if ch != omitted for _, k in ch.points}), 130)

    def test_coordinate_permutations_and_twist(self):
        identity = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
        permutations_only = tuple(chart(g) for g in permutations(identity))
        self.assertEqual(len({k for ch in permutations_only for _, k in ch.points}), 46)
        self.assertEqual({ch.twist for ch in permutations_only}, {-1, 1})
        for ch in (*permutations_only, *exact_cover()):
            inverse = Matrix(ch.matrix).inv_mod(3)
            for (i, j), (s, key) in zip(POINTS, ch.points):
                x = Matrix([[1, -i, -j, 0], [0, 0, 0, 1]])*inverse
                sign, k = left_plane(tuple(tuple(int(z) % 3 for z in row)
                                          for row in x.tolist()))
                self.assertEqual((ch.twist*sign, k), (s, key))
        # One odd change really reverses a nonzero signed value.
        self.assertEqual(chart((identity[1], identity[0], *identity[2:])).twist, -1)

    def test_ranks_from_all_fourier_rows(self):
        compact, raw = probe_matrices()
        self.assertEqual(rank_mod_three(direct_rows(compact)), 124)
        self.assertEqual(rank_mod_three(direct_rows(raw)), 0)
        reduced = tuple(tuple(x//3 for x in row) for row in raw)
        self.assertEqual(rank_mod_three(direct_rows(reduced)), 65)
        # Exact covering is weaker than generating all modular tests.
        self.assertLess(3*len(exact_cover()), 124)

    def test_explicit_generators_and_all_chart_congruences(self):
        compact, raw = probe_matrices()
        for is_raw, probes, levels in (
                (False, compact, ((3, 124), (9, 254), (27, 384))),
                (True, raw, ((3, 0), (9, 65), (27, 189), (81, 319)))):
            for m, exponent in levels:
                level = chart_level(m, expanded=is_raw)
                self.assertEqual(level.index, 3**exponent)
                self.assertEqual(len(level.columns), 130)
                # Directed off-diagonal entries go from the six axes to free
                # or pivot coordinates, or from free to pivot. Check acyclicity.
                edges = {i: {j for j, x in enumerate(col) if i != j and x}
                         for i, col in enumerate(level.columns)}
                for _ in range(3):
                    sinks = {i for i, targets in edges.items() if not targets}
                    edges = {i: targets - sinks for i, targets in edges.items() if targets}
                self.assertFalse(edges)
                self.assertEqual(prod(col[i] for i, col in enumerate(level.columns)),
                                 level.index)
                self.assertTrue(check_columns(level, probes, m))
            self.assertEqual(chart_level(5, expanded=is_raw).index, 5**130)
            self.assertEqual(chart_level(45, expanded=is_raw).columns,
                             tuple(tuple(5*x for x in col)
                                   for col in chart_level(9, expanded=is_raw).columns))

    def test_six_obstructions_and_their_lifts(self):
        plucker = {tuple((0, 1, -1)[x] for x in col) for col in zip(*plane_keys())}
        self.assertEqual(len(plucker), 6)
        for level in (chart_level(3), chart_level(27, expanded=True)):
            self.assertEqual({v for v in level.columns if any(x % 3 for x in v)}, plucker)
        self.assertTrue(all(sum(bool(x) for x in v) == 81 for v in plucker))
        self.assertTrue(all(x % 3 == 0 for col in chart_level(9).columns for x in col))

    def test_invalid_inputs(self):
        for bad in ((), ((0, 0, 0, 0),)*4, ((1, 0),)*4,
                    ((0, 0, 0, True),)*4, ((0, 3, 0, 1),)*4):
            with self.assertRaises(ValueError):
                chart(bad)
        for bad in (1, -1, 0, 3.0, False):
            with self.assertRaises(ValueError):
                chart_level(bad)
        with self.assertRaises(ValueError):
            chart_level(3, expanded=1)


if __name__ == "__main__":
    unittest.main()
