"""CCXV. Check the actual section lattices by minors and direct metric calculations."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import unittest

from sympy import Matrix

from lattice_filtration_equations import filtration_equations
from lattice_filtration_equations.dual_examples import rational_filtration, restricted_gram
from lattice_filtration_equations.full_sections import section_sum
from lattice_filtration_equations.transformations import LatticeMap, TransformationDiagram


SQUARE = ((1, 0), (0, 1))


def maximal_minors(rows, rank):
    a = Matrix(rows)
    return [abs(int(a.extract(i, j).det()))
            for i in combinations(range(a.rows), rank)
            for j in combinations(range(a.cols), rank)]


class FullSectionTests(unittest.TestCase):
    def check_inclusion(self, result, gram):
        for s in (result.left, result.right, result.meet, result.generated, result.join):
            self.assertEqual(len(s.basis), s.rank)
            self.assertTrue(all(type(x) is int for row in s.basis for x in row))
            if s.rank:
                b = Matrix(s.basis)
                self.assertEqual(Matrix(s.gram), b * Matrix(gram) * b.T)
                self.assertEqual(s.det_squared, Matrix(s.gram).det())
                expected = result.index if s is result.generated else 1
                self.assertEqual(gcd(*maximal_minors(s.basis, s.rank)), expected)
            else:
                self.assertEqual((s.basis, s.gram, s.det_squared), ((), (), 1))
        self.assertIs(type(result.index), int)
        self.assertIs(type(result.ratio), F)
        self.assertIs(type(result.contraction), F)
        edge = result.inclusion
        if result.join.rank == 0:
            self.assertIsNone(edge)
            return
        self.assertEqual((edge.source.gram, edge.target.gram),
                         (result.generated.gram, result.join.gram))
        self.assertTrue(edge.is_isometric_embedding)
        self.assertEqual(edge.is_isometric_isomorphism, result.index == 1)
        self.assertEqual(Matrix(edge.matrix).T * Matrix(result.join.basis),
                         Matrix(result.generated.basis))

    def test_primitive_plane_pairs(self):
        gram = ((F(2, 3), F(1, 5)), (F(1, 5), F(3, 2)))
        def pair(u, v):
            return sum(u[i]*gram[i][j]*v[j] for i, j in product(range(2), repeat=2))
        lines = [(a, b) for a, b in product(range(3), range(-2, 3))
                 if gcd(a, b) == 1 and (a or b > 0)]
        for u, v in product(lines, repeat=2):
            s = section_sum(gram, (u,), (v,))
            delta = u[0]*v[1] - u[1]*v[0]
            a, b, c = pair(u, u), pair(u, v), pair(v, v)
            self.assertEqual((s.left.det_squared, s.right.det_squared), (a, c))
            if delta:
                self.assertEqual((s.index, s.meet.rank, s.join.rank), (abs(delta), 0, 2))
                self.assertEqual(s.ratio, a*c / (gram[0][0]*gram[1][1] - gram[0][1]**2))
                self.assertEqual(s.contraction, 1 - b*b/(a*c))
            else:
                self.assertEqual((s.meet.rank, s.join.rank), (1, 1))
                self.assertEqual((s.index, s.ratio, s.contraction), (1, 1, 1))

    def test_overlapping_planes_no_three_input_rows_generate_the_sum(self):
        # Both pairs span their full planes. Every independent triple, however,
        # has index two or three in the generated sum, even for m = 1.
        for n, m in product((3, 4), (1, 2, 5)):
            gram = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
            rows = tuple((k, k*t, 1, k)[:n] for t in (0, m) for k in (2, 3))
            minors = maximal_minors(rows, 3)
            self.assertEqual(set(minors) - {0}, {2*m, 3*m})
            s = section_sum(gram, rows[:2], rows[2:])
            self.assertEqual(s.index, gcd(*minors))
            self.assertEqual((s.meet.rank, s.generated.rank, s.join.rank), (1, 3, 3))
            # The join has basis (1,0,0,1) truncated to n entries, e2, e3.
            d = n - 2
            self.assertEqual((s.meet.det_squared, s.generated.det_squared,
                              s.join.det_squared), (1, d*m*m, d))
            self.assertEqual((s.ratio, s.contraction), (d+m*m, F(m*m, d+m*m)))
            self.check_inclusion(s, gram)

    def test_two_independent_residues(self):
        gram = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
        for a, b in ((2, 2), (1, 4), (2, 3)):
            # The last two coordinates are multiples of a and b independently.
            s = section_sum(gram, gram[:2], ((1, 0, a, 0), (0, 1, 0, b)))
            self.assertEqual((s.meet.rank, s.join.rank, s.index), (0, 4, a*b))
            self.assertEqual(s.ratio, (1+a*a)*(1+b*b))
            self.check_inclusion(s, gram)

    def test_saturate_inputs_before_adding(self):
        a = ((0, 0), (6, 6), (-4, -4))
        b = ((3, -3), (3, -3))
        for left, right, rank, index in ((a, b, 2, 2), (a, (), 1, 1),
                                         ((), ((0, 0),), 0, 1), ((), (), 0, 1)):
            s = section_sum(SQUARE, left, right)
            self.assertEqual((s.join.rank, s.index, s.ratio), (rank, index, index**2))
            self.check_inclusion(s, SQUARE)

    def test_invalid_metric_or_coordinates(self):
        for gram in ((), ((1, 2),), ((1, 1), (0, 1)), ((1, 1), (1, 1)),
                     ((1, 2), (2, 1)), ((True, 0), (0, 1)), ((1.0, 0), (0, 1))):
            with self.assertRaises(ValueError):
                section_sum(gram, (), ())
        for row in ((), (1,), (1, 2, 3), (False, 1), (1, 0.0), (1, F(1, 2))):
            for left, right in (((row,), ()), ((), (row,))):
                with self.assertRaises(ValueError):
                    section_sum(SQUARE, left, right)


class SectionConsequences(unittest.TestCase):
    def test_equal_ratios_hide_different_indices(self):
        for gram, u, v, expected in (
            (SQUARE, (1, 0), (0, 1), (1, 1, 1)),
            (SQUARE, (1, 1), (1, -1), (2, 1, 4)),
            (((1, 0), (0, 3)), (0, 1), (1, 1), (1, F(1, 4), 4)),
            (SQUARE, (1, 0), (1, 2), (2, F(4, 5), 5)),
            (SQUARE, (2, -1), (1, 2), (5, 1, 25)),
        ):
            s = section_sum(gram, [u], [v])
            self.assertEqual((s.index, s.contraction, s.ratio), expected)
            with self.assertRaises(ValueError):
                s.diagram()

    def test_shared_axis_and_indices_of_split_blocks(self):
        z, u, v = (0, 0, 1), (1, 1, 0), (1, -1, 0)
        cube = ((1, 0, 0), (0, 1, 0), z)
        for x, y, m in ((cube[0], cube[1], 1), (u, v, 2)):
            s = section_sum(cube, [z, x], [z, y])
            self.assertEqual((s.meet.rank, s.index, s.contraction, s.ratio), (1, m, 1, m*m))
        gram = ((2, 2, 0), (2, 8, 8), (0, 8, 16))
        p, q = (0, 1, 0), (2, -1, 1)
        s = section_sum(gram, [z, p], [z, q])
        self.assertEqual((s.index, s.contraction, s.ratio), (2, 1, 4))
        self.assertEqual([x.det_squared for x in (s.left, s.right, s.meet, s.generated, s.join)],
                         [64, 64, 16, 256, 64])
        axes = (z, (0, 2, -1), (4, -2, 1))
        self.assertEqual(abs(Matrix(axes).det()), 8)
        self.assertEqual([section_sum(gram, [z], [a]).index for a in axes[1:]], [2, 2])

    def test_saturation_changes_the_flag_behind_the_same_chain(self):
        z, u, v = (0, 0, 1), (1, 1, 0), (1, -1, 0)
        gram = ((2, 0, 0), (0, 2, 0), (0, 0, 3))
        s = section_sum(gram, [z, u], [z, v])
        raw = rational_filtration(restricted_gram(gram, (z, u, v)))
        full = rational_filtration(s.join.gram)
        self.assertEqual(raw[-1].det_squared, s.generated.det_squared)
        self.assertEqual([[x.rank for x in stages] for stages in (raw, full)],
                         [[0, 1, 3], [0, 2, 3]])
        self.assertEqual(filtration_equations(raw).chain_edges,
                         filtration_equations(full).chain_edges)

        def square(d, top):
            return d.C("K") * d.C("A", "B") * d.C(top)

        d = s.diagram()
        for top in ("M", "J"):
            self.assertTrue(d.check_commutes(square(d, top)))
        self.assertTrue(d.prove_paths(("K", "A", "M", "J"), ("K", "B", "J")).verify(d))
        # Negation preserves every metric and the edge set, but breaks one path.
        maps = dict(d.maps)
        f = maps["K", "A"]
        maps["K", "A"] = LatticeMap(f.source, f.target,
                                    tuple(tuple(-x for x in row) for row in f.matrix))
        bad = TransformationDiagram(maps.values())
        self.assertEqual(bad.maps.keys(), d.maps.keys())
        self.assertTrue(all(g.is_isometric_embedding for g in bad.maps.values()))
        self.assertFalse(bad.check_commutes(square(bad, "J")))

    def test_equal_deficits_at_every_index(self):
        for m in range(1, 9):
            axes = tuple(tuple(int(i == j) for j in range(m)) for i in range(m))
            differences = [row[:-1] + (-1,) for row in axes[:-1]]
            s = section_sum(axes, [(1,)*m], differences)
            self.assertEqual((s.index, s.contraction, s.ratio), (m, 1, m*m))
            self.assertEqual((s.left.det_squared, s.right.det_squared), (m, m))
            self.assertEqual((s.meet.det_squared, s.join.det_squared), (1, 1))


if __name__ == "__main__":
    unittest.main()
