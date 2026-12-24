"""Independent residue, minor and transport checks for CCXVII."""
import unittest
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

from sympy import Matrix, diag, eye

from lattice_filtration_equations.shifted_sections import adapted_smith


def rows(matrix):
    return tuple(tuple(F(int(x.p), int(x.q)) for x in row) for row in matrix.tolist())


I = rows(eye(2))
G = ((2, 1), (1, 5))
R = (0, 1, 2)


def residue_image(matrix, modulus):
    # The exact subgroup generated in the full coordinate box mod m.
    a = matrix.tolist()
    return {tuple(int(sum(x*y for x, y in zip(row, v))) % modulus for row in a)
            for v in product(range(modulus), repeat=len(a))}


def minor_lengths(matrix, p):
    # No Smith decomposition. Take the gcd of *all* minors at each rank.
    totals = [0]
    for r in range(1, matrix.rows + 1):
        subsets = list(combinations(range(matrix.rows), r))
        d = gcd(*(int(matrix.extract(i, j).det()) for i, j in product(subsets, repeat=2)))
        assert d
        v = 0
        while d % p == 0:
            v += 1
            d //= p
        totals.append(v)
    return tuple(b-a for a, b in zip(totals, totals[1:]))


class ShiftedSectionsTests(unittest.TestCase):
    def check_frame(self, a, left, right):
        """Use the original inputs, including their arbitrary column changes."""
        p = a.comparison.prime
        local = [F(p)**x for g in a.grades for x in g]
        for frame, scales, integral in ((a.integral_frame, a.factors, True),
                                        (a.local_frame, local, False)):
            if frame is None:
                continue
            b = Matrix(frame)
            for s in a.comparison.ranks[1:-1]:
                self.assertTrue(b[s:, :s].is_zero_matrix)
            for original, new in ((left, b), (right, b * diag(*scales))):
                m = Matrix(original).inv() * new
                for direction in (m, m.inv()):
                    self.assertTrue(all(x.is_Integer if integral else x.q % p for x in direction))

    def test_binary_hermite_boxes(self):
        # Every upper column HNF with diagonal powers through p^2,
        # followed by a common shift of the right basis to allow negative jumps.
        for p, a, b in product((2, 3), range(3), range(3)):
            for shear in range(p**a):
                h = Matrix([[p**a, shear], [0, p**b]])
                right = rows(h/p)
                result = adapted_smith(G, I, right, p, R)
                self.assertEqual(result.exponents, tuple(x-1 for x in minor_lengths(h, p)))
                self.assertEqual(result.grades, ((a-1,), (b-1,)))
                possible = shear % p**min(a, b) == 0
                self.assertEqual(result.integral_frame is not None, possible)
                self.assertEqual(result.local_frame is not None, possible)
                self.check_frame(result, I, right)
                # The profile is a count of cosets of Z^2, independently by residues.
                area = 0
                for t in range(-1, a+b):
                    m = p**(1+t)
                    # Explicit enumeration only through the second power.
                    if t <= 1:
                        image = residue_image(h, m)
                        section = {x for x, y in image if not y}
                        generated = {p**a * j % m for j in range(m)}
                        self.assertTrue(generated <= section)
                        self.assertEqual(len(section), len(generated)*p**result.defects(t)[1])
                        self.assertEqual(len(image), p**sum(max(0, t-x) for x in result.exponents))
                    area += sum(result.defects(t))
                self.assertEqual(2*area, result.square_gap)

    def test_ternary_adjacent_vs_global(self):
        g = rows(diag(1, 4, 16))
        for x, y, z in product(range(2), repeat=3):
            h = Matrix([[2, x, y], [0, 2, z], [0, 0, 2]])
            a = adapted_smith(g, rows(eye(3)), rows(h), 2, (0, 1, 2, 3))
            self.assertEqual(a.exponents, minor_lengths(h, 2))
            self.assertEqual(a.square_gap, 2*sum(sum(a.defects(t)) for t in (1, 2)))
            self.assertEqual(a.integral_frame is not None, x == y == z == 0)
            for t in (1, 2):
                previous = {()}
                for i, value in enumerate(a.defects(t), 1):
                    current = residue_image(h[:i, :i], 2**t)
                    section = {v[:-1] for v in current if v[-1] == 0}
                    self.assertTrue(previous <= section)
                    self.assertEqual(len(section), len(previous)*2**value)
                    previous = current
        h = Matrix([[2, 0, 1], [0, 2, 0], [0, 0, 2]])
        a = adapted_smith(g, rows(eye(3)), rows(h), 2, (0, 1, 2, 3))
        self.assertEqual(a.defects(1), (0, 0, 1))
        self.assertTrue(all(f.canonical for f in a.comparison.inherited_flags()))
        shifted = adapted_smith(g, rows(eye(3)), rows(h/2), 2, (0, 1, 2, 3))
        self.assertEqual(shifted.comparison.sum_defects, (1, 2, 2, 1))
        self.assertEqual(shifted.defects(0), a.defects(1))
        # Coarsening can eliminate the obstruction within a grade.
        self.assertIsNotNone(adapted_smith(g, rows(eye(3)), rows(h), 2, (0, 3)).integral_frame)

    def test_two_nondiagonal_blocks_and_rational_charts(self):
        base = Matrix([[1, 2, 1, 1], [0, 1, 0, 2], [0, 0, 1, 1], [0, 0, 0, 1]])
        left = base * eye(4)[:, [1, 2, 3, 0]]
        right = base * diag(4, 1, 2, F(1, 2)) * eye(4)[:, [2, 0, 3, 1]]
        # Mix within and across blocks, preserving the rational 2-plane.
        t = Matrix([[2, 1, 0, 1], [1, 1, 2, 0], [0, 0, 3, 1], [0, 0, 1, -2]])
        for chart in (eye(4), t):
            l, m = rows(chart.inv()*left), rows(chart.inv()*right)
            a = adapted_smith(rows(chart.T*chart), l, m, 2, (0, 2, 4))
            self.assertEqual(a.exponents, (-1, 0, 1, 2))
            self.assertEqual(a.grades, ((0, 2), (-1, 1)))
            self.assertIsNotNone(a.integral_frame)
            self.check_frame(a, l, m)
            self.assertEqual(a.degree_bounds(2), (-3, 1))
            self.assertEqual(a.comparison.right_quotients, (16, 1))
            with self.assertRaises(ValueError):
                a.diagram()
        # A shear joining the two rank-two blocks cannot be absorbed.
        h = 2*eye(4)
        h[1, 2] = 1
        a = adapted_smith(rows(eye(4)), rows(eye(4)), rows(h), 2, (0, 2, 4))
        self.assertEqual(a.defects(1), (0, 1))
        self.assertIsNone(a.local_frame)

    def test_local_and_integral(self):
        for right in (((6, 2), (0, 6)), ((1, F(1, 3)), (0, 1))):
            a = adapted_smith(G, I, right, 2, R)
            self.assertIsNotNone(a.local_frame)
            self.assertIsNone(a.integral_frame)
            self.assertFalse(a.comparison.one_prime)
            self.check_frame(a, I, right)
            self.assertIsNone(adapted_smith(G, I, right, 3, R).local_frame)
            with self.assertRaises(ValueError):
                a.diagram()
        # Neither diagonal entry divides 1, but their gcd does.
        right = ((2, 1), (0, 3))
        a = adapted_smith(G, I, right, 2, R)
        self.assertEqual(a.factors, (2, 3))
        self.assertIsNotNone(a.integral_frame)
        self.check_frame(a, I, right)
        d, term = a.diagram()
        self.assertTrue(d.check_term(term) and d.check_commutes(term))
        self.assertTrue(d.prove_paths(("A", "B", "L"), ("A", "M", "L")).verify(d))
        self.assertEqual(d.maps["A", "B"].matrix, rows(diag(2, 3)))

    def test_section_endpoints_and_validation(self):
        # Primitive directions for M generated by (1,0) and (0,8).
        attained = set()
        for m in range(9):
            chart = Matrix([[1, 0], [m, 1]])
            a = adapted_smith(rows(chart.T*chart), rows(chart.inv()),
                              rows(chart.inv()*diag(1, 8)), 2, R)
            self.assertEqual(a.degree_bounds(0), (0, 0))
            self.assertEqual(a.degree_bounds(1), (-3, 0))
            self.assertEqual(a.degree_bounds(2), (-3, -3))
            jump = a.comparison.graded[0]
            self.assertEqual(2**(-jump), 8//gcd(m, 8))
            attained.add(jump)
            self.assertEqual(a.local_frame is not None, jump in (-3, 0))
        self.assertEqual(attained, {-3, -2, -1, 0})
        for bad in (1.0, False, "1", -1, 3):
            with self.assertRaises(ValueError):
                a.degree_bounds(bad)
        for bad in (1.0, False, "0"):
            with self.assertRaises(ValueError):
                a.defects(bad)
        with self.assertRaises(ValueError):
            adapted_smith(G, I, ((1, "x"), (0, 2)), 2, R)

    def test_primary_glue_recovers_each_adjacent_defect(self):
        # Reconstruct the quotient via two separate CCXVI enlargements.
        # The unshifted global sum includes both 2- and 3-primary classes.
        from lattice_filtration_equations.local_degrees import compare_local
        right = Matrix([[1, F(1, 2), 0], [0, 1, F(1, 3)], [0, 0, 1]])
        for p in (2, 3):
            a = adapted_smith(rows(eye(3)), rows(eye(3)), rows(right), p, (0, 1, 2, 3))
            self.assertEqual(a.defects(0), (0, 1, 0) if p == 2 else (0, 0, 1))
            for t in (-1, 0, 1):
                previous_order = 1
                for i, length in enumerate(a.defects(t), 1):
                    identity = rows(eye(i))
                    ranks = tuple(range(i+1))
                    shifted = rows(F(p)**(-t)*right[:i, :i])
                    joined = compare_local(identity, identity, shifted, p, ranks).union_sum
                    extension = compare_local(identity, identity, joined, p, ranks)
                    orders = extension.primary_stage_orders()[1]
                    self.assertEqual(orders[-2], previous_order*p**length)
                    previous_order = orders[-1]
