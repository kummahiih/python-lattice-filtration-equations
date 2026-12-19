"""Independent lattice, metric and labeled-edge checks for the 604-point sets."""
import unittest
from fractions import Fraction
from itertools import combinations

from sympy import Matrix, Rational, diag, eye, ones
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations import contact_graphs as cg


def parity_basis(n, d):
    """Column Hermite basis for even sum on the first d coordinates."""
    basis = eye(n)
    basis[0, 0] = 2
    for j in range(1, d):
        basis[0, j] = 1
    return basis


class ContactGraphsTests(unittest.TestCase):
    def test_difference_lattices_and_trace_profiles(self):
        for case in (1, 2, 3):
            with self.subTest(case=case):
                rows = cg.lifted_rows(case)
                n, d = (14, 11) if case == 1 else (12, 12)
                self.assertEqual(len(rows), 604)
                self.assertEqual(cg.check_generation(rows, case), n)
                # Integer HNF independently checks the parity and doubling proof.
                data = Matrix(sorted(rows))
                differences = data[1:, :] - ones(603, 1) * data[0, :]
                parent = hermite_normal_form(differences.T)
                self.assertEqual(parent, parity_basis(n, d))
                metric = diag(*([1] * d + [2] * (n - d)))
                gram = parent.T * metric * parent
                ranks = (0, 11, 14) if case == 1 else (0, 12)
                profile = cg.canonical_profile(case)
                basis = Matrix(profile.basis)
                self.assertEqual(hermite_normal_form(basis.T), parent)
                self.assertEqual(Matrix(profile.parent.gram), basis * metric * basis.T)
                self.assertEqual(profile.ranks, ranks)
                self.assertEqual(profile.squared_covolumes,
                                 tuple(gram[:r, :r].det() for r in ranks))

    def test_generation_requires_more_than_parity(self):
        rows = cg.lifted_rows(2)
        # Scaling by three preserves binary rank but loses integral generation.
        with self.assertRaises(ValueError):
            cg.check_generation(frozenset(tuple(3*t for t in x) for x in rows), 2)

    def test_all_labeled_edges_in_parent_coordinates(self):
        for case, contacts, antipodes in ((1, 19704, 302), (2, 22904, 302), (3, 22840, 238)):
            with self.subTest(case=case):
                graph = cg.contact_graph(case)
                rows = tuple(sorted(cg.lifted_rows(case)))
                self.assertEqual(graph.vertices, rows)
                self.assertEqual((len(graph.edges), graph.antipodes), (contacts, antipodes))
                # Use integer products of the lifts, independently of P,Q and conjugation.
                expected = set()
                threshold = 2 if case == 1 else 6
                for i, j in combinations(range(len(rows)), 2):
                    x, y = rows[i], rows[j]
                    value = sum(a*b for a, b in zip(x, y))
                    if case == 1:
                        value += sum(a*b for a, b in zip(x[11:], y[11:]))
                    else:
                        # Three times the inner product at s = 4/3.
                        value = 3*value + 2*((x[6]+x[8])*y[11] + (y[6]+y[8])*x[11])
                    if value > threshold:
                        self.fail(f"Overlap in case {case} at labels {i}, {j}")
                    if value == threshold:
                        expected.add((i, j))
                self.assertEqual(graph.edges, expected)
                if case != 1:
                    changed = cg.contact_graph(case, Fraction(4, 3))
                    self.assertEqual(changed.vertices, rows)
                    self.assertEqual(changed.edges, graph.edges)
        self.assertEqual(cg.explain_gap(), (19096, 864, 64))

    def test_deformed_plane_and_quotient(self):
        # Build a basis of D12 adapted to the sum-zero plane, using the
        # orthogonal representative (1,1,-1) for the quotient sum coordinate.
        e = eye(12)
        metric = eye(12)
        for i in (6, 8):
            metric[i, 11] = metric[11, i] = Rational(2, 3)
        u, v = e[:, 6] - e[:, 11], e[:, 8] - e[:, 11]
        h = e[:, 6] + e[:, 8] - e[:, 11]
        complement = e[:, [0, 1, 2, 3, 4, 5, 7, 9, 10]].row_join(h)
        d10 = parity_basis(10, 10)
        basis = Matrix.hstack(u, v, complement * d10)
        self.assertEqual(hermite_normal_form(basis), parity_basis(12, 12))
        gram = basis.T * metric * basis
        plane = Matrix([[2, -1], [-1, 2]]) / 3
        quotient = d10.T * diag(eye(9), Rational(1, 3)) * d10
        self.assertEqual(gram, diag(plane, quotient))
        self.assertLess(plane.det()**10, quotient.det()**2)
        self.assertLess(((u+v).T * metric * (u+v))[0]**12, gram.det())
        for case in (2, 3):
            profile = cg.canonical_profile(case, Fraction(4, 3))
            self.assertEqual(profile.ranks, (0, 2, 12))
            self.assertEqual(profile.squared_covolumes, (1, plane.det(), gram.det()))
            self.assertEqual(profile.stages[-1].quotient_det_squared, quotient.det())
            actual = Matrix(profile.stages[1].basis) * Matrix(profile.basis)
            self.assertEqual(hermite_normal_form(actual.T), hermite_normal_form(basis[:, :2]))

    def test_conjugate_can_break_a_trace_contact(self):
        # Norm-four points with product 2 - sqrt(2), conjugate 2 + sqrt(2).
        x = ((12,) + (0,)*10, (0,)*11)
        y = ((6, 6, 6) + (0,)*8, (-3, 3) + (0,)*9)
        self.assertEqual(cg.gram(y, y), (144, 0))
        self.assertEqual(cg.gram(x, y), (72, -36))
        self.assertFalse(cg.both_embeddings(*cg.gram(x, y)))
        self.assertFalse(cg.both_embeddings(73, 0))
        self.assertTrue(cg.both_embeddings(72, 0))
        with self.assertRaises(TypeError):
            cg.both_embeddings(72.0, 0)

    def test_scope_and_exact_inputs(self):
        for f in (cg.contact_graph, cg.canonical_profile):
            with self.assertRaises(TypeError):
                f(True)
            with self.assertRaises(ValueError):
                f(4)
            for s in (False, 0.0, "4/3"):
                with self.assertRaises(TypeError):
                    f(2, s)
            for s in (Fraction(-3, 2), 2):
                with self.assertRaises(ValueError):
                    f(2, s)
        for case, s in ((1, Fraction(4, 3)), (3, 1)):
            with self.assertRaises(ValueError):
                cg.canonical_profile(case, s)
