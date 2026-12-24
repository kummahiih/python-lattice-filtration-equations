"""DSP II. Check both orientations, signed transfers and integral ports."""
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

from sympy import Matrix, diag, eye

from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.reflection_equations import (
    analysis_equation, certify_synthesis, peel, port_basis, synthesis_equation,
)


def response(ks):
    circuit = analysis_equation(ks)
    trace = circuit.run({"x": (1,) + (0,)*len(ks)})
    return tuple(trace[name] for name in circuit.outputs)


def transfer(circuit):
    unit = {name: tuple(int(i == j) for j in range(len(circuit.inputs)))
            for i, name in enumerate(circuit.inputs)}
    trace = circuit.run(unit)
    return tuple(trace[name] for name in circuit.outputs)


def fractional_group(matrix):
    """Enumerate the image modulo one by adjoining one input at a time."""
    zero = (0,)*matrix.rows
    group = {zero}
    for j in range(matrix.cols):
        column = matrix[:, j]
        cyclic = set()
        point = zero
        while point not in cyclic:
            cyclic.add(point)
            point = tuple((x+y) % 1 for x, y in zip(point, column))
        group = {tuple((x+y) % 1 for x, y in zip(a, b))
                 for a in group for b in cyclic}
    return group


class ReflectionEquationsTests(unittest.TestCase):
    def test_graph(self):
        analysis = analysis_equation([F(1, 2)])
        self.assertEqual(analysis.inputs, ("x",))
        self.assertEqual(analysis.outputs, ("f1", "g1"))
        self.assertEqual(analysis.edges, {
            ("x", "f0"), ("x", "g0"), ("g0", "d1"), ("f0", "f1"),
            ("f0", "b1"), ("b1", "g1"), ("d1", "g1"), ("d1", "a1"), ("a1", "f1")})
        open_stage = synthesis_equation([F(1, 2)])
        self.assertEqual(open_stage.inputs, ("f1", "d1"))
        self.assertEqual(open_stage.outputs, ("g1", "g0"))
        self.assertEqual(open_stage.edges, {
            ("f1", "f0"), ("d1", "a1"), ("a1", "f0"), ("f0", "g0"),
            ("f0", "b1"), ("b1", "g1"), ("d1", "g1")})
        closed = synthesis_equation([F(1, 2)], delayed=True)
        self.assertEqual(closed.edges, open_stage.edges | {("g0", "d1")})

    def test_polynomial_recovery_and_singular_controls(self):
        for ks in product((F(-2, 3), 0, F(1, 2)), repeat=3):
            f, g = response(ks)
            a, b, c = ks
            self.assertEqual(f, (1, a*(1+b) + b*c, b + a*c*(1+b), c))
            self.assertEqual(g, f[::-1])
            self.assertEqual(peel(iter(f)), ks)
        self.assertEqual(response(()), ((1,), (1,)))
        self.assertEqual(peel([1]), ())
        self.assertEqual(response([0, -1]), response([F(2, 3), -1]))
        self.assertNotEqual(response([F(1, 2), 0]), response([0, F(1, 2)]))
        for bad in ((), (2,), (1, 1), (1, 0, -1), (1, 2, F(1, 2))):
            with self.assertRaises(ValueError):
                peel(bad)

    def test_opposite_orientations_and_tail_energy(self):
        ks = (F(-1, 2), F(2, 3), F(1, 4))
        x = (1, -3, F(4, 3), 2, 0)
        initial = {"d1": 2, "d2": -3, "d3": F(1, 2)}
        analysis = analysis_equation(ks).run({"x": x}, initial)
        circuit = synthesis_equation(ks, delayed=True)
        reconstruction = circuit.run({"f3": analysis["f3"]}, initial)
        for channel in ("f", "g"):
            for m in range(4):
                name = f"{channel}{m}"
                self.assertEqual(analysis[name], reconstruction[name])
        self.assertEqual(reconstruction["g0"], x)
        self.assertNotEqual(circuit.run({"f3": analysis["f3"]})["g0"], x)
        weights = [prod(1-k*k for k in ks[i:]) for i in range(3)]
        old = sum(w*initial[f"d{i+1}"]**2 for i, w in enumerate(weights))
        new = sum(w*analysis[f"g{i}"][-1]**2 for i, w in enumerate(weights))
        self.assertEqual(old + sum(z*z for z in analysis["f3"]),
                         new + sum(z*z for z in analysis["g3"]))
        self.assertNotEqual(old, new)

    def test_orthogonality_and_signed_certificate(self):
        for ks in ((), (F(2, 3),), (F(1, 2), F(-1, 3), 0)):
            rows = transfer(synthesis_equation(ks))
            self.assertTrue(certify_synthesis(ks, rows))
            n = len(rows)
            direct, w = eye(n), [F(1)]
            for j, k in enumerate(reversed(ks)):
                stage = eye(n)
                stage[j:j+2, j:j+2] = Matrix([[k, 1-k*k], [1, -k]])
                direct = stage * direct
                w.append(w[-1]*(1-k*k))
            self.assertEqual(Matrix(rows), direct)
            self.assertEqual(direct.inv(), diag(*w).inv()*direct.T*diag(*w))
            # Flip one outgoing sign. The Gram still passes.
            flipped = (tuple(-x for x in rows[0]), *rows[1:])
            self.assertEqual(Matrix(flipped).T*diag(*w)*Matrix(flipped), diag(*w))
            self.assertFalse(certify_synthesis(ks, flipped))
            self.assertFalse(certify_synthesis(ks, rows[:-1]))
            self.assertFalse(certify_synthesis(ks, tuple(row[:-1] for row in rows)))
            self.assertFalse(certify_synthesis(ks, tuple(tuple(2*x for x in r) for r in rows)))

    def test_admissible_basis_and_fractional_group(self):
        for ks in ((), (F(2, 5),), (F(-1, 2), F(2, 3)), (0, -1, 2),
                   (F(1, 2), F(-2, 3), F(1, 2))):
            circuit = synthesis_equation(ks)
            matrix = Matrix(transfer(circuit))
            basis = Matrix(port_basis(iter(ks)))
            index = prod(k.denominator**2 for k in ks)
            self.assertEqual(basis.det(), index)
            self.assertEqual(len(fractional_group(matrix)), index)
            congruence = circuit.observe(1).integral_source()
            self.assertTrue(congruence.verify())
            self.assertEqual(congruence.index, index)
            self.assertTrue(all(x.is_Integer for x in matrix*basis.T))

    def test_same_denominators_and_first_canonical_plane(self):
        ks = (F(1, 2),)*2
        basis = Matrix(port_basis(ks))
        self.assertEqual(basis, Matrix([[1, 2, 0], [0, 4, -4], [0, 0, 4]]))
        matrix = Matrix(transfer(synthesis_equation(ks)))
        self.assertEqual(matrix*Matrix([2, 0, 0]), Matrix([1, 1, 2]))
        self.assertFalse(all(x.is_Integer for x in matrix*Matrix([1, 1, 2])))
        weights = diag(1, F(3, 4), F(9, 16))
        gram = basis*weights*basis.T
        self.assertEqual(gram, basis*matrix.T*weights*matrix*basis.T)
        flag = canonical_small_filtration(gram.tolist())
        self.assertEqual(flag.vertices, (0, 2, 3))
        self.assertEqual(flag.rank_minima, (1, 4, 12, 108))
        self.assertTrue(flag.verify())
        self.assertTrue(all((basis.T*Matrix(v))[2] == 0 for v in flag.stages[1].basis))
        for n in (5, 6):
            split = diag(Matrix([[2, 0], [1, 2]]), 4*eye(n-1))
            change = Matrix(port_basis(ks[:1]*n))*split.inv()
            self.assertTrue(all(z.is_Integer for z in change))
            self.assertEqual(abs(change.det()), 1)
            self.assertEqual((16*F(3, 4)**n)**2 < 12, n == 6)

    def test_exact_inputs(self):
        for k in (0.5, True, "1/2"):
            for method in (analysis_equation, synthesis_equation, port_basis, peel):
                with self.assertRaises(ValueError):
                    method([1, k])
            with self.assertRaises(ValueError):
                certify_synthesis([], [[k]])
        with self.assertRaises(ValueError):
            synthesis_equation([0], delayed=1)
        with self.assertRaises(ValueError):
            certify_synthesis([1], [[1, 0], [1, -1]])
