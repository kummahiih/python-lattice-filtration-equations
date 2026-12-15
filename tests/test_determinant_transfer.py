from dataclasses import replace
from fractions import Fraction as F
from random import Random
import unittest

from sympy import Matrix

from lattice_filtration_equations.chain_gauge import KernelPath
from lattice_filtration_equations.chain_volumes import MetricPath, chain_volume, two_point
from lattice_filtration_equations.determinant_transfer import (
    Comparison, Single, example, ratio_heights, trace_data, transfer,
)
from lattice_filtration_equations.transformations import Lattice, identity_matrix
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


I = identity_matrix(2)


def square_path(*matrices):
    point = MeasuredSet("plane", ("x", "y"), (1, 1))
    steps = tuple(WeightedKernel(point, point, matrix) for matrix in matrices)
    return MetricPath(KernelPath(1, steps), (Lattice("plane", I),)*(len(steps)+1))


class TraceTests(unittest.TestCase):
    def test_trace_alone_and_zero_eigenvalue(self):
        a = trace_data(((1, 0), (0, 3)))
        b = trace_data(((2, 0), (0, 2)))
        self.assertEqual(a.traces[0], b.traces[0])
        self.assertEqual((a.traces[1], b.traces[1]), (10, 8))
        self.assertEqual((a.det, b.det), (3, 4))
        self.assertEqual(trace_data(((0,),)).multiplicity(0), 1)
        self.assertEqual(trace_data(((0, 1), (0, 0))).multiplicity(0), 2)
        self.assertEqual(b.multiplicity(1), 0)

    def test_same_spectrum_allows_different_eigenspaces(self):
        jordan = ((2, 1), (0, 2))
        diagonal = ((2, 0), (0, 2))
        record = trace_data(jordan)
        self.assertEqual(record, trace_data(diagonal))
        self.assertEqual(record.multiplicity(2), 2)
        self.assertEqual(len((Matrix(jordan)-2*Matrix.eye(2)).nullspace()), 1)
        self.assertEqual(len((Matrix(diagonal)-2*Matrix.eye(2)).nullspace()), 2)

    def test_same_set_of_eigenvalues_different_multiplicities(self):
        r = trace_data(((1, 0, 0), (0, 1, 0), (0, 0, 4)))
        s = trace_data(((1, 0, 0), (0, 4, 0), (0, 0, 4)))
        self.assertEqual((r.multiplicity(4), s.multiplicity(4)), (1, 2))
        self.assertEqual((r.det, s.det), (4, 16))

    def test_invalid_inputs(self):
        for matrix in [(), ((1,), (2,)), ((True,),), ((1.5,),)]:
            with self.assertRaises(ValueError):
                trace_data(matrix)
        with self.assertRaises(ValueError):
            trace_data(I).multiplicity(1.0)

    def test_random_charpoly_and_trace_reference(self):
        rng = Random(170)
        for d in range(1, 6):
            for _ in range(12):
                a = tuple(tuple(F(rng.randint(-6, 6), rng.randint(1, 5))
                                for _ in range(d)) for _ in range(d))
                m = Matrix(a)
                result = trace_data(a)
                self.assertEqual(result.coefficients, tuple(m.charpoly().all_coeffs()))
                self.assertEqual(result.traces, tuple((m**i).trace() for i in range(1, d+1)))
                self.assertEqual(result.det, m.det())


class TransferTests(unittest.TestCase):
    def test_dimension_power_and_ambient_counterexample(self):
        data = example(scale=2)
        result = transfer(data)
        self.assertEqual(result.single_volumes, (4, 9))
        self.assertEqual((result.scalar_ratio, result.predicted, result.volume_squared),
                         (4, 576, 576))
        r = chain_volume(data.chain)
        self.assertEqual(r.restricted, (4, 144))
        self.assertEqual(r.ambient, (4, 64*9*49))
        self.assertEqual(transfer(example()).volume_squared, 36)
        self.assertTrue(result.verifies(data))

    def test_two_independent_copies_and_vector_scaling(self):
        a = ((2, 0), (0, 3))
        two = Matrix.diag(Matrix(a), Matrix(a))
        self.assertEqual((two.T*two).det(), 36**2)
        self.assertEqual(chain_volume(square_path(((4, 0), (0, 6)))).volume_squared, 36*2**4)
        self.assertNotEqual(36**2, 36*2**4)

    def test_reallocating_common_scalar(self):
        data = example(scale=2)
        a, b = data.singles
        adjusted = replace(a, scalar=2, transported=((2, 0), (0, F(1, 2))))
        result = transfer(replace(data, scalar=8, singles=(adjusted, b)))
        self.assertEqual(result.scalar_ratio, 4)
        self.assertEqual(result.predicted, 576)

    def test_determinants_alone_do_not_certify_the_product(self):
        data = example()
        a, b = data.singles
        swapped = replace(a, transported=((1, 0), (0, 4)))
        with self.assertRaisesRegex(ValueError, "Ordered"):
            transfer(replace(data, singles=(swapped, b)))
        wrong_trace = replace(a, transported=((2, 0), (0, 2)))
        with self.assertRaisesRegex(ValueError, "Traces"):
            transfer(replace(data, singles=(wrong_trace, b)))
        with self.assertRaisesRegex(ValueError, "Ordered"):
            transfer(replace(data, scalar=F(1, 2)))

    def test_order_is_checked_for_noncommuting_operators(self):
        a = ((1, 1), (1, 2))
        b = ((4, 0), (0, 1))
        u = ((1, 1), (0, 1))
        v = ((2, 0), (0, 1))
        first = Single(square_path(u), 1, a)
        middle = Single(square_path(v), 1, b)
        data = Comparison(square_path(a, v, I), 1, (first, middle, first))
        self.assertEqual(transfer(data).volume_squared, 4)
        with self.assertRaisesRegex(ValueError, "Ordered"):
            transfer(replace(data, singles=(middle, first, first)))

    def test_wrong_length_dimension_and_singular(self):
        data = example()
        a, b = data.singles
        for bad in (0, True, 2.0, -1):
            with self.assertRaises(ValueError):
                replace(data, scalar=bad)
            with self.assertRaises(ValueError):
                replace(a, scalar=bad)
        with self.assertRaises(ValueError):
            replace(data, singles=(a,))
        with self.assertRaises(ValueError):
            replace(a, data=data.chain)
        line = replace(a.data, frame=((1,), (0,)))
        with self.assertRaises(ValueError):
            replace(data, singles=(Single(line, 1, ((1,),)), b))
        bad_single = replace(a, data=square_path(((0, 0), (0, 1))))
        with self.assertRaisesRegex(ValueError, "Single map"):
            transfer(replace(data, singles=(bad_single, b)))
        with self.assertRaisesRegex(ValueError, "Chain must"):
            transfer(replace(data, chain=two_point()))

    def test_ratios_use_a_common_selection_and_inverse_orientation(self):
        choices = ((2, example(u=F(1, 2), scale=2)), (3, example(v=3, scale=F(1, 3))))
        reference = example()
        result = ratio_heights(reference, choices)
        self.assertEqual(result.chain.orders, ((2, -2), (3, 2)))
        self.assertEqual(tuple(h.minimum for h in result.singles), (F(1, 4), 9))
        self.assertEqual(result.scalar.minimum, F(4, 9))
        self.assertEqual((result.separate_unit_cost, result.chain.cost(1), result.factored),
                         (144, 4, F(4, 9)))
        self.assertEqual(ratio_heights(reference, ()).factored, 1)
        self.assertTrue(result.verifies(reference, choices))
        self.assertFalse(replace(result, dimension=2.0).verifies(reference, choices))
        for bad in (choices*2, ((6, reference),), ((2, Comparison(square_path(I), 1,
                                                (Single(square_path(I), 1, I),))),)):
            with self.assertRaises(ValueError):
                ratio_heights(reference, bad)

    def test_replay_rejects_tampering(self):
        data = example()
        r = transfer(data)
        self.assertFalse(replace(r, scalar_ratio=True).verifies(data))
        self.assertFalse(replace(r, matched=r.matched[::-1]).verifies(data))
        self.assertFalse(r.verifies(example(v=5)))

    def test_signed_ratio_against_closed_form(self):
        rng = Random(1700)
        base = example()
        for _ in range(24):
            u, v, s = (F(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(3))
            data = example(u, v, s)
            self.assertEqual(transfer(data).volume_squared, 36 * s**4 * u**2 * v**2)
            result = ratio_heights(base, ((p, data) for p in (2, 3, 5, 7)))
            self.assertEqual(result.chain.minimum, s**4 * u**2 * v**2)


if __name__ == "__main__":
    unittest.main()
