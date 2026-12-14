from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from lattice_filtration_equations.weighted_kernels import (
    MeasuredSet, WeightedKernel, orbit_example,
)


class WeightedKernelTests(unittest.TestCase):
    def test_comparison_on_every_source_basis_function(self):
        average, integrate, direct = orbit_example()
        composite = average.then(integrate)
        for i in range(3):
            f = tuple(int(j == i) for j in range(3))
            self.assertEqual(integrate.apply(average.apply(f)), direct.apply(f))
            self.assertEqual(composite.apply(f), (F(1, 2),))
        self.assertTrue(composite.agreement(direct).verify())
        self.assertEqual(composite.agreement(direct).rank, 3)
        f = (4, -3, 10)
        self.assertEqual(composite.apply(f), (F(sum(f), 2),))

    def test_denominator_witness_and_integral_source(self):
        _, _, direct = orbit_example()
        witness = direct.cleared()
        self.assertTrue(witness.verifies(direct))
        for bad in (replace(witness, denominator=True), replace(witness, denominator=-2),
                    replace(witness, numerator=((1, 1, 2),)),
                    replace(witness, numerator=((2, 2, 2),), denominator=4)):
            self.assertFalse(bad.verifies(direct))
        domain = direct.integral_source()
        self.assertTrue(domain.verify())
        self.assertEqual(domain.index, 2)
        for f in product(range(-2, 3), repeat=3):
            self.assertEqual(domain.level.label(f) == (0, 0, 0), sum(f) % 2 == 0)

    def test_matched_inputs_lose_information(self):
        _, _, direct = orbit_example()
        sample = WeightedKernel(direct.source, direct.target, ((F(1, 2), 1, 0),))
        kernel = direct.agreement(sample)
        self.assertEqual(kernel.rank, 2)
        for f in ((1, 0, 0), (0, 1, 1)):
            kernel.coordinates(f)
            self.assertEqual(sample.apply(f), direct.apply(f))
        with self.assertRaises(ValueError):
            kernel.coordinates((0, 1, 0))
        self.assertNotEqual(direct.apply((0, 1, 0)), sample.apply((0, 1, 0)))

    def test_associativity_identity_and_independent_nested_sums(self):
        x = MeasuredSet("X", ("a", "b"), (F(2, 3), 3))
        y = MeasuredSet("Y", ("c", "d"), (5, F(1, 5)))
        z = MeasuredSet("Z", ("e",), (F(1, 7),))
        k = WeightedKernel(x, y, ((-1, F(1, 2)), (4, 0)))
        l = WeightedKernel(y, z, ((2, -3),))
        m = WeightedKernel(z, x, ((4,), (-1,)))
        f = (-2, 5)
        reference = sum(l.entries[0][j]*y.weights[j]*k.entries[j][i]*x.weights[i]*f[i]
                        for i in range(2) for j in range(2))
        self.assertEqual(k.then(l).apply(f), (reference,))
        self.assertEqual(k.then(l).then(m), k.then(l.then(m)))
        self.assertEqual(WeightedKernel.identity(x).then(k), k)
        self.assertEqual(k.then(WeightedKernel.identity(y)), k)

    def test_zero_rank_equalizer_and_denominator_cancellation(self):
        x = MeasuredSet("X", ("a",), (1,))
        half = WeightedKernel(x, x, ((F(1, 2),),))
        double = WeightedKernel(x, x, ((2,),))
        zero = WeightedKernel(x, x, ((0,),))
        self.assertEqual(half.then(double).integral_source().index, 1)
        self.assertEqual(half.integral_source().index, 2)
        self.assertEqual(half.agreement(zero).rank, 0)
        self.assertEqual(zero.cleared().denominator, 1)
        self.assertTrue(zero.cleared().verifies(zero))

    def test_invalid_shapes_types_and_measures(self):
        average, integrate, _ = orbit_example()
        for weights in ((1, 0), (1, -1), (True, 1), (0.5, 1)):
            with self.assertRaises(ValueError):
                MeasuredSet("bad", ("a", "b"), weights)
        for labels in ((), ("a", "a"), "ab"):
            with self.assertRaises(ValueError):
                MeasuredSet("bad", labels, (1, 1))
        with self.assertRaises(ValueError):
            average.apply((1, 2))
        for entry in (((1, 2),), ((1.0, 1, 2), (1, 2, 3))):
            with self.assertRaises(ValueError):
                WeightedKernel(average.source, average.target, entry)
        for changed in (replace(integrate.source, weights=(1, 1)),
                        replace(integrate.source, labels=integrate.source.labels[::-1])):
            with self.assertRaises(ValueError):
                average.then(replace(integrate, source=changed))
        with self.assertRaises(ValueError):
            average.agreement(integrate)

    def test_chain_integrality_independent_residues_and_pullback(self):
        space = MeasuredSet("plane", ("x", "y"), (1, 1))
        first = WeightedKernel(space, space, ((F(1, 2), F(1, 2)), (0, 1)))
        second = WeightedKernel(space, space, ((2, -1), (0, F(1, 3))))
        chain = first.integral_source(second)
        self.assertTrue(chain.verify())
        self.assertEqual(chain.index, 6)
        self.assertEqual(first.then(second).integral_source().index, 3)
        scale = WeightedKernel(space, space, ((2, 0), (0, 2)))
        pulled = scale.integral_source(first, second)
        self.assertEqual(pulled.index, 3)
        accepted = 0
        for x, y in product(range(6), repeat=2):
            good = (x+y) % 2 == 0 and y % 3 == 0
            self.assertEqual(chain.level.label((x, y)) == (0, 0), good)
            self.assertEqual(pulled.level.label((x, y)) == (0, 0),
                             chain.level.label((2*x, 2*y)) == (0, 0))
            accepted += good
        self.assertEqual(accepted, 6)

    def test_intermediate_index_can_survive_total_denominator_cancellation(self):
        line = MeasuredSet("line", ("x",), (1,))
        for m in (1, 2, 7, 101):
            divide = WeightedKernel(line, line, ((F(1, m),),))
            multiply = WeightedKernel(line, line, ((m,),))
            self.assertEqual(divide.integral_source(multiply).index, m)
            self.assertEqual(divide.then(multiply).integral_source().index, 1)
        with self.assertRaises(ValueError):
            divide.integral_source(orbit_example()[0])
