from itertools import product
from unittest import TestCase

from lattice_filtration_equations.joint_projectors import joint_splitting
from lattice_filtration_equations.reference_phase import (
    amplitude, coherent, harmonic_extension, intensity, recover, separate, square_extension, wiring,
)
from lattice_filtration_equations.semantics import context_equal


class ReferencePhase(TestCase):
    def test_equal_interfaces_different_operations(self):
        mix, apart = wiring()
        self.assertEqual(mix.sinks, {"object", "reference"})
        self.assertEqual(mix.sources, {"reading"})
        self.assertEqual((mix.sinks, mix.sources), (apart.sinks, apart.sources))
        self.assertFalse(context_equal(mix, apart))
        self.assertEqual({(e.source, e.sink) for e in mix.operations},
                         {("object", "mix"), ("reference", "mix"), ("mix", "reading")})
        self.assertEqual(len(apart.operations), 4)

    def test_reference_orientation_and_order(self):
        first, second = amplitude(3, 1, 1), amplitude(1, 3, 1)
        self.assertEqual((first, second), ((0, 2), (0, -2)))
        self.assertEqual([intensity(z) for z in (first, second)], [4, 4])
        self.assertEqual([separate(z, (0, 1)) for z in (first, second)], [5, 5])
        self.assertEqual([coherent(z, (1, 0)) for z in (first, second)], [5, 5])
        self.assertEqual([coherent(z, (0, 1)) for z in (first, second)], [9, 1])

    def test_fourier_direct_sums_and_swap(self):
        roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
        for a, b, k in product(range(-4, 5), range(-4, 5), range(-4, 5)):
            expected = tuple(sum(w*roots[(p*k) % 4][j] for p, w in ((1, a), (-1, b)))
                             for j in (0, 1))
            self.assertEqual(amplitude(a, b, k), expected)
            self.assertEqual(intensity(expected), intensity(amplitude(b, a, k)))

    def test_interference_and_reconstruction(self):
        for a, b in product(range(-8, 9), repeat=2):
            z, w = amplitude(a, b, 1), amplitude(b, a, 1)
            for u, v in product(range(-2, 3), repeat=2):
                r = (u, v)
                gap = coherent(z, r) - coherent(w, r)
                self.assertEqual(gap, 4*v*(a-b))
                self.assertEqual(gap == 0, v == 0 or a == b)
            self.assertEqual(recover(a+b, intensity(z), coherent(z, (0, 1))), (a, b))

    def test_ambiguous_without_total_or_bare(self):
        # The quarter-turn field alone cannot recover the sum.
        self.assertEqual(amplitude(3, 1, 1), amplitude(4, 2, 1))
        # Equal signed totals and equal aligned readings without the bare reading.
        self.assertEqual(coherent(amplitude(2, 2, 1), (0, 1)),
                         coherent(amplitude(1, 3, 1), (0, 1)))

    def test_boundary_agreement(self):
        split = joint_splitting((((0, 1), (1, 0)),), ((1,), (-1,)))
        for a, b in product(range(-5, 6), repeat=2):
            valid = [m for m in range(-5, 6) if 2*m == a+b]
            self.assertEqual(split.contains((a, b)), bool(valid))
            if valid:
                self.assertEqual(harmonic_extension(a, b), (a, valid[0], b))
            else:
                with self.assertRaises(ValueError):
                    harmonic_extension(a, b)

    def test_square_all_binary_interiors(self):
        unrestricted, constrained = {}, {}
        for grid in product((0, 1), repeat=9):
            rim = grid[:4] + grid[5:]
            unrestricted.setdefault(rim, []).append(grid)
            if 4*grid[4] == grid[1]+grid[3]+grid[5]+grid[7]:
                constrained.setdefault(rim, []).append(grid)
        self.assertEqual(len(unrestricted), 256)
        self.assertTrue(all(len(grids) == 2 for grids in unrestricted.values()))
        self.assertEqual(len(constrained), 32)
        for rim in unrestricted:
            if rim in constrained:
                self.assertEqual(constrained[rim], [square_extension(rim)])
            else:
                with self.assertRaises(ValueError):
                    square_extension(rim)

    def test_square_integral_boundary_index(self):
        # Four active positions modulo four, with arbitrary fixed corners.
        count = 0
        for a, b, c, d in product(range(4), repeat=4):
            rim = (-9, a, 17, b, c, 0, d, 3)
            valid = [h for h in range(4) if 4*h == a+b+c+d]
            if valid:
                self.assertEqual(square_extension(rim)[4], valid[0])
                count += 1
            else:
                with self.assertRaises(ValueError):
                    square_extension(rim)
        self.assertEqual(count, 64)
        for bad in ((0,)*7, (0,)*7+(False,)):
            with self.assertRaises(ValueError):
                square_extension(bad)

    def test_invalid_records(self):
        for record in ((4, 4, 8), (4, 0, 9), (0, -1, 0), (True, 1, 4), (1, 1, 4.0)):
            with self.assertRaises(ValueError):
                recover(*record)
        with self.assertRaises(ValueError):
            coherent((True, 0), (1, 0))
        with self.assertRaises(ValueError):
            amplitude(0, 1, 0.0)
        with self.assertRaises(ValueError):
            harmonic_extension(0.0, 2)
