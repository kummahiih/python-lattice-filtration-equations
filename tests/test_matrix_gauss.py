from dataclasses import replace
from itertools import product
import unittest

from sympy import Matrix, Symbol, cyclotomic_poly, rem

from lattice_filtration_equations.matrix_gauss import (
    GaussScale, PrimePlace, crt_places, direct_corner,
)
from lattice_filtration_equations.ternary_fourier import normalization
from lattice_filtration_equations.weighted_kernels import WeightedKernel


def polynomial_coordinates(counts):
    z = Symbol("z")
    phi = cyclotomic_poly(len(counts), z)
    poly = rem(sum(n*z**i for i, n in enumerate(counts)), phi, z)
    return tuple(int(poly.coeff(z, i)) for i in range(phi.as_poly().degree()))


def brute_ternary(t):
    # Independent determinant and tally with every choice of one free row.
    counts = [0, 0, 0]
    for x in product(range(3), repeat=t*t):
        if t == 2:
            a, b, c, d = x
            det, tr = a*d-b*c, a+d
        else:
            a, b, c, d, e, f, g, h, i = x
            det = a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
            tr = a+e+i
        for _ in product(range(3), repeat=t):
            counts[tr % 3] += (0, 1, -1)[det % 3]
    return counts[0]-counts[2], counts[1]-counts[2]


class MatrixGaussTests(unittest.TestCase):
    def test_corner_and_rectangular_factor(self):
        v = PrimePlace(3, 1)
        for t, expected, denominator in (
                (0, (1, 0), 1), (1, (1, 2), 9),
                (2, (-9, 0), 81), (3, (-81, -162), 6561)):
            scale = GaussScale((v,), t, 1)
            self.assertEqual(scale.corner(), expected)
            self.assertEqual(direct_corner(v, t), expected)
            if t >= 2:
                self.assertEqual(scale.raw(), brute_ternary(t))
            direct = scale.operator()
            inverse = scale.operator(inverse=True)
            self.assertEqual(inverse.cleared().denominator, denominator)
            self.assertEqual(direct.then(inverse), WeightedKernel.identity(direct.source))
            self.assertEqual(inverse.integral_source().index, 3**scale.exponent)
        self.assertEqual(GaussScale((v,), 1, 1).operator(inverse=True).operator,
                         normalization().operator)

    def test_positive_trace_nonreal_character_and_singular_frequencies(self):
        # The least primitive root is 2. Chi(2)=i. Direct character powers
        # at 1,2,3,4 in twentieth roots are 0,5,15,10.
        v = PrimePlace(5, 1)
        counts = [0]*20
        for x, e in enumerate((0, 5, 15, 10), start=1):
            counts[(4*x + e) % 20] += 1
        self.assertEqual(GaussScale((v,), 1).corner(), polynomial_coordinates(counts))
        for t in (1, 2):
            self.assertEqual(direct_corner(v, t), GaussScale((v,), t).corner())
        base = GaussScale((v,), 2).corner()
        # At determinant two the expected twist is inverse chi(2), i.e. -i.
        rotated = [0]*20
        for i, c in enumerate(base):
            rotated[(i+15) % 20] = c
        value = direct_corner(v, 2, ((1, 1), (1, 3)))
        self.assertEqual(value, polynomial_coordinates(rotated))
        self.assertNotEqual(value, tuple(-x for x in value))
        for f in (((0, 0), (0, 0)), ((1, 2), (2, 4))):
            self.assertEqual(direct_corner(v, 2, f), (0,)*8)
        self.assertEqual(direct_corner(replace(v, additive=4), 1),
                         tuple(-x for x in direct_corner(v, 1)))

    def test_crt_global_trace_and_wrong_local_phase(self):
        places = crt_places(((3, 1), (7, 3)))
        self.assertEqual(tuple(v.additive for v in places), (1, 5))
        naive = (PrimePlace(3, 1), PrimePlace(7, 3))
        # Directly enumerate Z/21, including nonunits and zero divisors.
        chi = [(0, 1, -1)[x % 3]*(0, 1, 1, -1, 1, -1, -1)[x % 7]
               for x in range(21)]
        rank_two = [0]*21
        for a, b, c, d in product(range(21), repeat=4):
            rank_two[(a+d) % 21] += chi[(a*d-b*c) % 21]
        self.assertEqual(GaussScale(places, 1).corner(), polynomial_coordinates(chi))
        self.assertEqual(GaussScale(places, 2).corner(), polynomial_coordinates(rank_two))
        self.assertEqual(GaussScale(places, 2).corner(), (441,)+(0,)*11)
        for t in (1, 2, 3):
            correct = GaussScale(places, t).operator()
            wrong = GaussScale(naive, t).operator()
            self.assertEqual(correct.agreement(wrong).rank, 12 if t == 2 else 0)
            self.assertEqual(correct.operator, tuple(tuple((-1)**t*x for x in row)
                                                      for row in wrong.operator))

    def test_multiple_places_and_large_symbolic_rank(self):
        quartic = PrimePlace(5, 1)
        repeated = GaussScale((quartic, quartic), 1)
        paired = GaussScale((quartic, PrimePlace(5, 3)), 1)
        self.assertEqual(repeated.q, 25)
        self.assertEqual(paired.raw(), (-5,)+(0,)*7)
        self.assertNotEqual(repeated.raw(), paired.raw())
        single = GaussScale((quartic,), 1).operator()
        self.assertEqual(single.then(single), repeated.operator())
        # Only a block-size check. No automorphic data have been constructed.
        for n in (0, 1, 2):
            r, t = 3, 15
            scale = GaussScale((PrimePlace(3, 1),), t, r+n*t)
            self.assertEqual(scale.exponent, 5*r*r*(7+10*n))
            a, b = scale.raw()
            self.assertEqual(a*a-a*b+b*b, 3**scale.exponent)
            self.assertEqual(abs(Matrix(scale.operator().operator).det()), 3**scale.exponent)

    def test_imprimitive_controls_and_inexact_inputs(self):
        # An inflated quadratic character modulo nine has vanishing
        # primitive additive sum and chi(1+3c)=1 for every c.
        chi = (0, 1, -1)*3
        self.assertTrue(all(chi[(1+3*c) % 9] == 1 for c in range(9)))
        self.assertEqual(polynomial_coordinates(chi), (0,)*6)
        for p, k, a in ((2, 1, 1), (9, 1, 1), (5, 0, 1), (5, 4, 1),
                        (3, 1, 0), (3, 1, 3), (3, True, 1), (5.0, 1, 1)):
            with self.assertRaises(ValueError):
                PrimePlace(p, k, a)
        for pairs, a in (((), 1), (((3, 1), (3, 1)), 1), (((3, 1), (5, 2)), 5)):
            with self.assertRaises(ValueError):
                crt_places(pairs, a)
        v = PrimePlace(3, 1)
        for places, t, n in (((), 1, 0), ((v,), True, 1), ((v,), -1, 0),
                             ((v,), 2, 0.0), ((3,), 2, 1)):
            with self.assertRaises(ValueError):
                GaussScale(places, t, n)
        for f in (((1, 2),), ((0, 1), (1, False)), ((0, 0), (1, 3))):
            with self.assertRaises(ValueError):
                direct_corner(v, 2, f)
        with self.assertRaises(ValueError):
            direct_corner(v, 3, max_matrices=19682)
        with self.assertRaises(ValueError):
            GaussScale((v,), 1, max_order=2).raw()
        with self.assertRaises(ValueError):
            GaussScale((v,), 1).operator(inverse=1)


if __name__ == "__main__":
    unittest.main()
