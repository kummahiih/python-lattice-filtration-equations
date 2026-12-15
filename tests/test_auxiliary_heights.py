from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import lcm
from random import Random
import unittest

from lattice_filtration_equations.auxiliary_heights import (
    AuxiliaryLift, complete_basis, signed_height, ternary_completion,
)
from lattice_filtration_equations.index_covolume import finite_index_covolume
from lattice_filtration_equations.rational_twists import worked_example
from lattice_filtration_equations.transformations import Lattice, identity_matrix


I = identity_matrix(2)
T = Lattice("T", I)
P = ((2, ("I", "T"), "T"),)


class HeightTests(unittest.TestCase):
    def test_signed_and_minimizers(self):
        family = ((2, 4), (3, F(-1, 3)))
        h = signed_height(1, family)
        self.assertEqual(h.orders, ((2, 2), (3, -1)))
        self.assertEqual(h.minimum, F(3, 4))
        self.assertEqual(h.cost(1), 3)
        for a in range(1, 21):
            for b in range(1, 21):
                u = F(-a, b)
                # Independent finite denominator, with 2 and 3 overridden.
                other = u.denominator
                for p in (2, 3):
                    while other % p == 0:
                        other //= p
                for p, datum in family:
                    q = (u*datum).denominator
                    while q % p == 0:
                        q //= p
                        other *= p
                self.assertEqual(h.cost(u), abs(u)*other)
                self.assertGreaterEqual(h.cost(u), h.minimum)
                self.assertEqual(h.cost(u) == h.minimum, (u*F(4, 3)).numerator == -1)
        self.assertTrue(h.verifies(1, family))
        self.assertFalse(replace(h, orders=((2, 2), (3, -1.0))).verifies(1, family))

    def test_replacing_tail_and_local_units(self):
        a = signed_height(F(-12, 35), ((2, 3), (5, 25), (11, F(3, 5))))
        self.assertEqual(a.representative, F(75, 7))
        self.assertEqual(a.cost(a.minimum), F(7, 75))
        b = signed_height(1, ((5, F(1, 5)), (3, F(7, 3))))
        self.assertEqual(a.minimum*b.minimum, signed_height(F(5, 7)).minimum)
        self.assertEqual(signed_height(-6).minimum, F(1, 6))

    def test_no_zero_and_no_implicit_rounding(self):
        for bad in (True, 1.0, 0, "4"):
            with self.assertRaises(ValueError):
                signed_height(bad)
            with self.assertRaises(ValueError):
                signed_height(1, ((2, bad),))
            with self.assertRaises(ValueError):
                signed_height(1).cost(bad)
        for data in (((2, 1), (2, 1)), ((4, 1),), ((2.0, 1),), ((True, 1),)):
            with self.assertRaises(ValueError):
                signed_height(1, data)


class CompletionTests(unittest.TestCase):
    def test_no_auxiliary_column_sharpens_cxvi(self):
        y = ((F(1, 2), 0), (0, 1))
        old = worked_example()
        t = old.twists[1]
        result = complete_basis(y, 2, (AuxiliaryLift(t.metric, t.matrix, 1),), P)
        u = ((4, 0), (0, 1))
        self.assertEqual(result.places[0].correction.columns, u)
        self.assertEqual((result.index, result.scalar.minimum, result.volume.minimum),
                         (4, 1, F(1, 4)))
        old_bound = finite_index_covolume(old, y, (P[0] + (u,),))
        self.assertEqual((old_bound.product, result.bound), (4, 1))
        self.assertEqual(result.real_loss, 1)

    def test_coupled_factors(self):
        # Both lifts carry the scaled last column to e2. Selection must agree.
        a = AuxiliaryLift(T, ((1, 0), (0, 2)), F(-1, 2))
        b = AuxiliaryLift(Lattice("B", I), ((1, 0), (0, F(1, 2))), 2)
        def select(name):
            return complete_basis(I, 1, (a, b), ((2, ("I", "B", "T"), name),))
        first, second = select("T"), select("B")
        self.assertEqual((first.bound, second.bound, select("I").bound), (1, 1, 1))
        self.assertEqual(first.bound / first.volume.minimum, F(1, 4))
        self.assertEqual(second.bound / second.scalar.minimum, F(1, 4))
        self.assertEqual(first.scalar.minimum * second.volume.minimum, F(1, 16))
        self.assertEqual(first.coupling_factor, 16)
        self.assertEqual(first.best_schedule, ((2, ("B", "I", "T"), "B"),))

    def test_best_schedule_across_two_primes(self):
        a = AuxiliaryLift(T, ((F(1, 2), 0), (0, 1)), 1)
        b = AuxiliaryLift(Lattice("B", I), ((F(1, 3), 0), (0, 1)), 1)
        names = ("I", "B", "T")
        def select(i, j):
            return complete_basis(I, 1, (a, b), ((2, names, i), (3, names, j)))
        initial = select("I", "I")
        self.assertEqual((initial.bound, initial.coupling_factor), (36, 1))
        best = complete_basis(I, 1, (a, b), initial.best_schedule)
        self.assertEqual(tuple(p.selected for p in best.places), ("T", "B"))
        self.assertEqual(best.bound, 1)
        self.assertEqual(best.bound, min(select(*pair).bound for pair in product(names, repeat=2)))

    def test_unselected_lift_still_constrains_index_and_auxiliary(self):
        only_i = ((2, ("I", "T"), "I"),)
        a = AuxiliaryLift(T, ((F(1, 2), 0), (0, 1)), 1)
        self.assertEqual(complete_basis(I, 1, (a,), only_i).index, 2)
        self.assertEqual(complete_basis(I, 1, (a,)).index, 1)
        b = AuxiliaryLift(T, ((1, 0), (0, F(1, 2))), 1)
        with self.assertRaisesRegex(ValueError, "every allowed"):
            complete_basis(I, 1, (b,), only_i)
        c = AuxiliaryLift(Lattice("T", b.matrix), I, 1)
        with self.assertRaisesRegex(ValueError, "metric"):
            complete_basis(I, 1, (c,), only_i)

    def test_denominator_invisible_to_determinant(self):
        y = ((F(1, 2), F(1, 2)), (0, 2))
        result = complete_basis(y, 2)
        self.assertEqual(result.basis_gram, 1)
        self.assertEqual(result.places[0].correction.columns, ((2, 1), (0, 1)))
        self.assertEqual((result.index, result.finite_loss), (2, 4))
        self.assertEqual(complete_basis(((F(1, 6),),), 1).index, 6)
        self.assertEqual(complete_basis(((1,),), 1).places, ())

    def test_rectangular_and_multiple_auxiliaries(self):
        t = AuxiliaryLift(Lattice("A", identity_matrix(3)), ((1, 0), (0, 1), (1, 1)), 1)
        r = complete_basis(I, 1, (t,), ((3, ("I", "A"), "A"),))
        self.assertEqual(r.finite_loss, 3)  # sum of the three squared minors
        self.assertEqual(r.real_loss, 1)
        r = complete_basis(((1, 1, 0), (0, 1, 0), (0, 0, 2)), 1)
        self.assertEqual((r.real_loss, r.finite_loss, r.bound), (4, 4, 16))
        t = AuxiliaryLift(Lattice("T", identity_matrix(3)),
                          ((1, 0, 0), (0, F(1, 2), 0), (0, 0, F(1, 2))), 2)
        r = complete_basis(identity_matrix(3), 1, (t,), P)
        self.assertEqual((r.scalar.minimum, r.volume.minimum, r.bound), (4, F(1, 16), 1))

    def test_ternary_chain(self):
        for trace, volume, slack in [(False, F(1, 81), 1), (True, F(1, 27), 3)]:
            r = ternary_completion(trace)
            self.assertEqual((r.index, r.scalar.minimum, r.volume.minimum), (3, 9, volume))
            self.assertEqual((r.real_loss, r.finite_loss, r.bound), (1, slack, slack))

    def test_replay_and_strict_evidence(self):
        inputs = (I, 1, (AuxiliaryLift(T, I, 1),), P)
        result = complete_basis(*inputs)
        self.assertTrue(result.verifies(*inputs))
        self.assertFalse(result.verifies(I, 1))
        place, = result.places
        for bad in (replace(place, corrected_gram=True),
                    replace(place, correction=replace(place.correction, columns=((1.0,),))),
                    replace(place, volume_ratio=F(5)), replace(place, selected="I")):
            self.assertFalse(replace(result, places=(bad,)).verifies(*inputs))

    def test_invalid_maps_bases_and_choices(self):
        for matrix, g in [(((1, 0), (0, 0)), 1), (((1,),), 1), (I, 0), (I, True),
                          (((1.0, 0), (0, 1)), 1), (((), ()), 1)]:
            with self.assertRaises(ValueError):
                AuxiliaryLift(T, matrix, g)
        t = AuxiliaryLift(T, I, 1)
        for maps in [(t, t), (AuxiliaryLift(Lattice("I", I), I, 1),),
                     (AuxiliaryLift(T, ((1,), (0,)), 1),)]:
            with self.assertRaises(ValueError):
                complete_basis(I, 1, maps)
        for y, n in [(I, True), (I, 0), (I, 3), (((1, 0), (0, 0)), 1),
                     (((1, 0), (0, F(1, 2))), 1), (((1.0,),), 1), (((1, 2),), 1)]:
            with self.assertRaises(ValueError):
                complete_basis(y, n)
        for choices in [P+P, ((9, ("I",), "I"),), ((2, ("T",), "T"),),
                        ((2, ("I", "I"), "I"),), ((2, ("I",), "T"),),
                        ((2, ("I", "bad"), "I"),), ((2, "I", "I"),)]:
            with self.assertRaises(ValueError):
                complete_basis(I, 1, (t,), choices)

    def test_seeded_planes_direct_denominators(self):
        rng = Random(168)
        t = AuxiliaryLift(T, ((F(1, 2), 0), (0, 1)), 2)
        for _ in range(60):
            while True:
                a, b = (F(rng.randint(-8, 8), rng.randint(1, 8)) for _ in range(2))
                c, d = (rng.randint(-5, 5) for _ in range(2))
                if a*d != b*c:
                    break
            result = complete_basis(((a, c), (b, d)), 1, (t,), P)
            index = lcm((a/2).denominator, b.denominator)
            self.assertEqual(result.index, index)
            self.assertEqual(result.finite_loss, ((a*d-b*c)*index)**2)
            self.assertEqual(result.bound, (a*a+b*b)*(c*c+d*d)*index**2)
            self.assertEqual(result.real_loss == 1, a*c+b*d == 0)

    def test_joint_smith_against_residue_enumeration(self):
        rng = Random(1680)
        def block(name):
            while True:
                a, b, c, d = (rng.randint(-7, 7) for _ in range(4))
                if a*d != b*c:
                    break
            matrix = ((F(a, 6), F(b, 6), 0), (F(c, 6), F(d, 6), 0), (0, 0, 1))
            lift = AuxiliaryLift(Lattice(name, identity_matrix(3)), matrix, 1)
            return lift, ((a, b), (c, d)), a*d-b*c

        for _ in range(40):
            t, rows_t, det_t = block("T")
            s, rows_s, det_s = block("S")
            allowed = ("I", "S", "T")
            schedule = ((2, allowed, "T"), (3, allowed, "S"))
            result = complete_basis(identity_matrix(3), 2, (t, s), schedule)
            count = sum(all((a*x+b*y) % 6 == 0 for a, b in rows_t + rows_s)
                        for x, y in product(range(6), repeat=2))
            self.assertEqual(result.index * count, 36)
            for place, det in zip(result.places, (det_t, det_s)):
                self.assertEqual(place.corrected_gram, F(det*place.correction.index, 36)**2)


if __name__ == "__main__":
    unittest.main()
