"""CLXXXI. Exact obstructions, ambiguous inputs and verified repairs."""
from dataclasses import replace
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from lattice_filtration_equations.quarter_shell import sample
from lattice_filtration_equations.shell_correction import (
    Decoding, Obstruction, decode, pair_excess)
from lattice_filtration_equations.shell_designs import shortest


class CorrectionTests(TestCase):
    def test_exact_and_substituted(self):
        for n in (1, 2, 3, 4, 5, 6):
            p = shortest(n)
            w = tuple((-1)**i*(10**24+i) for i in range(2*n))
            z = sample(p, w)
            clean = decode(p, z)
            self.assertEqual(clean.repair(p, z), (w, z, ()))
            for i, (x, y) in enumerate(z):
                bad = z[:i]+((x+1, y-2),)+z[i+1:]
                d = decode(iter(p), iter(bad))
                self.assertEqual(d.status, "unique")
                self.assertEqual(d.repair(p, bad), (w, z, (i,)))
                self.assertEqual(d.exclusions.count(None), 1)

    def test_two_different_sites(self):
        p = ((0,), (0,), (1,), (1,))
        z = ((5, 0), (7, 0), (0, 1), (0, 1))
        d = decode(p, z)
        self.assertEqual(d.status, "ambiguous")
        self.assertEqual(set(d.witnesses), {(3, 2), (4, 3)})
        self.assertTrue(d.verify(p, z))
        self.assertFalse(Decoding((d.witnesses[0],)*2, ()).verify(p, z))
        with self.assertRaises(ValueError):
            d.repair(p, z)

    def test_singular_fiber_including_one_sample(self):
        for p in (((1,),), ((0, 0), (2, 2), (0, 0))):
            z = tuple((0, 0) for _ in p)
            d = decode(p, z)
            self.assertEqual(d.status, "ambiguous")
            self.assertTrue(d.verify(p, z))

    def test_divisibility_and_rational_obstructions(self):
        p = ((0,), (0,), (1,), (1,))
        z = ((5, 0), (5, 0), (0, 2), (0, 2))
        d = decode(p, z)
        self.assertEqual(d.status, "impossible")
        self.assertEqual({e.modulus for e in d.exclusions}, {2})
        u = ((1, 1),)*4
        exact = decode(p, u)
        self.assertTrue(any(e.modulus == 0 for e in exact.exclusions))
        with patch("lattice_filtration_equations.shell_correction.analyse",
                   side_effect=AssertionError):
            self.assertTrue(d.verify(p, z))
            self.assertTrue(exact.verify(p, u))
        for cert in (None, Obstruction((1,)*6, 2), Obstruction((0,)*6, 2),
                     Obstruction((1,)*5, 0), Obstruction((1,)*6, True)):
            self.assertFalse(replace(d, exclusions=(cert,)+d.exclusions[1:]).verify(p, z))
        self.assertFalse(replace(d, exclusions=d.exclusions[:-1]).verify(p, z))
        self.assertFalse(d.verify(p, sample(p, (1, 0))))

    def test_independent_bounded_classification(self):
        # On this schedule every omission retains a sum and a difference.
        # All explanations therefore lie in the box below.
        p = ((0,), (0,), (1,), (1,))
        expected = {w: ((a+b, 0),)*2 + ((0, a-b),)*2
                    for w in product(range(-1, 2), repeat=2) for a, b in [w]}
        for a, b, c, e in product(range(-1, 2), repeat=4):
            obs = ((a, 0), (b, 0), (0, c), (0, e))
            allowed = {w for w, v in expected.items()
                       if sum(x != y for x, y in zip(v, obs)) <= 1}
            d = decode(p, obs)
            self.assertTrue(d.verify(p, obs))
            self.assertEqual(len(d.witnesses), min(2, len(allowed)))
            self.assertTrue(set(d.witnesses) <= allowed)

    def test_input_contract(self):
        p = ((0,), (1,))
        self.assertEqual(pair_excess(p), {(0, 1): None})
        self.assertIn(None, pair_excess(p+p).values())
        with self.assertRaises(ValueError):
            pair_excess(p[:1])
        for rows, z in (((), ()), (p, ()), (p, [(0, 0), (0, False)]),
                        (((1,)*13,), ((1, 0),)), (p*33, ((1, 0),)*66)):
            with self.assertRaises(ValueError):
                decode(rows, z)
        self.assertFalse(Decoding((), ()).verify(p, [(0, 0), (0, 0)]))
