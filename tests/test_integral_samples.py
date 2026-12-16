"""CLXXXIII. Integrality, binary labels, and signed syndrome decoding."""
from itertools import product
from unittest import TestCase

from lattice_filtration_equations.integral_samples import (
    check_labels, minimum, parity_schedule, syndrome_repair)
from lattice_filtration_equations.quarter_shell import sample
from lattice_filtration_equations.shell_correction import decode, pair_excess
from lattice_filtration_equations.shell_designs import shortest


class IntegralTests(TestCase):
    def test_lengths_and_labels(self):
        for n in range(1, 18):
            m = minimum(n, parity_only=True)
            self.assertGreaterEqual(m, 6)
            self.assertLess(m, 2**(m-n))
            self.assertTrue(m == 6 or m-1 >= 2**(m-n-1))
            self.assertEqual(minimum(n), max(6, n+2))
            rows = parity_schedule(n)
            self.assertEqual(len(rows), m)
            a, b = check_labels(rows)
            for labels in a, b:
                self.assertEqual(len(set(labels)), m)
                self.assertTrue(all(0 < x < 2**(m-n) for x in labels))
            if n >= 3:
                self.assertEqual(set(a[:2]), set(b[:2]))
                self.assertEqual(a[2:], b[2:])

    def test_integer_row_lattices(self):
        for n in range(1, 13):
            self.assertEqual(set(pair_excess(parity_schedule(n)).values()), {1})

    def test_many_shortenings_directly(self):
        # Reconstruct the two systematic tails independently from actual turns.
        for n in [*range(3, 130), 245, 246, 247, 248]:
            rows = parity_schedule(n)
            m = len(rows)
            groups = [int(rows[0][j] == 1) for j in range(2, n)]
            masks = [[0]*n, [0]*n]
            for k, row in enumerate(rows[n:]):
                x = [(1, 0, -1, 0)[t] for t in row]
                y = [(0, 1, 0, -1)[t] for t in row]
                a = x[:2]+[x[j]-x[g] for j, g in enumerate(groups, 2)]
                tail = [y[g]-y[j] for j, g in enumerate(groups, 2)]
                b = [y[1]-sum(tail), y[0]-sum(tail)]+tail
                for target, check in zip(masks, (a, b)):
                    self.assertTrue(all(abs(v) <= 1 for v in check))
                    for j, v in enumerate(check):
                        target[j] += abs(v) << k
            for ids in masks:
                self.assertEqual(len(set(ids)), n)
                self.assertTrue(all(v.bit_count() >= 2 for v in ids))
            self.assertEqual(set(masks[0]), set(masks[1]))
            self.assertLess(m, 1 << (m-n))

    def test_syndrome(self):
        for n in (1, 2, 3, 4, 5, 10, 13):
            p = parity_schedule(n)
            w = tuple(j*j-9*j+2 for j in range(2*n))
            z = sample(p, w)
            self.assertEqual(syndrome_repair(p, z), (w, z, ()))
            for i, (x, y) in enumerate(z):
                for a, b in ((2, 0), (0, -4), (10**30, -17)):
                    bad = z[:i]+((x+a, y+b),)+z[i+1:]
                    result = syndrome_repair(iter(p), iter(bad))
                    self.assertEqual(result, (w, z, (i,)))
                    if n == 4 and b == -17:
                        self.assertEqual(result, decode(p, bad).repair(p, bad))

    def test_syndrome_rejection(self):
        p = parity_schedule(3)
        empty = ((0, 0),)*6
        with self.assertRaisesRegex(ValueError, "Different error sites"):
            syndrome_repair(p, ((9, 0), (0, 11))+empty[2:])
        with self.assertRaisesRegex(ValueError, "Inconsistent signed"):
            syndrome_repair(p, empty[:4]+((2, 0), (3, 0)))
        with self.assertRaisesRegex(ValueError, "Unknown syndrome"):
            syndrome_repair(p, empty[:3]+((1, 0), (1, 0), (0, 0)))
        with self.assertRaisesRegex(ValueError, "parities"):
            syndrome_repair(p, tuple((int(row[0] == 0), 0) for row in p))

    def test_one_axis_independent_oracle(self):
        p = parity_schedule(1)
        for values in product((0, 1), repeat=6):
            obs = tuple((x, 0) if i < 3 else (0, x) for i, x in enumerate(values))
            w = (1, 0) if sum(values[:3]) >= 2 else (0, 0)
            if sum(v != t for v, t in zip(obs, sample(p, w))) <= 1:
                self.assertEqual(syndrome_repair(p, obs)[0], w)
            else:
                with self.assertRaises(ValueError):
                    syndrome_repair(p, obs)

    def test_input_contract(self):
        for n in (False, -1, 0, 3.0):
            with self.assertRaises(ValueError):
                parity_schedule(n)
        with self.assertRaises(ValueError):
            minimum(3, parity_only=1)
        for p in (((1,),), ((0,),)*7, shortest(4), ((0,), (0,), (1,), (1,))):
            with self.assertRaises(ValueError):
                check_labels(p)
        with self.assertRaises(ValueError):
            syndrome_repair(parity_schedule(2), [(1, 0)]*5)
        with self.assertRaises(ValueError):
            syndrome_repair(parity_schedule(2), [(True, 0)]*6)
