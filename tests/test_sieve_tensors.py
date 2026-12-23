"""CCXIII. Independent checks from directed edges and integer column lattices."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm, prod
import unittest

from sympy import Matrix, diag, kronecker_product
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.filtration import canonical_filtration
from lattice_filtration_equations.filter_arrows import sieve_network
from lattice_filtration_equations.probability_root import root_filter, ranks
from lattice_filtration_equations.root_tower import root_tower
from lattice_filtration_equations.sieve_tensors import (
    marked_product, period_test, root_product, shared_jumps,
)
import verify_sieve_mean_square as paper


def jumps(k, d):
    """Digit changes when the row length grows from k-1 to k."""
    return tuple(((k >> j) & 1) - (((k-1) >> j) & 1) for j in range(d)) + (-1,)


def basis(d):
    return Matrix([jumps(2**i, d) for i in range(d+1)])


class SieveTensorTests(unittest.TestCase):
    def test_histories_and_graph(self):
        for size in (1, 2, 3):
            for rows in product(((3, 3), (12, 3), (15, 5)), repeat=size):
                mass = 1
                choices = []
                for N, n in rows:
                    degrees, origins = paper._graph(N)
                    mass *= sum(degrees.values())
                    choices.append(origins[n])
                counts = Counter(sum(not kept for _, kept in history) % 2
                                 for history in product(*choices))
                report = root_product(rows)
                self.assertEqual(report.mass, mass)
                self.assertEqual(report.histories, (counts[0], counts[1]))
                self.assertEqual(report.probabilities,
                                 tuple(Fraction(counts[i], mass)**2 for i in (0, 1)))
                bits = tuple(len(c) % 2 for c in choices)
                full = marked_product(rows)
                self.assertEqual(full.report, report)
                self.assertTrue(full.inclusion.is_isometric_embedding)
                self.assertEqual(full.bits, bits)
                self.assertEqual(full.bit, prod(bits))
                self.assertEqual(full.bit, report.bit)
                self.assertEqual(len(report.stages)-2, report.bit)
                self.assertEqual(full.network.ranks[-1]-full.network.ranks[-2], report.top_rank)
                self.assertEqual(report.top_rank, 2**bits.count(0))
                self.assertEqual(sum(report.lengths), prod(len(c)+2 for c in choices))
                self.assertEqual(report.lengths[0]-report.lengths[1], report.bit)

    def test_alternating_stage_numbers_fail(self):
        view = marked_product(((15, 3), (15, 5)))
        self.assertEqual(view.report.lengths, (18, 17))
        self.assertEqual(view.report.histories, (8, 7))
        self.assertEqual(view.report.mass, 3600)
        first = {w: next(i for i, p in enumerate(view.network.prefixes) if w in p)
                 for w in ("RR", "RD", "DR", "DD")}
        self.assertEqual(first["RR"]-first["RD"]-first["DR"]+first["DD"], 0)
        self.assertEqual(view.bit, 1)

    def test_prefix_and_large_contraction(self):
        for m in (1, 2, 3, 7, 8, 12, 15, 23, 27, 31):
            rows = tuple(((5*m) >> j, 5) for j in range(m.bit_length()))
            view = marked_product(rows)
            self.assertEqual(sum(bit << j for j, bit in enumerate(view.bits)), m)
            self.assertEqual(view.bit, int(m+1 == 2**len(rows)))
        # Identical factors recover the existing multi-draw probability roots.
        for n in (3, 5):
            item = root_product([(12, n)]*40)
            self.assertEqual(item.probabilities,
                             tuple(q*q for q in sieve_network(12, [n], draws=40).roots(n)))

    def test_periods_against_integral_coordinates(self):
        for d, e in ((1, 1), (2, 1), (1, 2), (3, 2)):
            left, right = basis(d), basis(e)
            full = kronecker_product(left, right)
            self.assertEqual(abs(full.det()), 2**(d*(e+1)+e*(d+1)))
            inverse = full.inv()
            n = full.rows
            corners = [([0]*(n-1)+[t]) for t in range(2**(d+e)+1)]
            grid = product((-1, 0, 1), repeat=n) if n <= 6 else ()
            for flat in (*grid, *corners, *full.T.tolist()):
                a = tuple(tuple(map(int, flat[k:k+e+1])) for k in range(0, n, e+1))
                test = period_test(a)
                self.assertEqual(test.member, all(v.is_Integer for v in inverse*Matrix(flat)))
                if not any(flat[:-1]):
                    self.assertEqual(test.slices_pass, flat[-1] % 2**max(d, e) == 0)
                    self.assertEqual(test.joint, Fraction(flat[-1], 2**(d+e)))

    def check_shared(self, X, T, depths):
        image = shared_jumps(X, T, depths)
        D = max(depths)
        # Every column is an actual pointwise product of digit jumps or
        # constant jumps. HNF compares the full integer spans, not just ranks.
        raw = Matrix([[prod(word) for word in product(*(jumps(2**i, d) for d in depths))]
                      for i in range(D+1)])
        hnf = hermite_normal_form(raw)
        M = Matrix(image.inclusion.matrix)
        self.assertEqual(hnf, hermite_normal_form(M))
        self.assertEqual(abs(hnf.det()), image.index)
        self.assertTrue(image.inclusion.is_isometric_embedding)
        self.assertEqual(M.T*diag(*image.weights)*M, Matrix(image.inclusion.source.gram))
        self.assertEqual(image.stages[-1].det_squared, image.index**2*prod(image.weights))
        inverse = hnf.inv()
        for v in product((-1, 0, 1), repeat=D+1):
            self.assertEqual(image.contains(v), all(x.is_Integer for x in inverse*Matrix(v)))

        # Rebuild the successive quotient metrics by orthogonal projection.
        U = Matrix(image.stages[-1].basis)
        self.assertEqual(abs(U.det()), 1)
        gram = U * Matrix(image.inclusion.source.gram) * U.T
        prev = None
        for stage in image.stages[1:]:
            b = stage.rank
            a = b - stage.quotient_rank
            self.assertEqual(stage.basis, image.stages[-1].basis[:b])
            self.assertEqual(gram[:b, :b].det(), stage.det_squared)
            q = gram[a:b, a:b]
            if a:
                q -= gram[a:b, :a]*gram[:a, :a].inv()*gram[:a, a:b]
            self.assertEqual(q.det(), stage.quotient_det_squared)
            if prev is not None:
                self.assertLess(prev.det()**q.rows, q.det()**prev.rows)
            if q.rows == 2:
                den = lcm(*(int(x.q) for x in q))
                integral = tuple(tuple(int(x*den) for x in row) for row in q.tolist())
                self.assertEqual(ranks(canonical_filtration(integral)), (0, 2))
            else:
                self.assertEqual(q.rows, 1)
            prev = q

    def test_two_largest_depths(self):
        for d in range(1, 5):
            for e in range(1, d+1):
                self.check_shared(25, 9, (d, e))
                self.check_shared(25, 9, (1, e, d, e))
                self.assertEqual(shared_jumps(25, 9, (d, e)),
                                 shared_jumps(25, 9, (1, e, d, e)))
        self.check_shared(23, Fraction(23, 11), (2, 2))
        old = root_tower(24, 8, 3)
        self.assertEqual(shared_jumps(24, 8, (3, 1)).stages, old.stages)
        for e, expected in enumerate(((0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4)), 1):
            self.assertEqual(ranks(shared_jumps(24, 8, (3, e)).stages), expected)

    def test_actual_sieve_events(self):
        flags = {N: root_filter(N) for N in range(3, 48)}

        def bit(N, n):
            return 0 if N < n else flags[N].bit(n)

        counts = Counter()
        for n in range(3, 48, 2):
            for t in range(25, 48):
                if t % n:
                    continue
                changes = tuple(bit(t >> j, n)-bit((t-1) >> j, n) for j in range(3))
                k = t//n
                self.assertEqual(changes + (-1,), jumps(k, 3))
                counts[changes.count(-1)] += 1
        self.assertEqual(tuple(counts[i] for i in range(4)), shared_jumps(24, 8, (3, 3)).weights)

    def test_invalid_inputs(self):
        for rows in ((), ((3, 5),), ((12, 4),)):
            with self.assertRaises(ValueError):
                root_product(rows)
        with self.assertRaises(ValueError):
            marked_product(((15, 3), (15, 5)), max_axes=3)
        for table in ((), ((1, 2),), ((0, 1), (2,)), ((0, 1), (True, 1))):
            with self.assertRaises(ValueError):
                period_test(table)
        for depths in ((1,), (2, 0), (1, True), (2, 33)):
            with self.assertRaises(ValueError):
                shared_jumps(24, 8, depths)
        for v in ((1, 2), (1, 2, 3, 0.0)):
            with self.assertRaises(ValueError):
                shared_jumps(24, 8, (3, 2)).contains(v)


if __name__ == "__main__":
    unittest.main()
