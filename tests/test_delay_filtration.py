"""DSP II. Check delay flags and minimum FIR banks independently of Smith lifting."""

from fractions import Fraction
from itertools import product
from math import prod
import unittest

from sympy import Matrix, diag, eye, zeros

from lattice_filtration_equations.delay_filtration import DelayLattice
from lattice_filtration_equations.filtration import canonical_filtration


def rows(matrix):
    return tuple(tuple(map(int, row)) for row in matrix.tolist())


def characters(basis, m):
    """Enumerate numerators w modulo m with w.B = 0 modulo m."""
    columns = tuple(zip(*basis))
    return {w for w in product(range(m), repeat=len(basis))
            if all(sum(x*y for x, y in zip(w, col)) % m == 0 for col in columns)}


def adjoint(w):
    return w[1:] + (0,)


def add_multiple(x, k, y, m):
    return tuple((a+k*b) % m for a, b in zip(x, y))


class DelayFiltrationTests(unittest.TestCase):
    def assert_round_trip(self, lattice):
        """Compare integral sources by a unimodular change of column basis."""
        b = Matrix(lattice.basis)
        bank = lattice.synthesize()
        observed = bank.observe(b.rows)
        domain = observed.integral_source()
        self.assertEqual(domain.index, abs(b.det()))
        change = b.inv() * Matrix(domain.level.kernel)
        self.assertTrue(all(x.is_Integer for x in change))
        self.assertEqual(abs(change.det()), 1)
        impulse = bank.run({"x": (1,) + (0,)*(b.rows-1)})
        self.assertEqual(tuple(impulse[v] for v in bank.outputs), lattice.minimal_taps())
        return bank

    def assert_minimum(self, lattice, m, count):
        # Exhaust the character group. Its cardinality checks that m suffices.
        w = characters(lattice.basis, m)
        self.assertEqual(len(w), abs(Matrix(lattice.basis).det()))
        shifted = {adjoint(v) for v in w}
        self.assertTrue(shifted <= w)
        # Each channel contributes at most one generator modulo D^T W + pW.
        # Count this quotient without diagonalizing any presentation.
        sizes = {}
        for p in (2, 3):
            if m % p == 0:
                subgroup = {add_multiple(x, p, y, m) for x in shifted for y in w}
                sizes[p] = len(w) // len(subgroup)
        self.assertTrue(any(size == p**count for p, size in sizes.items()))

        # Upper bound by actual generation using all time translates.
        taps = lattice.minimal_taps()
        self.assertEqual(len(taps), count)
        n = len(lattice.basis)
        span = {(0,)*n}
        for row in taps:
            self.assertEqual(len(row), n)
            self.assertTrue(all(type(q) is Fraction and 0 <= q < 1 and
                                (m*q).denominator == 1 for q in row))
            v = tuple(int(m*q) for q in reversed(row))
            for _ in range(n):
                span = {add_multiple(x, k, v, m) for x in span for k in range(m)}
                v = adjoint(v)
        self.assertEqual(span, w)

    def test_equal_pivots_and_invariant_factors_different_channel_counts(self):
        for c in (0, 1):
            lattice = DelayLattice(((4, 0, 0), (0, 2, 0), (1, c, 2)))
            self.assertEqual(lattice.pivots, (4, 2, 2))
            self.assertEqual(lattice.invariant_factors, (2, 8))
            self.assertEqual(lattice.shift, ((0, 0, 0), (2, 0, 0), (-c, 1, 0)))
            self.assertEqual([s.rank for s in lattice.stages], [0, 2, 3])
            self.assert_minimum(lattice, 8, 1+c)
            bank = self.assert_round_trip(lattice)
            # Direct triangular membership. Eight kills the quotient, so
            # this box checks every residue and every single-channel removal.
            redundant = set(bank.outputs)
            for x, y, z in product(range(8), repeat=3):
                allowed = x % 4 == y % 2 == (z-x//4-c*(y//2)) % 2 == 0
                state = bank.run({"x": (x, y, z)})
                failed = {v for v in bank.outputs if any(q % 1 for q in state[v])}
                self.assertEqual(not failed, allowed)
                if len(failed) == 1:
                    redundant -= failed
            self.assertFalse(redundant)

    def test_enumerated_minimum_including_mixed_primes(self):
        # In the second example W/D^T W is cyclic of order six, although
        # the input quotient has two nontrivial invariant factors.
        for b, m, count in ((diag(-3), 3, 1), (diag(6, 2), 6, 1),
                            (diag(12, 6, 2), 12, 2), (diag(8, 4, 2), 8, 3),
                            (diag(3, 3, 3), 3, 1)):
            with self.subTest(b=b):
                lattice = DelayLattice(rows(b))
                self.assert_minimum(lattice, m, count)
                self.assert_round_trip(lattice)

    def test_isometry_need_not_preserve_channel_count(self):
        # Flip the last sample. This ambient isometry takes the plus
        # basis to the minus basis up to sign on the third generator.
        plus = Matrix([[8, 0, 0], [2, 4, 0], [0, 1, 4]])
        flip = diag(1, 1, -1)
        for b, count in ((plus, 2), (flip*plus*flip, 1)):
            lattice = DelayLattice(rows(b))
            self.assertEqual(lattice.pivots, (8, 4, 4))
            self.assertEqual(lattice.invariant_factors, (2, 64))
            self.assertEqual([(s.rank, s.det_squared) for s in lattice.stages],
                             [(0, 1), (2, 16**2), (3, 128**2)])
            self.assert_minimum(lattice, 64, count)
            self.assert_round_trip(lattice)

    def test_nonorthogonal_flag_under_basis_change(self):
        d = zeros(5)
        for j in range(4):
            d[j+1, j] = 1
        triangular = (2*eye(5)-d) * diag(6, 3, 3, 1, 1)
        u = eye(5)
        u[0, 4], u[1, 2], u[2, 3], u[3, 4] = -2, 3, 2, -1
        for b in (triangular, triangular*u[:, ::-1]):
            lattice = DelayLattice(rows(b))
            self.assertEqual(b*Matrix(lattice.shift), d*b)
            self.assertEqual(lattice.pivots, (12, 6, 6, 2, 2))
            self.assertEqual([s.rank for s in lattice.stages], [0, 2, 4, 5])
            previous = 0
            for stage in lattice.stages[1:]:
                # Build the actual ambient vectors in the supplied basis.
                start = 5-stage.rank
                vectors = b*Matrix(stage.basis).T
                self.assertEqual(vectors[:start, :], zeros(start, stage.rank))
                self.assertEqual(abs(vectors[start:, :].det()),
                                 prod(triangular.diagonal()[start:]))
                self.assertEqual(stage.det_squared, (vectors.T*vectors).det())
                self.assertEqual(stage.quotient_rank, stage.rank-previous)
                projected = vectors[start:5-previous, previous:]
                self.assertEqual(stage.quotient_det_squared, projected.det()**2)
                previous = stage.rank
            self.assert_round_trip(lattice)

    def test_rank_two_against_gauss(self):
        for x, y in ((2, 2), (4, 2), (9, 3)):
            for shear in range(y):
                b = Matrix([[x, 0], [shear, y]])
                lattice = DelayLattice(rows(b))
                reference = canonical_filtration(rows(b.T*b))
                self.assertEqual([(s.rank, s.det_squared) for s in lattice.stages],
                                 [(s.rank, s.det_squared) for s in reference])

    def test_whole_grid_and_rejections(self):
        data = [[1, 2], [0, -1]]
        lattice = DelayLattice(data)
        data[0][0] = 0
        self.assertEqual(lattice.basis, ((1, 2), (0, -1)))
        self.assertEqual(lattice.pivots, (1, 1))
        self.assertEqual(lattice.invariant_factors, ())
        self.assertEqual(lattice.minimal_taps(), ())
        self.assertIsNone(lattice.synthesize())
        for bad in ((), ((1, 2),), ((1,), (2, 3)), ((0,),), ((True,),),
                    ((1.0,),), ((Fraction(1),),), ((1, 0), (0, 2)),
                    # Divisible diagonal, but D applied to column one
                    # has odd final entry after subtracting twice column two.
                    ((4, 0, 0), (1, 2, 0), (0, 0, 2))):
            with self.assertRaises(ValueError):
                DelayLattice(bad)
