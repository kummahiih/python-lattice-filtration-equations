"""Small independent check of candidate masks directly in site coordinates.
The mask search uses no construction rules or numerical amplitudes.
"""
import unittest
from cmath import exp
from math import comb, pi, prod, sin
from collections import Counter
from itertools import product

from sympy import Matrix

from lattice_filtration_equations.quantum_supports import MinimumSupports
from lattice_filtration_equations.semantics import context_equal


def coordinates(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def candidates(a, b):
    """Apply the three necessary tests in the paper before lag tests."""
    w, n = 2*b + 1, 30*(3*b+2)
    ring = (1 << n) - 1
    u0 = sum(1 << x for x in range(3, n, 6))
    v0 = sum(1 << x for x in range(5, n, 10) if x % 3)
    v = v0
    while v:
        v = (v - 1) & v0
        if v.bit_count() < w or v & ((v << 10) | (v >> (n-10))):
            continue
        neighborhood = v
        for _ in range(2*a):
            neighborhood |= ((neighborhood << 1) | (neighborhood >> 1)
                             | (neighborhood << (n-1)) | (neighborhood >> (n-1))) & ring
        possible = u0 & ~neighborhood
        if possible.bit_count() < w:
            continue
        # The number of cyclic runs of U equals the number of gaps in V
        # intersecting U. Use bit intervals, without classifying the gaps.
        points = list(coordinates(v))
        gaps = [((1 << y) - (1 << x)) & possible for x, y in zip(points, points[1:])]
        gaps.append(~((1 << points[-1]) - (1 << points[0])) & possible)
        occupied = [g for g in gaps if g]
        if len(occupied) < w:
            continue
        u = possible
        while u:
            if sum(bool(u & g) for g in occupied) >= w:
                yield u, v
            u = (u-1) & possible


def check_masks(a, b):
    """Reject any nonempty self-lag with at most 4b+1 contributing terms."""
    n = 30*(3*b+2)
    checked = 0
    accepted = []
    order = [h for h in (12, 6, 18, 10) if h <= 2*a]
    reject = Counter()
    for u, v in candidates(a, b):
        checked += 1
        for h in order:
            mask = v if h == 10 else u
            hits = (mask & ((mask << h) | (mask >> (n-h)))).bit_count()
            if 0 < hits <= 4*b+1:
                reject[h] += 1
                break
        else:
            mask = u | v
            if any(mask & ((mask << h) | (mask >> (n-h))) for h in range(1, 2*a+1)):
                raise ArithmeticError("lag tests inconclusive")
            accepted.append((u, v))
    return checked, reject, accepted


def lattice_witnesses(a, b, pairs):
    """Check all actual V units and all cyclic U swaps by membership.
    One U unit plus adjacent U swaps generates the full U lattice.
    If no U units are required, constant U weight is an upper bound.
    """
    n = 30*(3*b+2)
    supports = {u | v for u, v in pairs}
    units = {i for m in supports for i in coordinates(m) if m ^ (1 << i) in supports}
    swaps = {i for m in supports for i in coordinates(m)
             if i % 6 == 3 and not m >> ((i+6) % n) & 1
             and m ^ (1 << i) ^ (1 << ((i+6) % n)) in supports}
    u_sites = set(range(3, n, 6))
    v_sites = {x for x in range(5, n, 10) if x % 3}
    if swaps != u_sites or not v_sites <= units:
        raise ArithmeticError("missing lattice generator")
    if a < 9:
        if not units & u_sites:
            raise ArithmeticError("missing U unit")
    elif {u.bit_count() for u, _ in pairs} != {2*b+1}:
        raise ArithmeticError("variable U size")
    return len(units & u_sites), len(units & v_sites), len(swaps)


def encode(row):
    return sum(1 << x for x in row)


def component_sizes(rows):
    # The face poset is ordered by inclusion. A cover drops a single site.
    unseen = set(rows)
    result = Counter()
    sites = set().union(*unseen)
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            row = stack.pop()
            size += 1
            for x in sites:
                neighbor = row ^ {x}
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    stack.append(neighbor)
        result[size] += 1
    return result


def law(sites, n):
    mass = {x: 1 / prod(abs(sin(pi*(x-y)/n)) for y in sites if y != x)
            for x in sites}
    return {x: mass[x]/sum(p for y, p in mass.items() if (x % 6 == 3) == (y % 6 == 3)) for x in sites}


def gram(basis):
    rows = [{i: 1} if j is None else {i: 1, j: -1} for i, j in basis]
    return Matrix([[sum(c * y.get(k, 0) for k, c in x.items()) for y in rows] for x in rows])


class QuantumSupportTests(unittest.TestCase):
    def test_direct_masks(self):
        for b, a in product((1, 2), (7, 8, 9)):
            model = MinimumSupports(a, b)
            count, rejected, pairs = check_masks(a, b)
            detail = (a, b)
            self.assertEqual(count, {(1, 7): 4725, (2, 7): 113400}.get(
                (b, a), 465 if b == 1 else 2232), detail)
            self.assertEqual(count - sum(rejected.values()), len(pairs))
            rows = set(model.supports())
            self.assertEqual({encode(s) for s in rows}, {u | v for u, v in pairs}, detail)
            self.assertEqual(len(rows), model.size_polynomial(1))
            self.assertEqual(len(rows), sum(1 for _ in model.supports()))
            self.assertEqual(sum(component_sizes(rows).values()), model.size_polynomial(-1))
            hist = Counter(len(r)-4*b-2 for r in rows)
            self.assertEqual(dict(hist), {k: v for k, v in enumerate(model.face_counts()) if v})
            lattice_witnesses(a, b, pairs)
            for r in rows:
                runs = model.runs(r)
                self.assertEqual(len(runs), 4*b+2)
                self.assertEqual(frozenset().union(*runs), r)
                self.assertTrue(all(1 <= len(g) <= 2 for g in runs))

    def test_minimal_lattice(self):
        for a, b in product((7, 8, 9), (1, 2, 3)):
            m = MinimumSupports(a, b)
            v = m.v_sites
            w = 2*b + 1
            patterns = [s for s in m.v_patterns() if len(s) == w]
            self.assertEqual(len(patterns), len(v))
            swaps = {(next(iter(s-t)), next(iter(t-s))) for s in patterns for t in patterns
                     if len(s-t) == 1}
            self.assertTrue(all((i, j) in swaps for i, j in zip(v, v[1:] + v[:1])))
            for minimal in (False, True):
                basis = m.basis(minimal=minimal)
                matrix = gram(basis)
                for rank, determinant in m.flag(minimal=minimal):
                    # Basis rows are U followed by V. In the mixed case the
                    # zero-slope V summand is the first filtration stage.
                    if not minimal and a == 9 and rank == 2*m.periods:
                        block = matrix[-rank:, -rank:]
                    else:
                        block = matrix[:rank, :rank]
                    self.assertEqual(block.det(method="domain-ge"), determinant)

    def test_ordinary_equation_partition(self):
        # The evaluator runs on the raw record, including the fixed V bits.
        for a in (7, 8, 9):
            m = MinimumSupports(a, 1)
            for size in (3, 4):
                v = next(s for s in m.v_patterns() if len(s) == size)
                programs = tuple(m.equations(v))
                self.assertEqual(len(programs), m.equation_count(v))
                expected = {(7, 3): 6, (7, 4): 2}.get((a, size), 2 if size == 3 else 1)
                self.assertEqual(len(programs), expected)
                frame = programs[0].frame
                zero = frame.C()

                def hits(row):
                    x = frame.C(*row)
                    return sum(context_equal(p(x), zero) for p in programs)

                rows = set(m.supports(v))
                for row in rows:
                    self.assertEqual(hits(row), 1)
                sample = min(rows, key=lambda s: (len(s), sorted(s)))
                for i in frame.labels:
                    self.assertEqual(hits(sample ^ {i}), int(sample ^ {i} in rows))
                if size == 3:
                    # Three distinct singleton U placements in the same gap.
                    base = frozenset(i for i in sample if i not in (111, 117, 123, 129, 135))
                    triple = [base | {i} for i in (117, 123, 129)]
                    self.assertTrue(all(r in rows for r in triple))
                    x, y, z = triple
                    self.assertEqual(hits((x & y) | (x & z) | (y & z)), 0)

    def test_moments(self):
        # Floating point is only a cross-check. The general proof is by
        # interpolation and positive combinations of two minimal laws.
        for a in (7, 8, 9):
            m = MinimumSupports(a, 1)
            for row in m.supports():
                runs = m.runs(row)
                ends = [law([g[i] for g in runs], m.levels) for i in (0, -1)]
                weights = {x: sum(p.get(x, 0) for p in ends)/2 for x in row}
                self.assertTrue(min(weights.values()) > 0)
                for d in range(-2, 3):
                    delta = sum((1 if x % 6 == 3 else -1) * p * exp(2j*pi*d*x/m.levels)
                                for x, p in weights.items())
                    self.assertLess(abs(delta), 1e-12)

    def test_affine_coordinates(self):
        for a in (7, 8, 9):
            m = MinimumSupports(a, 1)
            code = m.affine_equation()
            roots = {code.encode(row) for row in m.supports()}
            self.assertEqual(len(roots), m.size_polynomial(1))
            self.assertEqual({code.decode(r) for r in roots}, set(m.supports()))
            self.assertGreaterEqual(len(code.columns), 8*m.periods - (2 if a == 9 else 1))
            frame = code.program.frame
            for bits in (frozenset(), max(roots, key=len), frozenset({1}),
                         frozenset({0, 2}), frozenset(frame.labels)):
                self.assertEqual(context_equal(code.program(frame.C(*bits)), frame.C()),
                                 bits in roots)
            with self.assertRaises(ValueError):
                code.encode({5, 55, 95})

    def test_pattern_pair_sums(self):
        for b in range(1, 7):
            m = MinimumSupports(7, b)
            patterns = list(m.v_patterns())
            # Twice-occurring sites and the union specify the integer sum.
            sums = {(x & y, x | y) for i, x in enumerate(patterns) for y in patterns[i:]}
            self.assertEqual(len(sums), comb(len(patterns)+1, 2))

    def test_same_error_gram(self):
        from fractions import Fraction
        from lattice_filtration_equations.quantum_collision import V, WORDS, probability_bounds

        m = MinimumSupports(7, 1)
        laws = probability_bounds()
        rows = [frozenset(s + V) for s in WORDS]
        for row in rows:
            m.runs(row)
        x, y, z = rows
        changes = Matrix([[int(i in r) - int(i in x) for i in range(150)] for r in (y, z)])
        self.assertEqual(changes * changes.T, Matrix([[6, 4], [4, 6]]))
        vote = (x & y) | (x & z) | (y & z)
        self.assertEqual(vote, frozenset(V + (9, 105, 141)))
        with self.assertRaises(ValueError):
            m.runs(vote)
        # Exact rational enclosures certify the signs. The numerical
        # interpolation below uses complex nodes instead of real sines.
        base = law(WORDS[0] + V, 150)
        for t, bounds, lower in zip(WORDS, laws, ((302, 216, 480),
                                                 (198, 52, 171, 452, 124),
                                                 (193, 122, 107, 445, 131))):
            self.assertEqual(tuple(bounds), t)
            for x, k in zip(t, lower):
                lo, hi = bounds[x]
                self.assertTrue(Fraction(k, 1000) < lo <= hi < Fraction(k+1, 1000))
            if t == WORDS[0]:
                continue
            # Explicit complex Lagrange interpolation on the unit circle.
            def node(x):
                return exp(2j*pi*x/150)

            q = {x: sum(base[i] * (node(x)/node(i))**2 *
                        prod((node(i)-node(j))/(node(x)-node(j)) for j in t if j != x)
                        for i in WORDS[0]) for x in t}
            for x, val in q.items():
                lo, hi = bounds[x]
                self.assertTrue(lo < val.real < hi)
                self.assertLess(abs(val.imag), 1e-12)
            for d in range(-2, 3):
                self.assertAlmostEqual(sum(q[i]*node(i)**d for i in t),
                                       sum(base[i]*node(i)**d for i in V))

    def test_boundary_inputs(self):
        for bad in ((6, 1), (10, 1), (7, 0), (7.0, 1), (8, True)):
            with self.assertRaises(ValueError):
                MinimumSupports(*bad)
        m = MinimumSupports(7, 1)
        for bad in ((), (5, 25, 35), (5, 55, 95), (5, 27, 55, 75, 95, 98),
                    (5, 27, 33, 55, 75, 95, 123), (5, 27, 55, 75, 95, 147)):
            with self.assertRaises(ValueError):
                m.runs(bad)
        self.assertEqual(m.face_counts(), (200, 190, 35))
        self.assertEqual(m.runs((5, 27, 55, 75, 95, 123)),
                         ((5,), (27,), (55,), (75,), (95,), (123,)))
        b = 100
        self.assertEqual(MinimumSupports(7, b).size_polynomial(1), (3*b+2)*17*5**b)


if __name__ == "__main__":
    unittest.main()
