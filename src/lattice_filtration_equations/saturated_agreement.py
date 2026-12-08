"""CXLII: the full saturated integral kernel of composed lattice guards.

Integer column operations construct a unimodular chart. Verification uses
annihilation, exact determinant, and independent rational rank checks,
not replay of the construction algorithm.
"""
from dataclasses import dataclass
from fractions import Fraction as F

from sympy import Matrix

from .dual_examples import determinant, inverse
from .guarded_composition import GuardedComposition, _replacement
from .transformations import Lattice, LatticeMap, matmul, transpose


def _integer_rows(rows, n):
    if type(n) is not int or n < 1:
        raise ValueError("Expected positive ambient rank")
    rows = tuple(tuple(row) for row in rows)
    if any(len(row) != n or any(type(x) not in (int, F) or F(x).denominator != 1
                               for x in row) for row in rows):
        raise ValueError("Expected integral detector rows")
    return tuple(tuple(int(x) for x in row) for row in rows)


def _bezout(a, b):
    """Return positive gcd and signed Bezout coefficients for a,b."""
    r, s = abs(a), abs(b)
    u, v, p, q = 1, 0, 0, 1
    while s:
        k = r // s
        r, s = s, r-k*s
        u, p = p, u-k*p
        v, q = q, v-k*q
    return r, u if a >= 0 else -u, v if b >= 0 else -v


def _chart(rows, n):
    """Process rows on the current active kernel columns.

    For a nonzero row on k active columns, reduce it to one gcd pivot by
    unimodular two-column operations; retire that pivot. Earlier rows
    remain zero on the active columns. Return kernel columns first.
    """
    columns = [[int(i == j) for i in range(n)] for j in range(n)]
    k = n
    for row in rows:
        values = [sum(a*b for a, b in zip(row, col)) for col in columns[:k]]
        pivot = next((i for i, a in enumerate(values) if a), None)
        if pivot is None:
            continue
        columns[0], columns[pivot] = columns[pivot], columns[0]
        values[0], values[pivot] = values[pivot], values[0]
        for j in range(1, k):
            a, b = values[0], values[j]
            if not b:
                continue
            g, u, v = _bezout(a, b)
            x, y = columns[0], columns[j]
            columns[0] = [u*i+v*t for i, t in zip(x, y)]
            columns[j] = [-(b//g)*i+(a//g)*t for i, t in zip(x, y)]
            values[0], values[j] = g, 0
        columns[0], columns[k-1] = columns[k-1], columns[0]
        k -= 1
    return tuple(tuple(row) for row in zip(*columns)), k


@dataclass(frozen=True)
class IntegralKernel:
    """Full integer kernel in a supplied ambient coefficient chart.

    The first k columns of basis span the kernel. A full integral basis
    of determinant +/-1 proves that no finite-index points are missing.
    Rank zero is represented by n empty rows, not a rank-zero Lattice.
    """
    rows: tuple
    basis: tuple
    rank: int

    @property
    def ambient_rank(self):
        return len(self.basis)

    @property
    def columns(self):
        return tuple(row[:self.rank] for row in self.basis)

    def verify(self):
        try:
            n, k = self.ambient_rank, self.rank
            if (type(k) is not int or not 0 <= k <= n or n < 1
                    or type(self.rows) is not tuple
                    or type(self.basis) is not tuple
                    or any(type(row) is not tuple or len(row) != n
                           or any(type(x) is not int for x in row)
                           for row in self.rows + self.basis)):
                return False
            if abs(determinant(self.basis)) != 1:
                return False
            if any(sum(a*b for a, b in zip(row, col)) != 0
                   for row in self.rows for col in zip(*self.columns)):
                return False
            # This independent rational rank computation establishes
            # that the complementary columns have independent images.
            r = Matrix(self.rows).rank() if self.rows else 0
            return r == n-k
        except (ValueError, TypeError, AttributeError, ArithmeticError, IndexError):
            return False

    def coordinates(self, vector):
        """Return unique integral kernel coordinates or reject a nonmember."""
        if not self.verify():
            raise ValueError("Invalid kernel certificate")
        x = tuple(vector)
        if len(x) != self.ambient_rank or any(type(a) is not int for a in x):
            raise ValueError("Expected integer coefficient vector")
        z = tuple(sum(a*b for a, b in zip(row, x)) for row in inverse(self.basis))
        if any(z[self.rank:]):
            raise ValueError("Vector outside the common kernel")
        if any(a.denominator != 1 for a in z):
            raise ArithmeticError("Unimodular inverse was not integral")
        return tuple(int(a) for a in z[:self.rank])


def integral_kernel(rows, ambient_rank):
    """Construct an exact saturated kernel of integral homogeneous rows.

    This is classical integer elimination, not a new normal-form
    algorithm. No polynomial bit-complexity or size bound is claimed.
    """
    rows = _integer_rows(rows, ambient_rank)
    basis, rank = _chart(rows, ambient_rank)
    result = IntegralKernel(rows, basis, rank)
    if not result.verify():
        raise ArithmeticError("Integral kernel certificate failed")
    return result


def _rows(composition):
    return _integer_rows((row for guard in composition.guards for row in guard.matrix),
                         composition.replacement.source.rank)


@dataclass(frozen=True)
class SaturatedAgreementDomain:
    """Full common guard kernel, not necessarily final-matrix equalizer."""
    composition: GuardedComposition
    kernel: IntegralKernel
    inclusion: LatticeMap | None

    @property
    def rank(self):
        return self.kernel.rank

    def verify(self):
        try:
            c, k, j = self.composition, self.kernel, self.inclusion
            if (type(c) is not GuardedComposition or not c.verify()
                    or type(k) is not IntegralKernel or not k.verify()
                    or k.ambient_rank != c.replacement.source.rank
                    or k.rows != _rows(c)):
                return False
            if not k.rank:
                return j is None
            if (type(j) is not LatticeMap or j.target != c.replacement.source
                    or j.matrix != k.columns or j.source.rank != k.rank
                    or not j.is_isometric_embedding):
                return False
            c.restricted_map(j)
            return True
        except (ValueError, TypeError, AttributeError, ArithmeticError, IndexError,
                NotImplementedError):
            return False

    def restricted_map(self):
        if not self.verify() or self.inclusion is None:
            raise ValueError("Expected a verified positive-rank kernel domain")
        return self.composition.restricted_map(self.inclusion)


def saturated_agreement_domain(composition):
    """Construct the largest sublattice satisfying every pulled-back guard."""
    if type(composition) is not GuardedComposition or not composition.verify():
        raise ValueError("Expected a verified guarded composition")
    source = composition.replacement.source
    k = integral_kernel(_rows(composition), source.rank)
    entry = None
    if k.rank:
        used = {source.name, composition.replacement.target.name}
        for step in composition.steps:
            e = _replacement(step)
            used.update((e.source.name, e.target.name))
        name = "K"
        while name in used:
            name = "_" + name
        j = k.columns
        gram = matmul(transpose(j), matmul(source.gram, j))
        entry = LatticeMap(Lattice(name, gram), source, j)
    result = SaturatedAgreementDomain(composition, k, entry)
    if not result.verify():
        raise ArithmeticError("Saturated agreement certificate failed")
    return result


def main():
    from .composed_block_guards import worked_example, maximal_block_domain
    from .symbolic_maps import prove_equal
    from .transformations import TransformationDiagram

    c = worked_example()
    d = saturated_agreement_domain(c)
    assert d.rank == 2 and maximal_block_domain(c).rank == 1
    print("Whole-block rank:", maximal_block_domain(c).rank)
    print("Saturated kernel rank:", d.rank)
    print("Kernel columns:", d.kernel.columns)
    print("Induced Gram:", d.inclusion.source.gram)
    assert prove_equal(*c.restricted_expressions(d.inclusion))
    diagram = TransformationDiagram((d.inclusion, c.replacement, d.restricted_map()))
    C, I = diagram.C, diagram.I
    a, b, t = d.inclusion.source.name, d.inclusion.target.name, c.replacement.target.name
    assert diagram.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                  C(a)*(C(b)+I)*C(t))
    print("Verified restricted symbolic and category equations")


if __name__ == "__main__":
    main()
