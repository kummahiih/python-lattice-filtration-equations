"""Reusable exact structural lemmas for factored Euclidean Gram data.

Basis labels do not imply orthogonality. These helpers explicitly
separate coefficient support, certified metric zeros and projection.
Rational inputs are integers or Fraction values, not floats.
"""
from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction


def _exact(value):
    if type(value) not in (int, Fraction):
        raise TypeError("expected an exact integer or Fraction")
    return native_fraction(value)


def weighted_dot(left, right):
    """Sparse inner product; keys are feature labels, values exact weights."""
    return sum((_exact(left[k]) * _exact(right[k])
                for k in left.keys() & right.keys()), Fraction(0))


@dataclass(frozen=True)
class CoordinateSplit:
    """A verified orthogonal partition of named basis coordinates."""
    blocks: tuple
    rank: int
    cross_pairs_checked: int


def certify_factor_split(rows, blocks):
    """Check a proposed orthogonal basis split from weighted factor rows.

    Only rows sharing a feature can have a nonzero cross term.
    Check those across different proposed blocks using signed weights.
    This is also a split for any positive diagonal regularizer, which
    does not affect cross terms. No Gram matrix is formed.
    """
    blocks = tuple(tuple(block) for block in blocks)
    seq = tuple(row for block in blocks for row in block)
    if any(not block for block in blocks) or len(seq) != len(rows) or set(seq) != set(rows):
        raise ValueError("blocks must partition all basis labels exactly once")
    block_of = {row:i for i, block in enumerate(blocks) for row in block}
    position = {row:i for i,row in enumerate(seq)}
    seen = set()
    feature_rows = {}
    for row in seq:
        for feature, weight in rows[row].items():
            if _exact(weight):
                earlier = feature_rows.setdefault(feature, [])
                for other in earlier:
                    if block_of[row] != block_of[other]:
                        seen.add((position[other],position[row]))
                earlier.append(row)
    for i, j in sorted(seen):
        if weighted_dot(rows[seq[i]],rows[seq[j]]):
            raise ValueError(f"nonzero cross term for rows {seq[i]!r}, {seq[j]!r}")
    return CoordinateSplit(blocks,len(seq),len(seen))


def spd_determinant(matrix):
    """Exact determinant by positive pivots; empty determinant is one."""
    a = [list(map(_exact,row)) for row in matrix]
    if any(len(row)!=len(a) for row in a):
        raise ValueError("Gram block must be square")
    if any(a[i][j]!=a[j][i] for i in range(len(a)) for j in range(i)):
        raise ValueError("Gram block must be symmetric")
    det = Fraction(1)
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            raise ValueError("Gram block must be positive definite")
        det *= pivot
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j] -= a[i][k]*a[k][j]/pivot
    return det


@dataclass(frozen=True)
class BlockInvariants:
    rank: int
    gram_determinant: Fraction

    @property
    def covolume_squared(self):
        return self.gram_determinant

    @property
    def dual_gram_determinant(self):
        return 1/self.gram_determinant


def orthogonal_block_invariants(repeated_blocks):
    """Rank and determinants from repeated, already orthogonal Gram blocks.

    Each entry is (explicit local block, multiplicity). Only one
    determinant is computed per supplied block type. This operates on
    an orthogonal direct sum; it does not certify that an unrelated
    ambient Gram has that split. Use certify_factor_split if needed.
    """
    rank = 0
    det = Fraction(1)
    for block, count in repeated_blocks:
        if type(count) is not int or count < 0:
            raise ValueError("block multiplicities must be nonnegative integers")
        if count:
            block = tuple(block)
            rank += len(block)*count
            det *= spd_determinant(block)**count
    return BlockInvariants(rank,det)


class ProjectedMetric:
    """Lazy Gram oracle for a positive definite metric in a named basis."""

    def __init__(self, entry):
        self._entry = entry
        self._cache = {}

    def entry(self, i, j):
        # Equality and hashing suffice for basis labels; no ordering needed.
        key = frozenset((i,j))
        if key not in self._cache:
            self._cache[key] = _exact(self._entry(i,j))
        return self._cache[key]

    def project_away(self, row):
        """Return the quotient metric and the eliminated positive pivot.

        The input oracle must be symmetric positive definite, and the
        eliminated label must be a surviving basis coordinate; its span
        is therefore primitive. The output oracle rejects that label.
        """
        p = self.entry(row,row)
        if p <= 0:
            raise ValueError("expected a positive projection pivot")

        def projected(i,j):
            if row in (i,j):
                raise ValueError("eliminated row is not a quotient coordinate")
            return self.entry(i,j)-self.entry(i,row)*self.entry(row,j)/p

        return ProjectedMetric(projected),p

    def restrict(self, rows):
        rows = tuple(rows)
        if len(set(rows))!=len(rows):
            raise ValueError("metric query rows must be distinct")
        return tuple(tuple(self.entry(i,j) for j in rows) for i in rows)
