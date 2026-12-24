"""CCXVI: exact finite glue transport for specified finite-index inclusions.

Matrices are coefficient-column maps. A basis of an enlargement is
expressed in block coordinates, so it can have rational entries. The
metric on the enlargement is induced, not chosen independently.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product
from math import lcm

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from .advanced_examples import matmul, transpose
from .dual_examples import determinant, inverse, rational_filtration
from .full_sections import section_sum
from .transformations import (Lattice, LatticeMap, TransformationDiagram,
                              exact_matrix, identity_matrix)


def _integral(matrix):
    return all(x.denominator == 1 for row in matrix for x in row)


def _mod_action(matrix, vector, d):
    return tuple(int(sum(a * b for a, b in zip(row, vector))) % d for row in matrix)


def _primes(d):
    """Distinct primes dividing a positive denominator (small-input trial division)."""
    p = 2
    while p * p <= d:
        if d % p == 0:
            yield p
            while d % p == 0:
                d //= p
        p += 1
    if d > 1:
        yield d


def _primary_part(code, d, p):
    """Elements killed by the full p-power in d, in the original coordinates."""
    power = 1
    while d % p == 0:
        power *= p
        d //= p
    modulus = d * power
    return frozenset(x for x in code if all(power * a % modulus == 0 for a in x))


@dataclass(frozen=True)
class Enlargement:
    """An isometric full-rank integral embedding M → L, with fixed charts."""
    inclusion: LatticeMap

    def __post_init__(self):
        a = self.inclusion
        if (type(a) is not LatticeMap or a.source.rank != a.target.rank
                or not a.is_isometric_embedding):
            raise ValueError("Expected an isometric full-rank inclusion")
        if a.source.det_squared != self.index**2 * a.target.det_squared:
            raise ArithmeticError("Squared-index correction failed")

    @classmethod
    def from_basis(cls, block, name, basis):
        """Columns of a rational L-basis in the block basis."""
        b = exact_matrix(basis, block.rank, block.rank)
        if not determinant(b):
            raise ValueError("Enlargement basis must be invertible")
        a = inverse(b)
        if not _integral(a):
            raise ValueError("Basis does not contain the block sum")
        enlarged = Lattice(name, matmul(transpose(b), matmul(block.gram, b)))
        return cls(LatticeMap(block, enlarged, a))

    @classmethod
    def from_generators(cls, block, name, d, generators):
        """Adjoin vectors g/d (g supplied as integer rows) using column HNF."""
        if type(d) is not int or d < 1:
            raise ValueError("Denominator must be a positive integer")
        rows = tuple(tuple(g) for g in generators)
        n = block.rank
        if any(len(g) != n or any(type(a) is not int for a in g) for g in rows):
            raise ValueError("Expected integer numerator vectors")
        cols = [[d * int(i == j) for j in range(n)] +
                [g[i] % d for g in rows] for i in range(n)]
        h = hermite_normal_form(Matrix(cols))
        return cls.from_basis(block, name, tuple(tuple(Fraction(int(a), d) for a in row)
                                                  for row in h.tolist()))

    @property
    def block(self):
        return self.inclusion.source

    @property
    def lattice(self):
        return self.inclusion.target

    @property
    def basis(self):
        return inverse(self.inclusion.matrix)

    @property
    def index(self):
        return int(abs(determinant(self.inclusion.matrix)))

    @property
    def denominator(self):
        return lcm(*(x.denominator for row in self.basis for x in row))

    def glue(self, d=None, *, max_order=100_000):
        """Enumerate the embedded subgroup by generator addition, not the ambient box."""
        if d is None:
            d = self.denominator
        if type(d) is not int or d <= 0 or d % self.denominator:
            raise ValueError("Denominator must clear the enlargement")
        if type(max_order) is not int or max_order <= 0 or self.index > max_order:
            raise ValueError("Glue enumeration exceeds the supplied order limit")
        gens = tuple(tuple(int(d * a) % d for a in col) for col in transpose(self.basis))
        zero = (0,) * self.block.rank
        seen = {zero}
        pending = deque([zero])
        while pending:
            x = pending.popleft()
            for g in gens:
                y = tuple((a + b) % d for a, b in zip(x, g))
                if y not in seen:
                    if len(seen) >= max_order:
                        raise ValueError("Glue order limit exceeded")
                    seen.add(y)
                    pending.append(y)
        if len(seen) != self.index:
            raise ArithmeticError("Glue order disagrees with relative determinant")
        return frozenset(seen)


@dataclass(frozen=True)
class GlueTransport:
    source: Enlargement
    target: Enlargement
    block_map: LatticeMap
    denominator: int
    source_glue: frozenset
    target_glue: frozenset
    image_glue: frozenset
    forward_matrix: tuple
    reverse_matrix: tuple
    failed_primes: tuple

    @property
    def preserves(self):
        return self.image_glue <= self.target_glue

    @property
    def onto(self):
        return self.image_glue == self.target_glue

    @property
    def extension(self):
        if not self.preserves:
            return None
        return LatticeMap(self.source.lattice, self.target.lattice, self.forward_matrix)

    def diagram(self):
        """Typed inclusion square, only if the top rational map is integral."""
        if self.extension is None:
            raise ValueError("No integral extension arrow")
        if len({self.source.block.name, self.source.lattice.name,
                self.target.block.name, self.target.lattice.name}) != 4:
            raise ValueError("The square requires four distinct object labels")
        return TransformationDiagram((self.source.inclusion, self.target.inclusion,
                                      self.block_map, self.extension))


def glue_transport(source, target, block_map, d=None, *, max_order=100_000):
    """Compare embedded glue and direct basis transport in both directions."""
    if (type(block_map) is not LatticeMap or block_map.source != source.block
            or block_map.target != target.block or not block_map.is_isometric_isomorphism):
        raise ValueError("Expected an isometric isomorphism of the specified block sums")
    if d is None:
        d = lcm(source.denominator, target.denominator)
    h, k = source.glue(d, max_order=max_order), target.glue(d, max_order=max_order)
    image = frozenset(_mod_action(block_map.matrix, x, d) for x in h)
    if len(image) != len(h):
        raise ArithmeticError("Induced map must be injective")
    a = matmul(target.inclusion.matrix, matmul(block_map.matrix, source.basis))
    b = matmul(source.inclusion.matrix, matmul(block_map.inverse().matrix, target.basis))
    failures = tuple(p for p in _primes(d) if _primary_part(image, d, p) != _primary_part(k, d, p))
    if ((image <= k) != _integral(a) or (k <= image) != _integral(b)
            or (image == k) != (not failures)):
        raise ArithmeticError("Independent finite and basis transport tests disagree")
    return GlueTransport(source, target, block_map, d, h, k, image, a, b, failures)


def signed_permutations(source, target):
    """Isometries among rank-one signed permutations, not general lattice isometries."""
    if source.rank != target.rank:
        raise ValueError("Expected equal ranks")
    n = source.rank
    for perm in permutations(range(n)):
        for signs in product((-1, 1), repeat=n):
            matrix = tuple(tuple(signs[j] if i == perm[j] else 0 for j in range(n))
                           for i in range(n))
            f = LatticeMap(source, target, matrix)
            if f.is_isometric_isomorphism:
                yield f


def stage_glue(enlargement, span, d=None, *, max_order=100_000):
    """H intersect pi(M intersect W); span is supplied as integer rows.

    A Hermite chart for the section plus dM detects membership modulo d
    even when the given spanning vectors were not primitive.
    """
    if d is None:
        d = enlargement.denominator
    code = enlargement.glue(d, max_order=max_order)
    m = enlargement.block
    section = section_sum(m.gram, span, ()).left
    n = m.rank
    cols = [[d * int(i == j) for j in range(n)] +
            [v[i] for v in section.basis] for i in range(n)]
    h = hermite_normal_form(Matrix(cols))
    chart_inv = inverse(tuple(tuple(int(x) for x in row) for row in h.tolist()))
    return frozenset(x for x in code
                     if all(sum(a*b for a, b in zip(row, x)).denominator == 1
                            for row in chart_inv))


def canonical_ranks(enlargement):
    """Recompute via the existing supported-shape rational solver."""
    return tuple(s.rank for s in rational_filtration(enlargement.lattice.gram))


def main():
    m = Lattice("M", identity_matrix(2))
    n = Lattice("N", identity_matrix(2))
    x = Enlargement.from_generators(m, "L", 2, [(1, 0)])
    y = Enlargement.from_generators(n, "L'", 2, [(0, 1)])
    sign = LatticeMap(m, m, ((-1, 0), (0, 1)))
    swap = LatticeMap(m, n, ((0, 1), (1, 0)))
    bad = LatticeMap(m, m, swap.matrix)
    print("case | order | preserves | onto | obstructing primes")
    for label, src, dst, f in (("sign", x, x, sign), ("swap self", x, x, bad),
                                ("swap transport", x, y, swap)):
        t = glue_transport(src, dst, f)
        print(label, src.index, t.preserves, t.onto, t.failed_primes, sep=" | ")
    for vector in ((1, 0), (1, 2)):
        z = Enlargement.from_generators(m, "Z", 7, [vector])
        count = sum(glue_transport(z, z, f).onto for f in signed_permutations(m, m))
        print(vector, z.index, z.lattice.det_squared, canonical_ranks(z), count)


if __name__ == "__main__":
    main()
