"""XC: certified integral orthogonal splits and factored direct sums.

An integral split is stronger than orthogonality in rational space.
Coordinates of supplied bases are rows; typed maps act on columns.
The compact sum stores repetitions without expanding its Gram matrix.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property
from math import prod

from .advanced_examples import matmul, transpose
from .dual_examples import determinant, restricted_gram
from .transformations import (Lattice, LatticeMap, TransformationDiagram,
                              change_basis, exact_matrix, identity_matrix,
                              map_sum)


@dataclass(frozen=True)
class OrthogonalSplit:
    """An isometric unimodular frame with specified orthogonal blocks."""
    basis_change: LatticeMap
    components: tuple
    inclusions: tuple
    retractions: tuple

    @property
    def ambient(self):
        return self.basis_change.target

    @property
    def projectors(self):
        return tuple(r.then(i) for i, r in zip(self.inclusions, self.retractions))

    def verify(self):
        try:
            a = self.ambient
            b = self.basis_change
            if (type(b) is not LatticeMap
                    or any(type(x) is not tuple for x in (self.components,self.inclusions,self.retractions))
                    or any(type(c) is not Lattice for c in self.components)
                    or any(type(m) is not LatticeMap for m in self.inclusions+self.retractions)
                    or not self.components
                    or len(self.components) != len(self.inclusions)
                    or len(self.components) != len(self.retractions)
                    or sum(c.rank for c in self.components) != a.rank
                    or not b.is_isometric_isomorphism):
                return False
            offset = 0
            for c, i, r in zip(self.components, self.inclusions, self.retractions):
                if (i.source != c or i.target != a or r.source != a or r.target != c
                        or not i.is_isometric_embedding
                        or i.matrix != tuple(row[offset:offset+c.rank] for row in b.matrix)):
                    return False
                offset += c.rank
            for j, i in enumerate(self.inclusions):
                for k, r in enumerate(self.retractions):
                    expected = (identity_matrix(i.source.rank) if j == k else
                                tuple((0,) * i.source.rank for _ in range(r.target.rank)))
                    if i.then(r).matrix != expected:
                        return False
            ps = self.projectors
            return (map_sum(*ps) == LatticeMap.identity(a)
                    and all(matmul(transpose(p.matrix), a.gram) == matmul(a.gram, p.matrix)
                            for p in ps)
                    and prod(c.det_squared for c in self.components) == a.det_squared)
        except (ValueError, TypeError, AttributeError, IndexError):
            return False

    def as_equation(self):
        """A fan-in of typed inclusions, not graph addition of vectors."""
        if not self.verify():
            raise ValueError("Invalid orthogonal split")
        diagram = TransformationDiagram(self.inclusions)
        term = diagram.C(*(c.name for c in self.components)) * diagram.C(self.ambient.name)
        if not diagram.check_term(term):
            raise ArithmeticError("Untyped inclusion equation")
        return diagram, term


def orthogonal_split(lattice, bases):
    """Certify supplied nonempty groups of coefficient rows.

    The concatenated basis must be integral unimodular and the Gram
    cross-block entries must vanish. No search for a different frame.
    """
    if not isinstance(lattice, Lattice):
        raise TypeError("Expected a Lattice")
    groups = tuple(tuple(tuple(row) for row in group) for group in bases)
    if not groups or any(not group for group in groups):
        raise ValueError("Expected nonempty basis groups")
    n = lattice.rank
    rows = exact_matrix(tuple(row for group in groups for row in group), n, n)
    if any(v.denominator != 1 for row in rows for v in row) or abs(determinant(rows)) != 1:
        raise ValueError("Expected an integral unimodular combined basis")
    b = change_basis(lattice, transpose(rows), lattice.name + "-split")
    g = b.source.gram
    owners = tuple(k for k, group in enumerate(groups) for _ in group)
    if any(g[i][j] for i in range(n) for j in range(n) if owners[i] != owners[j]):
        raise ValueError("Basis groups are not mutually orthogonal")
    inv = b.inverse().matrix
    components, inclusions, retractions = [], [], []
    offset = 0
    for k, group in enumerate(groups):
        end = offset + len(group)
        c = Lattice(f"{lattice.name}-part-{k+1}",
                    tuple(row[offset:end] for row in g[offset:end]))
        components.append(c)
        inclusions.append(LatticeMap(c, lattice, tuple(row[offset:end] for row in b.matrix)))
        retractions.append(LatticeMap(lattice, c, inv[offset:end]))
        offset = end
    result = OrthogonalSplit(b, tuple(components), tuple(inclusions), tuple(retractions))
    if not result.verify():
        raise ArithmeticError("Orthogonal split certificate failed")
    return result


def coordinate_blocks(lattice):
    """Finest orthogonal partition of the *given coordinate axes*.

    Nonzero off-diagonal entries are edges; components can only be
    separated if no such edge joins them. This is basis dependent.
    """
    if not isinstance(lattice, Lattice):
        raise TypeError("Expected a Lattice")
    n = lattice.rank
    unseen = set(range(n))
    groups = []
    for i in range(n):
        if i not in unseen:
            continue
        unseen.remove(i)
        pending = [i]
        block = []
        while pending:
            j = pending.pop()
            block.append(j)
            neighbors = {k for k in unseen if lattice.gram[j][k]}
            unseen.difference_update(neighbors)
            pending.extend(neighbors)
        groups.append(tuple(sorted(block)))
    return tuple(groups)


def orthogonal_components(lattice):
    """Certificate for coordinate blocks only, not intrinsic indecomposability."""
    units = identity_matrix(lattice.rank)
    return orthogonal_split(lattice, tuple(tuple(units[i] for i in block)
                                           for block in coordinate_blocks(lattice)))


@dataclass(frozen=True)
class OrthogonalSum:
    """Ordered runs (Lattice, positive multiplicity), representing direct sums.

    Rank, determinant factors, individual Gram entries, dual and sparse
    quadratic forms need no expanded matrix. Dense output and determinant
    expansion have explicit budgets.
    """
    runs: tuple

    def __post_init__(self):
        runs = tuple(tuple(run) for run in self.runs)
        if not runs or any(len(run) != 2 or not isinstance(run[0], Lattice)
                           or type(run[1]) is not int or run[1] < 1 for run in runs):
            raise ValueError("Expected nonempty (Lattice, positive integer count) runs")
        object.__setattr__(self, "runs", runs)

    @cached_property
    def rank(self):
        return sum(c.rank * count for c, count in self.runs)

    @cached_property
    def determinant_factors(self):
        """Pairs (squared covolume, exponent), without exponent expansion."""
        return tuple((c.det_squared, count) for c, count in self.runs)

    def det_squared(self, *, max_bits=1_000_000):
        """Expand exact rational determinant subject to a conservative bit budget."""
        if type(max_bits) is not int or max_bits < 1:
            raise ValueError("Expected a positive bit budget")
        bound = 1 + sum(count * max(d.numerator.bit_length(), d.denominator.bit_length())
                        for d, count in self.determinant_factors if d != 1)
        if bound > max_bits:
            raise ValueError("Determinant expansion exceeds bit budget")
        return prod((d ** count for d, count in self.determinant_factors if d != 1), start=F(1))

    def _locate(self, index):
        if type(index) is not int or not 0 <= index < self.rank:
            raise IndexError("Coordinate out of range")
        for run, (c, count) in enumerate(self.runs):
            width = c.rank * count
            if index < width:
                copy, local = divmod(index, c.rank)
                return run, copy, local
            index -= width
        raise ArithmeticError("Unreachable coordinate")

    def gram_entry(self, i, j):
        a, b, x = self._locate(i)
        c, d, y = self._locate(j)
        return self.runs[a][0].gram[x][y] if (a, b) == (c, d) else F(0)

    def sparse_norm_squared(self, coordinates):
        """Exact norm from a mapping of global coordinate indices to integers."""
        blocks = {}
        for index, value in coordinates.items():
            a, b, x = self._locate(index)
            if type(value) not in (int, F) or F(value).denominator != 1:
                raise ValueError("Expected integral sparse coordinates")
            if value:
                blocks.setdefault((a, b), {})[x] = F(value)
        return sum((u * self.runs[a][0].gram[i][j] * v
                    for (a, _), block in blocks.items()
                    for i, u in block.items() for j, v in block.items()), F(0))

    def dual(self):
        return OrthogonalSum(tuple((c.dual(), count) for c, count in self.runs))

    def materialize(self, *, name="orthogonal-sum", max_entries=4096):
        """Construct a dense Lattice only when the explicit entry budget allows."""
        if type(max_entries) is not int or max_entries < 1:
            raise ValueError("Expected a positive entry budget")
        if self.rank ** 2 > max_entries:
            raise ValueError("Dense Gram exceeds entry budget")
        return Lattice(name, tuple(tuple(self.gram_entry(i, j) for j in range(self.rank))
                                   for i in range(self.rank)))


def orthogonal_sum(*lattices):
    """A factored sum of explicitly supplied component lattices."""
    return OrthogonalSum(tuple((c, 1) for c in lattices))


def main():
    a = Lattice("A", ((1, 1), (1, 2)))
    split = orthogonal_split(a, (((1, 0),), ((-1, 1),)))
    print("coordinate blocks:", coordinate_blocks(a))
    print("verified oblique split:", split.verify())
    print("inclusion equation:", split.as_equation()[1])
    s = OrthogonalSum(((Lattice("H", ((2, 1), (1, 2))), 10**9),))
    print("factored rank:", s.rank, "determinant factors:", s.determinant_factors)
    assert split.verify() and s.sparse_norm_squared({0: 1, 1: -1}) == 2


if __name__ == "__main__":
    main()
