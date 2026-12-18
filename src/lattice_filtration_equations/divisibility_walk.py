"""Divisibility-walk paper companion. Exact, small, labelled examples.

The category term builds a directed arc set. Principal filters on the
integer coordinate lattice recover its unoriented edges. Neither operation
is a Markov step. The diagonal Gram counts outgoing tuples with a common tail.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from math import lcm
from operator import add
from typing import Any

from category_equations import from_operator

from .equations import filtration_equations
from .filtration import Stage, canonical_filtration
from .transformations import Lattice, LatticeMap


def _positive(m):
    if type(m) is not int or m < 1:
        raise ValueError("Expected a positive integer")


def _diagonal(entries):
    return tuple(tuple(v if i == j else 0 for j in range(len(entries)))
                 for i, v in enumerate(entries))


def support(n, m):
    """Labels of a basis for F_m in the lattice on labels 1,...,n."""
    _positive(n)
    _positive(m)
    return frozenset(range(m, n+1, m))


def _stars(n):
    edges = []
    _, _, C = from_operator(lambda i, j: edges.append((i, j)))
    parts = []
    for i in range(1, n//2 + 1):
        multiples = reduce(add, (C(j) for j in range(2*i, n+1, i)))
        parts.extend((C(i)*multiples, multiples*C(i)))
    term = reduce(add, parts)
    term.evaluate()
    if len(edges) != len(set(edges)):
        raise ArithmeticError("Duplicate arcs in star expansion")
    return term, frozenset(edges)


@dataclass(frozen=True)
class DivisibilityWalk:
    term: Any
    arcs: frozenset[tuple[int, int]]
    degrees: tuple[int, ...]
    walkers: int
    lattice: Lattice
    stages: tuple[Stage, ...]

    def projector(self, m):
        """Integral endomorphism that keeps only coordinates divisible by m."""
        keep = support(self.lattice.rank, m)
        diagonal = tuple(int(i in keep) for i in range(1, self.lattice.rank+1))
        return LatticeMap(self.lattice, self.lattice, _diagonal(diagonal))

    def blocks(self):
        """Return the common degree and original labels of each graded piece."""
        out = []
        for before, after in zip(self.stages, self.stages[1:]):
            axes = tuple(v.index(1)+1 for v in after.basis[before.rank:])
            out.append((self.degrees[axes[0]-1], axes))
        return tuple(out)

    def ranks(self, m):
        """Ranks of F_m intersected with each stage, including the zero stage."""
        live = support(self.lattice.rank, m)
        result = [0]
        for _, axes in self.blocks():
            result.append(result[-1]+len(live.intersection(axes)))
        return tuple(result)

    def mass(self, m):
        """Probability of divisibility by m at an equilibrium coincidence."""
        ranks = self.ranks(m)
        total = kept = 0
        for (degree, axes), lo, hi in zip(self.blocks(), ranks, ranks[1:]):
            weight = degree**self.walkers
            total += weight*len(axes)
            kept += weight*(hi-lo)
        return Fraction(kept, total)

    def covariance(self, a, b):
        _positive(a)
        _positive(b)
        return self.mass(lcm(a, b)) - self.mass(a)*self.mass(b)


def network(n, walkers=2):
    """Build both representations on up to 32 labels for dense cross-checks."""
    if type(n) is not int or not 2 <= n <= 32:
        raise ValueError("This dense example supports 2 to 32 labels")
    _positive(walkers)
    labels = range(1, n+1)
    term, arcs = _stars(n)
    filters = {i: support(n, i) for i in labels}
    via_filters = frozenset((i, j) for i in labels for j in labels
                            if filters[i] < filters[j] or filters[j] < filters[i])
    if arcs != via_filters or term.sources != set(labels) or term.sinks != set(labels):
        raise ArithmeticError("Inclusions, star expansion or exposed vertices disagree")
    degrees = tuple(sum(a == i for a, _ in arcs) for i in labels)
    gram = _diagonal(tuple(d**walkers for d in degrees))
    return DivisibilityWalk(term, arcs, degrees, walkers,
                            Lattice(f"Walk({n},{walkers})", gram),
                            canonical_filtration(gram))


def main():
    example = network(12)
    print("Oriented arcs", len(example.arcs))
    print("Degree blocks", example.blocks())
    print("Even ranks", example.ranks(2))
    print("Divisible by 2, 3, 6", *(example.mass(m) for m in (2, 3, 6)))
    print("Covariance", example.covariance(2, 3))
    print("LCM identity", example.projector(2).then(example.projector(3))
          == example.projector(6))
    print("Canonical chain", filtration_equations(example.stages).chain)


if __name__ == "__main__":
    main()
