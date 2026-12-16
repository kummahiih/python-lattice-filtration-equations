"""CLXXVI. Recover grounded integer energy counts by grouping boundary cosets."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from sympy import Matrix

from .dual_examples import rational_filtration
from .euclidean_minima import _box, _budget
from .port_lattices import PortLattice, _matrix, _rows, port_lattice
from .shell_counts import _nonnegative
from .theta_cosets import coset_shell_counts
from .transformations import Lattice


@dataclass(frozen=True)
class Sector:
    bound: F
    representative: tuple[int, ...]
    residue: tuple[F, ...]
    boundary_shells: tuple
    interior_shells: tuple

    def counts(self):
        """Convolve the two stored, truncated series."""
        result = Counter()
        for u, m in self.boundary_shells:
            for v, n in self.interior_shells:
                if u+v <= self.bound:
                    if (u+v).denominator != 1:
                        raise ArithmeticError("Fractional total energy")
                    result[int(u+v)] += m*n
        return dict(sorted(result.items()))


def _shells(gram, shift, bound, remaining, name):
    if not shift:
        return ((F(0), 1),), 0
    if remaining < 1:
        raise ValueError("Combined theta budget exceeded")
    lattice = Lattice(name, _rows(gram))
    _, used = _box(lattice, tuple(-s for s in shift), bound, remaining)
    counts = coset_shell_counts(lattice, shift, bound, max_candidates=remaining)
    return tuple(counts.items()), used


def boundary_sectors(net, bound, *, max_work=100_000):
    """Ground the final port. Each side supports ranks zero through four.

    Charge one unit per coset, each point in both coordinate boxes, and
    each pair of nonempty coefficients, including pairs above the cutoff.
    """
    if type(net) is not PortLattice:
        raise ValueError("Expected a PortLattice")
    bound = _nonnegative(bound)
    _budget(max_work)
    b = len(net.ports)
    if b-1 > 4 or len(net.interior) > 4:
        raise ValueError("At most four free ports and four interior vertices")
    if net.index > max_work:
        raise ValueError("Too many boundary cosets for the budget")
    # Column HNF is upper triangular. The last pivot is one because
    # constants lift. Dropping its column and row gives the grounded chart.
    u = _matrix(net.basis)[:-1, :-1]
    gram = u.T * _matrix(net.response)[:-1, :-1] * u
    inverse = u.inv()
    a = _matrix(net.laplacian)[b:, b:]
    used = net.index
    result = []
    for rep in product(*(range(int(u[i, i])) for i in range(b-1))):
        x = rep + (0,)
        residue = net.residue(x)
        shift = tuple(F(z) for z in inverse*Matrix(b-1, 1, rep))
        port, cost = _shells(gram, shift, bound, max_work-used, "grounded ports")
        used += cost
        inner, cost = _shells(a, tuple(-z for z in residue), bound,
                              max_work-used, "interior")
        used += cost + len(port)*len(inner)
        if used > max_work:
            raise ValueError("Combined theta budget exceeded")
        result.append(Sector(bound, x, residue, port, inner))
    if len(result) != net.index or len({s.residue for s in result}) != net.index:
        raise ArithmeticError("Incomplete boundary transversal")
    return tuple(result)


def grounded_counts(net, bound, *, max_work=100_000):
    """All integer states, with the last port set to zero."""
    result = Counter()
    for sector in boundary_sectors(net, bound, max_work=max_work):
        result.update(sector.counts())
    return dict(sorted(result.items()))


def _branches(k, weights):
    edges = [(0, i, w) for i, w in enumerate(weights, 2)]
    edges += [(1, i, k-w) for i, w in enumerate(weights, 2)]
    return port_lattice(2+len(weights), (0, 1), edges)


def matched_pair(k=8, *, extra=()):
    """Two networks with identical Schur responses for every uniform mass.

    Append the same optional branches, specified by left conductance, to both.
    """
    if type(k) is not int or k < 8:
        raise ValueError("Expected an integer k of at least eight")
    extra = tuple(extra)
    if any(type(w) is not int or not 0 < w < k for w in extra):
        raise ValueError("Expected integral left conductances between zero and k")
    return _branches(k, (3, 6, 6)+extra), _branches(k, (4, 4, 7)+extra)


def unbounded_pair(s):
    """Same response, harmonic lattice indices in ratio s squared plus one."""
    if type(s) is not int or s < 2 or s % 2:
        raise ValueError("Expected a positive even integer")
    d, a, b = s*s+1, s*s-1, 2*s
    return (_branches(4*d, (d, 3*d, 2*d, 2*d)),
            _branches(4*d, (2*d+a, 2*d-a, 2*d+b, 2*d-b)))


def unit_pair():
    """Smallest simple two-port pair with equal mass responses and distinct periods."""
    common = [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6),
              (2, 3), (2, 4), (2, 5), (2, 6), (3, 5)]
    return tuple(port_lattice(7, (0, 1), [(i, j, 1) for i, j in common + [edge]])
                 for edge in ((4, 5), (3, 6)))


def main():
    print("unit-edge periods", [net.index for net in unit_pair()])
    for net in matched_pair():
        print("index", net.index, "grounded counts", grounded_counts(net, 10))
    for net in matched_pair(9, extra=(6,)):
        flag = rational_filtration(net.harmonic_map().source.gram)
        print("index", net.index, "harmonic ranks", [stage.rank for stage in flag])


if __name__ == "__main__":
    main()
