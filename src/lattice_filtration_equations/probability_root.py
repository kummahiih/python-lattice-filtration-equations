"""CXCIV. Marked origin filtrations and the two jump lattices of the probability-root paper.

Run with python-lattice-filtration-equations installed. All computations are exact.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from category_equations import from_operator
from .equations import filtration_equations
from .filtration import canonical_filtration
from .divisibility_walk import support
from .graph_completion import framed_gram
from .sieve_family import stage_rows
from .transformations import Lattice, LatticeMap


def _check(N, n):
    if type(N) is not int or N < 0 or type(n) is not int or n < 3 or n % 2 == 0:
        raise ValueError("use an integer N >= 0 and an odd integer n >= 3")


def rank_bit(N, n):
    """Terminal ranks of F_n and F_n intersect F_2. Zero before arrival."""
    _check(N, n)
    if N < n:
        return 0
    return len(support(N, n)) - 2 * len(support(N, 2*n))


def fractional_reading(N, n, read=rank_bit):
    """Recover {N/n} using only integer cutoffs at most N and the known size."""
    _check(N, n)
    integer, size, weight = 0, N, 1
    while size >= n:
        integer += weight * read(size, n)
        size //= 2
        weight *= 2
    return Fraction(N, n) - integer


@dataclass(frozen=True)
class RootFlag:
    cutoff: int
    mass: int  # L_N, sum of the degrees on the original graph
    origins: dict
    axes: tuple
    statuses: tuple
    term: object
    gram: tuple
    stages: tuple
    entry: dict

    @property
    def chain(self):
        return filtration_equations(self.stages).chain

    def bit(self, n):
        """Read the flag without consulting any lengths or probabilities."""
        left, right = self.statuses
        return self.entry[n, left] - self.entry[n, right]

    def probabilities(self, n):
        """Unconditional RR and DD probabilities in the original walk."""
        return tuple(Fraction(len(group), self.mass)**2 for group in self.origins[n])


def root_filter(N, arrivals=None, *, histories=False):
    """Build one marked canonical flag, optionally using ordered pair reports.

    With histories=False axes are retained/deleted. With histories=True they
    are same/different. The category term and exact Gram are inspectable.
    This is an explicit small example, especially in the ordered-pair mode.
    """
    if type(N) is not int or N < 3:
        raise ValueError("use an integer cutoff N >= 3")
    labels = tuple(range(3, N+1, 2) if arrivals is None else arrivals)
    for n in labels:
        _check(N, n)
    if not labels or max(labels) > N or len(set(labels)) != len(labels):
        raise ValueError("select distinct present arrivals, at least one")
    original, kept = stage_rows(N, 0), stage_rows(N, 2)
    mass = 2 * (N - 1 + sum(map(len, original.values())))
    _, zero, C = from_operator(lambda i, j: None)
    statuses = ("same", "different") if histories else ("R", "D")
    origins, axes, columns, term = {}, [], [], None
    for n in labels:
        # Relabel n as the hub origin. The other coordinates are reversed edges.
        r = frozenset({1}) | kept.get(n, frozenset())
        d = original.get(n, frozenset()) - r
        origins[n] = (r, d)
        if histories:
            same = set(product(r, r)) | set(product(d, d))
            different = set(product(r, d)) | set(product(d, r))
            groups = (same, different)
        else:
            groups = (r, d)
        for status, group in zip(statuses, groups):
            axis = (n, status)
            axes.append(axis)
            # Tag each column by arrival. Shared origins are separate histories.
            frame = [(n, a) for a in sorted(group)]
            columns.extend(frame)
            edge = C(axis) * (C(*frame) if frame else zero)
            term = edge if term is None else term + edge
    gram = framed_gram(term, axes, columns, regularizer=1)
    stages = canonical_filtration(gram)
    # This Gram is diagonal. Its canonical basis vectors are coordinate units.
    entry = {}
    for j, stage in enumerate(stages[1:], 1):
        for v in stage.basis[-stage.quotient_rank:]:
            entry[axes[v.index(1)]] = j
    return RootFlag(N, mass, origins, tuple(axes), statuses, term, gram, stages, entry)


@dataclass(frozen=True)
class JumpFlag:
    odd: frozenset
    even: frozenset
    inclusion: LatticeMap
    stages: tuple
    saturated_stages: tuple

    @property
    def gram(self):
        return tuple(tuple(int(x) for x in row) for row in self.inclusion.source.gram)


def _window_start(X, T):
    """First odd n >= 3 satisfying n*T >= X, using unbounded integers."""
    if type(X) is not int or X < 4 or type(T) not in (int, Fraction):
        raise ValueError("use integer X >= 4 and integer or Fraction T >= 2")
    a, b = int(T.numerator), int(T.denominator)
    if a < 2*b:
        raise ValueError("use integer X >= 4 and integer or Fraction T >= 2")
    low = max(3, (X*b + a - 1) // a)
    return low if low % 2 else low + 1


def jump_filter(X, T):
    """Interior discontinuities on X < kn < 2X, restricted to n*T >= X.

    Return the actual two-signal lattice, its saturation and the embedding.
    No continuous drift, endpoint terms, normalization or frequency integrals.
    """
    low = _window_start(X, T)
    top = 2*X - 1
    even_targets = support(top, 2)
    odd, even = set(), set()
    for n in range(low, 2*X, 2):
        for t in support(top, n) - support(X, n):
            (even if t in even_targets else odd).add((n, t))
    o, e = len(odd), len(even)
    diag = ((o, 0), (0, e))
    gram = ((o+e, e-o), (e-o, o+e))
    # Columns are the bit jump and fractional jump in the class basis.
    inclusion = LatticeMap(Lattice("jumps", gram), Lattice("classes", diag),
                           ((1, -1), (-1, -1)))
    if not inclusion.is_isometric_embedding:
        raise ArithmeticError("inconsistent jump metric")
    return JumpFlag(frozenset(odd), frozenset(even), inclusion,
                    canonical_filtration(gram), canonical_filtration(diag))


def ranks(stages):
    return tuple(s.rank for s in stages)


def main():
    for N in (12, 15, 18):
        flag = root_filter(N)
        r, d = (flag.entry[3, key] for key in flag.statuses)
        print(f"N={N} ranks={ranks(flag.stages)} row 3: {r} - {d} = {flag.bit(3)}")
    print("N=12, row 3, category term:", root_filter(12, [3]).term)
    print("fractional reading of 12/5:", fractional_reading(12, 5))
    for T in (2, 4, 16):
        j = jump_filter(12, T)
        print(f"X=12 T={T} Gram={j.gram} ranks={ranks(j.stages)}"
              f" saturated={ranks(j.saturated_stages)}")


if __name__ == "__main__":
    main()
