"""CXV: finite rational twists in a standard coordinate lattice.

A finite rational model, not the general complex TwistedLattice.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm

from .advanced_examples import matmul
from .denominator_clearing import _prime, _vp_positive, local_correction
from .dual_examples import determinant
from .gram_bounds import gram_bound
from .relative_lattice_height import relative_height
from .transformations import Lattice, exact_matrix, identity_matrix


def _p_integral(matrix, p):
    return all(x.denominator % p != 0 for row in matrix for x in row)


@dataclass(frozen=True)
class RationalTwist:
    metric: Lattice
    matrix: tuple

    def __post_init__(self):
        if not isinstance(self.metric, Lattice) or self.metric.rank not in (1, 2):
            raise ValueError("Expected a positive metric of rank one or two")
        n = self.metric.rank
        a = exact_matrix(self.matrix, n, n)
        if not determinant(a):
            raise ValueError("Twist must be invertible")
        object.__setattr__(self, "matrix", a)

    @property
    def name(self):
        return self.metric.name

    @property
    def volume_squared(self):
        # Domain metric is the standard Euclidean metric.
        return gram_bound(self.metric, self.matrix).volume_squared


@dataclass(frozen=True)
class FiniteRationalTwists:
    twists: tuple

    def __post_init__(self):
        twists = tuple(self.twists)
        if not twists or any(type(t) is not RationalTwist for t in twists):
            raise ValueError("Expected a nonempty family of rational twists")
        n = twists[0].metric.rank
        if any(t.metric.rank != n for t in twists):
            raise ValueError("Twists must have the same rank")
        if len({t.name for t in twists}) != len(twists):
            raise ValueError("Twist names must be distinct")
        identity = [t for t in twists if t.name == "I"]
        if (len(identity) != 1 or identity[0].matrix != identity_matrix(n)
                or identity[0].metric.gram != identity_matrix(n)):
            raise ValueError("Expected a standard identity twist named I")
        object.__setattr__(self, "twists", twists)

    @property
    def rank(self):
        return self.twists[0].metric.rank

    def _allowed(self, prime, names):
        p = _prime(prime)
        names = tuple(names)
        known = {t.name for t in self.twists}
        if ("I" not in names or len(set(names)) != len(names)
                or not set(names) <= known):
            raise ValueError("Allowed names must be distinct, known and include I")
        selected = tuple(t for t in self.twists if t.name in names)
        # Standard local coordinate module: pairing of any two integral
        # columns is integral iff every metric entry is p-integral.
        if any(not _p_integral(t.metric.gram, p) for t in selected):
            raise ValueError("Allowed twist metric must be p-integral")
        return p, selected

    def integrality(self, vector, prime, allowed):
        """Per-twist flags for the same rational column at one prime."""
        p, selected = self._allowed(prime, allowed)
        x = exact_matrix(tuple((v,) for v in vector), self.rank, 1)
        return tuple((t.name, _p_integral(matmul(t.matrix, x), p))
                     for t in selected)

    def integral_at(self, vector, prime, allowed):
        return all(ok for _, ok in self.integrality(vector, prime, allowed))

    def common_corrections(self, family, correction, prime, allowed):
        """One supplied correction must work for every allowed twist."""
        p, selected = self._allowed(prime, allowed)
        y = tuple(tuple(row) for row in family)
        if not y or len(y[0]) not in (1, 2):
            raise ValueError("Expected one or two columns")
        y = exact_matrix(y, self.rank, len(y[0]))
        u = exact_matrix(correction, len(y[0]), len(y[0]))
        return tuple((t.name, local_correction(matmul(t.matrix, y), u, p))
                     for t in selected)

    def volume_ratio(self, numerator, denominator):
        factors = {t.name: t.volume_squared for t in self.twists}
        return factors[numerator] / factors[denominator]

    def diagonal_integer_intersection(self, schedule):
        """Minimal integer coefficient lattice for a finite prime schedule.

        All allowed maps must be diagonal. Unlisted primes impose no
        additional constraints beyond the integer domain. Reuses CXII.
        """
        factors = [1] * self.rank
        seen = set()
        for prime, names in schedule:
            p, selected = self._allowed(prime, names)
            if p in seen:
                raise ValueError("Duplicate prime in schedule")
            seen.add(p)
            for t in selected:
                if any(t.matrix[i][j] for i in range(self.rank)
                       for j in range(self.rank) if i != j):
                    raise ValueError("Minimal intersection requires diagonal twists")
                for i in range(self.rank):
                    b = t.matrix[i][i].denominator
                    factors[i] = lcm(factors[i], p**_vp_positive(b, p))
        return relative_height(factors)


def worked_example():
    return FiniteRationalTwists((
        RationalTwist(Lattice("I", ((1, 0), (0, 1))), ((1, 0), (0, 1))),
        RationalTwist(Lattice("T", ((1, 0), (0, 1))), ((F(1, 2), 0), (0, 1))),
    ))


def main():
    model = worked_example()
    for p in (2, 3):
        print(f"p={p}:", model.integrality((1, 0), p, ("I", "T")))
    c = model.diagonal_integer_intersection(((2, ("I", "T")), (3, ("I", "T"))))
    print("intersection basis:", c.left.matrix, "index:", c.indices[0])
    print("squared volume ratio I/T:", model.volume_ratio("I", "T"))


if __name__ == "__main__":
    main()
