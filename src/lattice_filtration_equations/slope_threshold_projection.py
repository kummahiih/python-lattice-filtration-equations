"""XXXIX: coordinate examples for the threshold proof of Theorem 10.7(a,b)."""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_rational
from itertools import combinations

from .transformations import Lattice, LatticeMap, TransformationDiagram


@dataclass(frozen=True)
class CutTable:
    rank_best: tuple
    coordinate_maximizers: tuple
    largest: tuple


def _validate(exponents, t):
    exponents = tuple(exponents)
    if not 1 <= len(exponents) <= 8 or any(type(e) is not int for e in exponents):
        raise ValueError("Expected 1–8 integral squared-length exponents")
    if type(t) not in (int, Fraction):
        raise ValueError("Expected an exact threshold in half-log-two units")
    return exponents


def orthogonal_cut(exponents, t):
    """Check all coordinate candidates against the Cauchy–Binet rank bound."""
    exponents = _validate(exponents, t)
    t = native_rational(t)
    n = len(exponents)
    ordered = sorted(exponents)
    rank_best = tuple(-sum(ordered[:r]) - t*r for r in range(n+1))
    score = max(rank_best)
    maximizers = tuple(a for g in range(n+1) for a in combinations(range(n), g)
                       if -sum(exponents[i] + t for i in a) == score)
    largest = tuple(i for i, e in enumerate(exponents) if -e >= t)
    if (largest not in maximizers or len(largest) != max(map(len, maximizers))
            or any(not set(s) <= set(largest) for s in maximizers)):
        raise ArithmeticError("Coordinate witnesses disagree with the maximal-rank rule")
    return CutTable(rank_best, maximizers, largest)


@dataclass(frozen=True)
class ProjectionWitness:
    source_min: int
    quotient_max: int
    matrix: tuple
    edges: tuple
    contraction: bool
    source_passes: bool
    quotient_passes: bool
    vanishes: bool


def projection_witness(exponents, t, axes, cut):
    """Check a nonzero coordinate source and a coordinate cut with nonzero quotient."""
    exponents = _validate(exponents, t)
    t = native_rational(t)
    n = len(exponents)
    axes, cut = tuple(axes), tuple(cut)
    for indices in (axes, cut):
        if (any(type(i) is not int or not 0 <= i < n for i in indices)
                or len(set(indices)) != len(indices)):
            raise ValueError("Expected distinct in-range coordinate axes")
    remain = tuple(i for i in range(n) if i not in cut)
    if not axes or not remain:
        raise ValueError("This projection example needs positive source and quotient ranks")

    def diagonal(name, support):
        return Lattice(name, tuple(tuple(Fraction(2)**exponents[i] if i == j else 0
                                         for j in support) for i in support))

    M = diagonal("M", range(n))
    Y, Q = diagonal("Y", axes), diagonal("M/B", remain)
    incl = LatticeMap(Y, M, tuple(tuple(int(i == j) for j in axes) for i in range(n)))
    proj = LatticeMap(M, Q, tuple(tuple(int(i == j) for j in range(n)) for i in remain))
    direct = LatticeMap(Y, Q, tuple(tuple(int(i == j) for j in axes) for i in remain))
    d = TransformationDiagram((incl, proj, direct))
    C, I, O = d.C, d.I, d.O
    compact = O * ((C("Y") * (C("M") + I)) * C("M/B")) * O
    explicit = O * ((C("Y") * C("M", "M/B")) + (C("M") * C("M/B"))) * O
    if not d.verify_rewrite(compact, explicit):
        raise ArithmeticError("Projection triangle failed")
    pullback = direct.pullback()
    # Restricting an orthogonal coordinate projection gives a diagonal form.
    contraction = all(pullback[i][j] == 0 if i != j
                      else 0 <= pullback[i][i] <= Y.gram[i][i]
                      for i in range(Y.rank) for j in range(Y.rank))
    low, high = min(-exponents[i] for i in axes), max(-exponents[i] for i in remain)
    source_passes, quotient_passes = t <= low, high < t
    zero = not any(x for row in direct.matrix for x in row)
    if (not incl.is_isometric_embedding or not contraction
            or zero != (set(axes) <= set(cut)) or
            (source_passes and quotient_passes and not zero)):
        raise ArithmeticError("Typed metric, kernel or slope check failed")
    return ProjectionWitness(low, high, direct.matrix,
                             tuple(sorted((e.source, e.sink) for e in compact.operations)),
                             contraction, source_passes, quotient_passes, zero)


def main():
    e = (0, 0, 2)
    result = orthogonal_cut(e, 0)
    print("Maximum scores by rank:", result.rank_best)
    print("Tied coordinate maximizers:", result.coordinate_maximizers)
    for b in (result.largest, (0,)):
        w = projection_witness(e, 0, (1,), b)
        print(f"Cut {b}: quotient max={w.quotient_max}, matrix={w.matrix}, zero={w.vanishes}")


if __name__ == "__main__":
    main()
