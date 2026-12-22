"""XLIV: exact finite controls for a Euclidean threshold term."""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_rational
from math import prod

from category_equations import from_operator
from .semantics import context_equal


@dataclass(frozen=True)
class EuclideanThreshold:
    axes: tuple
    det_sq: Fraction
    cap_det_sq: Fraction
    quotient_min_sq: Fraction | None
    short_indices: tuple
    in_cut_indices: tuple


def orthogonal_threshold(diagonal, lambda_sq, vectors=()):
    """Check supplied vectors in a diagonal Gram, with exact squared units."""
    ds, vectors = tuple(map(native_rational, diagonal)), tuple(tuple(x) for x in vectors)
    lambda_sq = native_rational(lambda_sq)
    if any(type(x) not in (int, Fraction) or x <= 0 for x in (*ds, lambda_sq)):
        raise ValueError("Expected positive exact squared quantities")
    if any(len(v) != len(ds) or any(type(c) is not int for c in v) for v in vectors):
        raise ValueError("Expected integral vectors of the ambient rank")
    cut = tuple(i for i, d in enumerate(ds) if d <= lambda_sq)
    outside = tuple(i for i, d in enumerate(ds) if d > lambda_sq)
    _, O, C = from_operator(lambda a, b: None)
    labels = tuple(f"x:{i}" for i in range(len(vectors)))
    axes = tuple(f"axis:{i}" for i in range(len(ds)))

    def row(label, entries):
        return O * (C(label) * C(*entries)) * O if entries else C()

    support, discarded, explicit = C(), C(), C()
    for label, v in zip(labels, vectors):
        support = support + row(label, tuple(a for a, c in zip(axes, v) if c))
        discarded = discarded + row(label, tuple(axes[i] for i in cut if v[i]))
        explicit = explicit + row(label, tuple(axes[i] for i in outside if v[i]))
    remaining = support - discarded
    if not context_equal(remaining, explicit):
        raise ArithmeticError("The frozen projection residual changed support")
    not_in_cut = {e.source for e in remaining.operations}
    accepted = tuple(i for i, label in enumerate(labels) if label not in not_in_cut)
    short = tuple(i for i, v in enumerate(vectors)
                  if sum(d*c*c for d, c in zip(ds, v)) <= lambda_sq)
    determinant, cap = prod(Fraction(ds[i]) for i in cut), Fraction(lambda_sq)**len(cut)
    if (accepted != tuple(i for i, v in enumerate(vectors) if not any(v[j] for j in outside))
            or not set(short) <= set(accepted) or determinant > cap):
        raise ArithmeticError("Metric oracle and threshold graph disagree")
    return EuclideanThreshold(cut, determinant, cap,
                              min(Fraction(ds[i]) for i in outside) if outside else None,
                              short, accepted)


def worked_example():
    return orthogonal_threshold((Fraction(1, 4), 4), 1,
                                ((0, 0), (1, 0), (2, 0), (3, 0), (0, 1)))


def main():
    print(worked_example())


if __name__ == "__main__":
    main()
