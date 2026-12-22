"""XLV: finite arithmetic slices of successive normalized determinants."""

from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational
from itertools import accumulate
from math import prod

from category_equations import from_operator
from .semantics import context_equal
from .transformations import Lattice, prefix_quotient


@dataclass(frozen=True)
class ProductWitness:
    cutoff_rank: int
    closed_slots: tuple
    maximizing_ranks: tuple
    maximum_sq: F
    determinant_sq: F
    dual_sq: tuple


def normalized_product(nd_sq, threshold_sq):
    """Check (11.2)'s algebra from supplied nondecreasing squared slots."""
    nd_sq = tuple(map(native_rational, nd_sq))
    threshold_sq = native_rational(threshold_sq)
    if not nd_sq or any(type(x) not in (int, F) or x <= 0 for x in (*nd_sq, threshold_sq)):
        raise ValueError("Expected positive exact squared quantities")
    if any(a > b for a, b in zip(nd_sq, nd_sq[1:])):
        raise ValueError("Expected nondecreasing successive slots")
    u = F(threshold_sq)
    factors = tuple(u/a for a in nd_sq)
    _, O, C = from_operator(lambda a, b: None)
    slots = tuple(f"slot:{i}" for i in range(len(factors)))

    def row(cols):
        return O * (C("ratio") * C(*cols)) * O if cols else C()

    active = row(slots) - row(tuple(p for p, q in zip(slots, factors) if q < 1))
    direct = row(tuple(p for p, q in zip(slots, factors) if q >= 1))
    if not context_equal(active, direct):
        raise ArithmeticError("Graph dropped an allowed determinant factor")
    order = dict(zip(slots, range(len(slots))))
    kept = tuple(sorted(order[e.sink] for e in active.operations))
    result = prod(factors[i] for i in kept)
    prefixes = (F(1), *accumulate(factors, lambda a, b: a*b))
    maxima = tuple(i for i, x in enumerate(prefixes) if x == max(prefixes))
    if result != prefixes[maxima[-1]] or maxima[-1] != len(kept):
        raise ArithmeticError("Graph factors do not give the rightmost maximum")
    return ProductWitness(len(kept), kept, maxima, result,
                          prod(map(F, nd_sq)), tuple(1/F(v) for v in reversed(nd_sq)))


def skew_chain_control():
    """Squares of the two rank-one piece lengths and of the true slots."""
    X = Lattice("X", ((5, 1), (1, 1)))
    Q = prefix_quotient(X, 1, "Q").map.target
    # 5*x^2 + 2*x*y + y^2 = 4*x^2 + (x+y)^2.
    return (5, Q.det_squared), (1, 4)


def main():
    print(normalized_product((1, 4, 4, 16), 4))
    print("Skew piece lengths versus canonical slots:", skew_chain_control())


if __name__ == "__main__":
    main()
