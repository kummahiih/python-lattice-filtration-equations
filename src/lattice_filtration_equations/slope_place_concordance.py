"""XLIII: exact transformed-degree checks at one real and one complex place."""

from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational
from math import prod

from category_equations import from_operator
from .semantics import context_equal


def place_factors(determinants, weights, ideal_norm=1):
    """Return exp(-2*N*degree) in exact supplied determinant coordinates."""
    determinants, weights = tuple(map(native_rational, determinants)), tuple(weights)
    ideal_norm = native_rational(ideal_norm)
    if (not determinants or len(determinants) != len(weights)
            or any(type(w) is not int or w not in (1, 2) for w in weights)):
        raise ValueError("Expected one real/complex weight for each determinant")
    if any(type(x) not in (int, F) or x <= 0 for x in (*determinants, ideal_norm)):
        raise ValueError("Expected positive exact determinants and ideal norm")

    # The Boolean graph carries distinct embedding slots; using just
    # one slot per place would discard the complex multiplicity.
    _, O, C = from_operator(lambda a, b: None)
    places = tuple(f"p:{i}" for i in range(len(weights)))
    owner = tuple(i for i, count in enumerate(weights) for _ in range(count))
    slots = tuple(f"e:{j}" for j in range(len(owner)))

    def rect(src, dst):
        return O * (C(*src) * C(*dst)) * O

    total = rect(places, slots)
    omitted, direct = C(), C()
    for i, place in enumerate(places):
        yes = tuple(s for s, j in zip(slots, owner) if i == j)
        no = tuple(s for s, j in zip(slots, owner) if i != j)
        direct = direct + rect((place,), yes)
        if no:
            omitted = omitted + rect((place,), no)
    actual = total - omitted
    if not context_equal(actual, direct):
        raise ArithmeticError("Place routing changed the embedding assignment")
    value = dict(zip(places, determinants))
    factor = F(ideal_norm)**2 * prod(value[e.source] for e in actual.operations)
    if factor != F(ideal_norm)**2 * prod(d**w for d, w in zip(determinants, weights)):
        raise ArithmeticError("Weighted product differs from direct exponentiation")
    return factor


@dataclass(frozen=True)
class MixedPlaceExample:
    field_degree: int
    ambient: F
    kernel: F
    quotient: F
    wrong_ambient: F
    wrong_quotient: F


def mixed_place_example():
    # Gram at R: [[4,2],[2,3]], and at C: [[2,i],[-i,3]].
    # A two by two Hermitian determinant uses |off-diagonal|^2.
    diagonals = ((4, 3), (2, 3))
    offdiag_sq = (4, 1)
    weights = (1, 2)
    full = tuple(a*b-c for (a, b), c in zip(diagonals, offdiag_sq))
    first = tuple(a for a, _ in diagonals)
    schur = tuple(F(d, a) for d, a in zip(full, first))
    # M = (alpha) e1 + O e2, alpha^3 = 2, |N(alpha)| = 2.
    whole = place_factors(full, weights, 2)
    first_factor = place_factors(first, weights, 2)
    quotient = place_factors(schur, weights)
    if whole != first_factor*quotient:
        raise ArithmeticError("Exact adapted-block degree identity failed")
    return MixedPlaceExample(sum(weights), whole, first_factor, quotient,
                             place_factors(full, (1, 1), 2),
                             place_factors((3, 3), weights))


def main():
    print(mixed_place_example())


if __name__ == "__main__":
    main()
