"""Exact finite weight-support certificate, not a global flag search."""
from fractions import Fraction
from ._rational import native_rational


def _exact_vector(values):
    vector = tuple(map(native_rational, values))
    if any(type(x) not in (int, Fraction) for x in vector):
        raise ValueError("Expected exact integer or Fraction coordinates")
    return vector


def _dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def convex_support_certificate(weights, coefficients):
    """Check the minimum-norm characterization for a supplied convex witness."""
    weights = tuple(_exact_vector(w) for w in weights)
    c = tuple(Fraction(a) for a in _exact_vector(coefficients))
    if (
        not weights or not weights[0]
        or any(len(w) != len(weights[0]) for w in weights)
        or len(c) != len(weights) or min(c) < 0 or sum(c) != 1
    ):
        raise ValueError("Expected finite weights and convex coefficients")
    x = tuple(sum(a * q for a, q in zip(c, column)) for column in zip(*weights))
    norm_squared = _dot(x, x)
    pairings = tuple(_dot(w, x) for w in weights)
    return x, norm_squared, pairings, min(pairings) >= norm_squared


def tends_to_zero(weights, exponents):
    weights, exponents = tuple(_exact_vector(w) for w in weights), _exact_vector(exponents)
    if not weights or any(len(w) != len(exponents) for w in weights):
        raise ValueError("Expected a nonzero support with the same coordinate width")
    return min(_dot(w, exponents) for w in weights) > 0


def common_basis_pairing(left, right):
    """Dot the weights in their shared basis, without sorting either flag."""
    left, right = _exact_vector(left), _exact_vector(right)
    if not left or len(left) != len(right):
        raise ValueError("Expected two nonempty vectors in the same basis")
    return _dot(left, right)


def main():
    support = ((4, 0, 0), (1, 3, 0), (1, 2, 1))
    print(convex_support_certificate(support, (Fraction(1, 7), 0, Fraction(6, 7))))
    print(common_basis_pairing((2, 1), (1, 2)))


if __name__ == "__main__":
    main()
