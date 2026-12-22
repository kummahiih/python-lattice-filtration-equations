"""LVII: rational spectral floor and exact dyadic rounding."""

from fractions import Fraction as F
from ._rational import native_fraction

from category_equations import from_operator
from .semantics import context_equal


def floor_dyadic(value):
    """Greatest power of two no larger than a positive rational."""
    value = native_fraction(value)
    if value <= 0:
        raise ValueError("the dyadic floor requires a positive rational")
    power = value.numerator.bit_length() - value.denominator.bit_length()
    candidate = F(2) ** power
    return candidate if candidate <= value else candidate / 2


def spectral_witness():
    """Compare the trace-form bound with a fixed, one-place metric."""
    determinant, trace = 2 * 4 - 2 * 2, 2 + 4
    bound = F(determinant, trace)
    half = bound / 2
    dyadic = floor_dyadic(half)

    def above_weaker_place(q):
        # q > 2 - sqrt(2), with all comparisons reduced to rationals.
        difference = 2 - q
        return difference < 0 or difference * difference < 2

    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C(f"input:{place}") * C(f"output:{place}")) * O
            for place in ("plus", "minus")]
    residual = (a + b) - a
    if not context_equal(residual, b):
        raise ArithmeticError("The fixed place selector changed its interface")
    live = {edge.source for edge in residual.operations}
    return ((bound, half, dyadic), sorted(live),
            (above_weaker_place(bound), above_weaker_place(dyadic)))


if __name__ == "__main__":
    print("Trace-form and transported bounds:", spectral_witness())
