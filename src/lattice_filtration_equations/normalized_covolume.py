"""LXI: exact normalized covolume and line comparison witness."""

from fractions import Fraction as F

from category_equations import from_operator
from .dual_examples import determinant
from .semantics import context_equal


def normalized_covolume_witness():
    """Compare two trace conventions and the fixed two-place line."""
    trace_gram = ((2, 2), (2, 4))
    normal_squared = determinant(trace_gram)
    summed_squared = determinant(tuple(tuple(2 * x for x in row) for row in trace_gram))
    field_norm = 2 ** 2 - 2
    ideal_squared_norm_of_twice = 4 ** 2  # Norm(2 O) = 2^2.
    squared_formula = 2 * field_norm
    local_sq_pair_product = field_norm
    local_sq_mean_squared = 2 ** 2
    return ((normal_squared, summed_squared, squared_formula),
            (local_sq_pair_product, local_sq_mean_squared, ideal_squared_norm_of_twice))


def place_support_witness():
    """Recover a numerator contribution but preserve the two-place denominator."""
    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C(f"input:{place}") * C(f"output:{place}")) * O
            for place in ("plus", "minus")]
    residual = (a + b) - b
    if not context_equal(residual, a):
        raise ArithmeticError("The fixed place selector changed its interface")
    live = {edge.source for edge in residual.operations}
    ledger = {"input:plus": 4, "input:minus": 0}
    subtotal = sum(ledger[label] for label in live)
    return tuple(sorted(live)), F(subtotal, len(ledger)), F(subtotal, len(live))


if __name__ == "__main__":
    print("Covolume and line controls:", normalized_covolume_witness())
    print("Support and normalization:", place_support_witness())
