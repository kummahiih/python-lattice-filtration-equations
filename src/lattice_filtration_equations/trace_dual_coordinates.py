"""LIX: fixed two-coordinate trace-dual and geometric error witnesses."""

from fractions import Fraction as F

from category_equations import from_operator
from .semantics import context_equal


def trace_dual_witness():
    """Exact algebra in the (1, sqrt(2)) frame."""
    element = (F(0), F(1, 2))
    pairings = (element[0], 2 * element[1])
    square = element[0] ** 2 + 2 * element[1] ** 2
    checks = (all(x.denominator == 1 for x in pairings),
              all(x.denominator == 1 for x in element),
              square.denominator == 1,
              (4 * square).denominator == 1)
    return pairings, square, 4 * square, checks


def coordinate_error_witness():
    """Compare support, positive-place error, and the fixed uniform bound."""
    x0 = F(49, 100)
    # x0 * (1 + sqrt(2)) > 1/2, by the strictly smaller bound sqrt(2) > 1.
    closer_at_plus = 2 * x0 > F(1, 2)
    # Either real place has magnitude <= x0 * (1 + 2) for this fixed example.
    uniform_bound = 3 * x0

    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C(f"input:{i}") * C(f"output:{i}")) * O for i in range(2)]
    residual = (a + b) - b
    if not context_equal(residual, a):
        raise ArithmeticError("The fixed error selector changed its interface")
    live = {edge.source for edge in residual.operations}

    def evaluate(constant):
        # The second supplied coordinate error is zero in both comparisons.
        errors = {"input:0": constant, "input:1": F(0)}
        return sum(errors[label] for label in live)

    return (closer_at_plus, uniform_bound <= 2,
            tuple(sorted(live)), (evaluate(x0), evaluate(F(1, 10))))


if __name__ == "__main__":
    print("Trace dual:", trace_dual_witness())
    print("Coordinate error:", coordinate_error_witness())
