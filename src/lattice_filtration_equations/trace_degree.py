"""LVI: exact trace-form witnesses and rational degree comparisons."""

from fractions import Fraction as F

from category_equations import from_operator

from .semantics import context_equal


def trace_comparison_witness():
    """Normalized trace of (a+b sqrt(2)) times x squared, in a fixed basis."""
    def gram(a, b):
        return ((a, 2 * b), (2 * b, 2 * a))

    def minors(mat):
        (u, v), (w, z) = mat
        return u, u * z - v * w

    def quadratic(mat, x):
        return sum(x[i] * mat[i][j] * x[j] for i in range(2) for j in range(2))

    test = gram(1, 1)
    return minors(test), quadratic(test, (2, -1)), minors(gram(2, 1))


def degree_comparison_witness():
    """Separate exact product tests from graph recovery of a tagged factor."""
    def norm(a, b):
        return F(a * a - 2 * b * b)

    first, second = norm(2, 0), norm(2, 1)
    whole = norm(4, 2)
    coupled = norm(3, 2)
    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C(f"input:{i}") * C(f"output:{i}")) * O for i in range(2)]
    residual = (a + b) - b
    if not context_equal(residual, a):
        raise ArithmeticError("Degree support residual changed its interface")
    live = {edge.source for edge in residual.operations}
    ledger = {"input:0": first, "input:1": second}
    recovery = F(1)
    for label in live:
        recovery *= ledger[label]
    degree_side = second**2 * first**-2
    exact_boundary = F(2)**-2
    return ((first, second, whole, recovery),
            (degree_side < exact_boundary, degree_side <= exact_boundary,
             degree_side < 1, degree_side > 1),
            (whole == first * second, coupled == first * second))


if __name__ == "__main__":
    print("Trace controls:", trace_comparison_witness())
    print("Degree and coupled controls:", degree_comparison_witness())
