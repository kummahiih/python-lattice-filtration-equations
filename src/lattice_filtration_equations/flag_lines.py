"""LXIV: fixed shape multiplicities, line degree, and a flag-product control."""

from fractions import Fraction as F

from category_equations import from_operator
from .semantics import context_equal


def flag_line_witness():
    """Recover the fixed column multiplicities and evaluate typed line weights."""
    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C("row") * C(f"column:{i}")) * O for i in range(2)]
    top, bottom = a + b, b
    at_one, at_two = top - bottom, bottom
    if not context_equal(at_one, a):
        raise ArithmeticError("The fixed column residual changed its interface")
    columns = tuple((length, tuple(sorted(e.sink for e in part.operations)))
                    for length, part in ((1, at_one), (2, at_two)))
    prefix_det = {1: F(1, 4), 2: F(1)}
    norm_sq = F(1)
    for length, support in columns:
        norm_sq *= prefix_det[length] ** len(support)
    return columns, norm_sq, 1 / norm_sq


def flag_product_control():
    """The mixed ordered tensor is not symmetric; its polarization is."""
    e1, e2 = (1, 0), (0, 1)

    def outer(u, v):
        return tuple(tuple(a * b for b in v) for a in u)

    def symmetric(m):
        return m == tuple(zip(*m))

    mixed = outer(e1, e2)
    square = outer((1, 1), (1, 1))
    first, second = outer(e1, e1), outer(e2, e2)
    polarized = tuple(tuple(square[i][j] - first[i][j] - second[i][j]
                            for j in range(2)) for i in range(2))
    quotient_mixed_coefficient = polarized[0][1] + polarized[1][0]
    return symmetric(mixed), symmetric(polarized), quotient_mixed_coefficient


if __name__ == "__main__":
    print("Fixed columns and squared norm:", flag_line_witness())
    print("Flag product and symmetric quotient control:", flag_product_control())
