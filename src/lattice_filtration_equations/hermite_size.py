"""LVIII: exact Hermite-basis and metric quotient witnesses."""

from fractions import Fraction as F
from itertools import combinations

from category_equations import from_operator

from .advanced_examples import matmul, transpose
from .dual_examples import determinant, inverse
from .semantics import context_equal
from .transformations import Lattice, change_basis, prefix_quotient


def hermite_size_witness():
    """Compare coordinate and metric determinants in a certified frame."""
    rows = ((2, 0, 1), (0, 1, 1))
    u, v = rows
    minors = tuple(u[i] * v[j] - u[j] * v[i] for i, j in combinations(range(3), 2))
    coordinate_sq = determinant(matmul(rows, transpose(rows)))
    ambient = Lattice("ambient", ((F(1, 4), 0, 0), (0, 2, 0), (0, 0, 3)))
    frame = rows + ((1, 0, 0),)
    adapted = change_basis(ambient, transpose(frame), "completed frame").source
    metric_sq = determinant(tuple(row[:2] for row in adapted.gram[:2]))
    quot = prefix_quotient(adapted, 2, "orthogonal quotient")
    gram_q = quot.map.target.gram[0][0]
    gram_dual = tuple(ambient.dual().gram[i][i] for i in range(3))

    _, O, C = from_operator(lambda a, b: None)
    a, b, c = [O * (C(f"input:{i}") * C(f"output:{i}")) * O for i in range(3)]
    residual = ((a + b) + c) - (a + b)
    if not context_equal(residual, c):
        raise ArithmeticError("The fixed quotient selector changed its interface")
    tag = sorted({edge.source for edge in residual.operations})
    return ((minors, coordinate_sq, metric_sq), (tuple(tag), gram_q, gram_dual),
            (sum(m * m for m in minors) == coordinate_sq,
             F(1, 4) ** 2 * coordinate_sq <= metric_sq,
             quot.verify() and gram_q == ambient.det_squared / metric_sq))


def hermite_negative_controls():
    """Show HNF and primitivity are not consequences of the volume or rank alone."""
    shear = ((1, 3), (0, 1))
    square = determinant(matmul(shear, transpose(shear)))
    exceeds_bound = max(abs(x) for row in shear for x in row) > 2 * square
    frame = ((2, 0, 0), (0, 1, 0), (0, 0, 1))
    # In the displayed basis, a point belongs to the subgroup
    # precisely when its coefficients are integral and the last is zero.
    inverse_frame = inverse(transpose(frame))

    def belongs(column):
        coeffs = matmul(inverse_frame, column)
        return all(F(x[0]).denominator == 1 for x in coeffs) and coeffs[-1][0] == 0

    order_two = not belongs(((1,), (0,), (0,))) and belongs(((2,), (0,), (0,)))
    return square, exceeds_bound, abs(determinant(frame)), order_two


if __name__ == "__main__":
    print("Hermite and quotient:", hermite_size_witness())
    print("Failed hypotheses:", hermite_negative_controls())
