"""LXIII: exact relative form bounds and a distinct-index residual."""

from fractions import Fraction as F

from category_equations import from_operator
from .semantics import context_equal


def integral_form_witness():
    """Compare exact slope encodings and product choices in rank two."""
    h = (F(1, 4), F(4))
    phi = (1, 1)
    relative = tuple(p / d for p, d in zip(phi, h))
    largest = max(relative)
    # e^(2 mu(Y)) is the inverse squared covolume of this rank-one Y.
    line_exp = 1 / h[0]
    nonintegral_control = (all(x.denominator == 1 for x in h), line_exp <= 1)

    tensor = tuple(a * b for a in relative for b in (2, 3))
    _, O, C = from_operator(lambda a, b: None)
    left = [C(f"left:{i}") for i in range(2)]
    right = [C(f"right:{i}") for i in range(2)]

    def star(i, j):
        return O * (left[i] * right[j]) * O

    tensor_support = O * ((left[0] + left[1]) * (right[0] + right[1])) * O
    diagonal = star(0, 0) + star(1, 1)
    distinct = tensor_support - diagonal
    if not context_equal(distinct, star(0, 1) + star(1, 0)):
        raise ArithmeticError("The fixed distinct-pair relation changed its interface")
    increasing = tuple(sorted((i, j) for i, j in (
        (int(edge.source.split(":")[1]), int(edge.sink.split(":")[1]))
        for edge in distinct.operations
    ) if i < j))
    wedge = tuple(relative[i] * relative[j] for i, j in increasing)
    return ((relative, largest, line_exp == largest, nonintegral_control),
            (tensor, max(tensor), increasing, wedge, largest ** 2))


if __name__ == "__main__":
    print("Slope, tensor and wedge controls:", integral_form_witness())
