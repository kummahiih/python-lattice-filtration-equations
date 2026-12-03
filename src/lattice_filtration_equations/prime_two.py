"""LX: fixed norm-two and quotient examples in Q(sqrt(2))."""

from category_equations import from_operator
from sympy import Poly, Symbol

from .dual_examples import determinant
from .semantics import context_equal


def prime_two_witness():
    """Compare the two quotient images with exact multiplication matrices."""
    x = Symbol("X")
    c0, c1 = Poly(2, x), Poly(x, x)
    c2 = c1 * c1 - c0
    matrix = ((2, -2), (-1, 2))
    two = ((2, 0), (0, 2))
    prime_index, other_index = map(determinant, (matrix, two))
    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C(f"input:{i}") * C(f"output:{i}")) * O for i in range(2)]
    residual = (a + b) - b
    if not context_equal(residual, a):
        raise ArithmeticError("The fixed evaluation support changed its interface")
    live = {edge.source for edge in residual.operations}

    def evaluate(pair):
        return sum(pair[i] for i in range(2) if f"input:{i}" in live) % 2

    # sqrt(2) has coordinates (0, 1); its square has coordinates (2, 0).
    # In O/(2), both coordinates are reduced modulo two separately.
    def mod_two_pair(pair):
        return tuple(v % 2 for v in pair)

    root = (0, 1)
    root_sq = (root[0] ** 2 + 2 * root[1] ** 2, 2 * root[0] * root[1])
    other_control = (mod_two_pair(root) != (0, 0), mod_two_pair(root_sq) == (0, 0))
    return (tuple(map(int, c2.all_coeffs())), int(c2.eval(2)),
            (prime_index, other_index), (evaluate((0, 1)), evaluate((3, 5))), other_control)


if __name__ == "__main__":
    print("Norm, graph evaluation and nilpotent control:", prime_two_witness())
