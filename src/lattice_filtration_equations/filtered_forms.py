"""Exact joint-moment and symmetric integral extension controls."""
from fractions import Fraction
from ._rational import native_fraction


def joint_diagonal_moments(first_weight=Fraction(1, 2)):
    """Two common nodes exchange the two rank-one moment slots."""
    w = native_fraction(first_weight)
    if not 0 <= w <= 1:
        raise ValueError("A quadrature weight must be nonnegative and total one")
    return (1,), (w, 1 - w), (1 - w, w)


def integral_extension(tensor, *, symmetrize=True):
    """Retract onto the 11 axis before applying the first-coordinate form.

    The retraction of (a,b,c,d) is (a+b,0,0,0). Exchange swaps b and c;
    this retraction does not commute with exchange.
    """
    a, b, c, _ = tensor
    one_side = a + b
    return one_side + (a + c) if symmetrize else one_side


def main():
    print(joint_diagonal_moments(), integral_extension((2, 1, 3, 0)))


if __name__ == "__main__":
    main()
