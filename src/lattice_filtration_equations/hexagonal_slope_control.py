"""Exact squared metric data for the rational hexagonal slope control."""
from fractions import Fraction


def norm_fourth(x, y):
    """Fourth power of length for the determinant-one hexagonal metric."""
    if type(x) is not int or type(y) is not int:
        raise ValueError("The fixed fixture expects integer lattice coordinates")
    q = x * x + x * y + y * y
    return Fraction(4 * q * q, 3)


def determinant_one():
    """Gram matrix is 1/sqrt(3) times [[2,1],[1,2]]."""
    return Fraction(2 * 2 - 1 * 1, 3)


def main():
    print(determinant_one(), norm_fourth(1, 0), norm_fourth(1, -1), norm_fourth(1, 1))


if __name__ == "__main__":
    main()
