"""Finite exact hook-content and width-ratio controls for §21.2."""
from fractions import Fraction
from math import comb, prod


def _partition(partition):
    rows = tuple(partition)
    if (any(type(x) is not int or x <= 0 for x in rows) or
            tuple(sorted(rows, reverse=True)) != rows):
        raise ValueError("Expected a partition with positive decreasing parts")
    return rows


def hook_content_count(partition, width):
    """The conjugate-shape count N_lambda(width) in the source."""
    rows = _partition(partition)
    if type(width) is not int or width < 0:
        raise ValueError("Expected a nonnegative integer width")
    if rows and rows[0] > width:
        return 0
    factors = []
    for r, count in enumerate(rows, 1):
        for j in range(1, count + 1):
            hook = 1 + count - j + sum(other >= j for other in rows[r:])
            factors.append(Fraction(width + r - j, hook))
    result = prod(factors, start=Fraction(1))
    if result.denominator != 1:
        raise ArithmeticError("The hook-content count is not integral")
    return int(result)


def width_ratio_control(left, right, small_width, large_width, row_bound):
    """Compare the two coefficient denominators at exact rational width ratios."""
    left, right = _partition(left), _partition(right)
    if (any(type(n) is not int for n in (small_width, large_width, row_bound))
            or not 1 <= small_width <= large_width
            or row_bound < max(1, len(left), len(right))):
        raise ValueError("Expected admissible widths and row bound")
    low = hook_content_count(left, small_width) * hook_content_count(right, small_width)
    if not low:
        raise ValueError("A coefficient forbidden at the smaller width has no ratio")
    high = hook_content_count(left, large_width) * hook_content_count(right, large_width)
    degree = sum(left) + sum(right)
    q = Fraction(small_width + row_bound - 1, large_width + row_bound - 1)
    return Fraction(high, low), q ** (-degree)


def monomial_rank_bound(entries, degree):
    if (type(entries) is not int or type(degree) is not int
            or entries < 1 or degree < 0):
        raise ValueError("Expected positive entry count and nonnegative degree")
    return comb(entries + degree, degree)


def main():
    print(width_ratio_control((1, 1), (), 1, 3, 2), monomial_rank_bound(4, 2))


if __name__ == "__main__":
    main()
