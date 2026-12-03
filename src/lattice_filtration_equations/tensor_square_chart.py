"""Exact 2-plane chart controls for rectangular Weyl tensor squares."""
from itertools import combinations
from numbers import Rational


def _sign(xs):
    if len(set(xs)) != len(xs):
        return 0
    return (-1) ** sum(a > b for i, a in enumerate(xs) for b in xs[i + 1:])


def chart_wedge(u):
    """Expand the ordered wedge of (1,0,u00,u10) and (0,1,u01,u11)."""
    (a, b), (c, d) = u
    if not all(isinstance(z, Rational) for z in (a, b, c, d)):
        raise ValueError("The exact chart expects rational entries")
    left, right = (1, 0, a, c), (0, 1, b, d)
    return {(i, j): left[i] * right[j] - left[j] * right[i]
            for i, j in combinations(range(4), 2)}


def highest_coefficient(u, v, c, *, include_map_sign=True):
    """Pair the elementary operation with the highest output flag."""
    if type(c) is not int or c not in (0, 1, 2):
        raise ValueError("Expected exterior transfer of size zero, one or two")
    first = tuple(range(2 - c))
    second = tuple(range(2 + c))
    sign = (-1) ** (c * (2 - c)) if include_map_sign else 1
    total = 0
    for I, x in chart_wedge(u).items():
        for moved in combinations(I, c):
            stays = tuple(i for i in I if i not in moved)
            if stays != first:
                continue
            for J, y in chart_wedge(v).items():
                if tuple(sorted(moved + J)) == second:
                    total += _sign(stays + moved) * _sign(moved + J) * x * y
    return sign * total


def difference_minors(u, v):
    """Independent affine formula: 1, first-row last-column, determinant."""
    (a, b), (c, d) = tuple(tuple(y - x for x, y in zip(l, r))
                           for l, r in zip(u, v))
    return 1, b, a * d - b * c


def tensor_highest_coefficient(u, v, column_sizes):
    ans = 1
    for c in column_sizes:
        ans *= highest_coefficient(u, v, c)
    return ans


def main():
    u, v = ((1, 2), (3, 5)), ((3, 1), (6, 9))
    print(tuple(highest_coefficient(u, v, c) for c in range(3)))
    print(difference_minors(u, v))


if __name__ == "__main__":
    main()
