"""CLVIII. Coordinate changes and simultaneous Fourier tests over F_3."""

from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from sympy import GF, Matrix
from sympy.polys.matrices import DomainMatrix

from .ternary_fourier import POINTS, plane_keys, right_plane


def _directions(n):
    return tuple(v for v in product(range(3), repeat=n)
                 if next((x for x in v if x), 0) == 1)


def _unit(n, i):
    return tuple(int(i == j) for j in range(n))


def _add(v, a, w):
    return tuple((x+a*y) % 3 for x, y in zip(v, w))


def _chi(a):
    return (0, 1, -1)[a % 3]


@dataclass(frozen=True)
class Chart:
    """An ambient basis (matrix rows), the left twist, and signed plane keys."""
    matrix: tuple
    twist: int
    points: tuple


def chart(matrix):
    """Transport Y to gY and X to Xg^(-1), twisting the left weight by chi(det g)."""
    g = tuple(tuple(row) for row in matrix)
    if (len(g) != 4 or any(len(row) != 4 for row in g)
            or any(type(x) is not int or x not in range(3) for row in g for x in row)):
        raise ValueError("Expected a four by four matrix of residues 0, 1 or 2")
    twist = _chi(int(Matrix(g).det()))
    if not twist:
        raise ValueError("Singular chart")
    a, b, c, _ = zip(*g)
    points = tuple(right_plane(zip(_add(b, i, a), _add(c, j, a))) for i, j in POINTS)
    return Chart(g, twist, points)


@lru_cache(maxsize=1)
def all_charts():
    """One ambient basis per incident flag (a line in a hyperplane)."""
    result = []
    for normal in _directions(4):
        pivot = normal.index(1)
        outside = _unit(4, pivot)
        h = tuple(_add(_unit(4, i), -x, outside)
                  for i, x in enumerate(normal) if i != pivot)
        for line in _directions(3):
            a = tuple(sum(t*x for t, x in zip(line, row)) % 3 for row in zip(*h))
            b, c = (v for i, v in enumerate(h) if i != line.index(1))
            result.append(chart(zip(a, b, c, outside)))
    return tuple(result)


def exact_cover():
    """Cover by 13 flags at a point, four on a line and one extra flag."""
    # Every hyperplane containing e0, with e0 excluded. Next every
    # hyperplane containing e0,e1, with e1 excluded. Finally recover
    # span(e0,e1) in the standard chart with e2 excluded.
    result = []
    for ch in all_charts():
        a, b, c, _ = zip(*ch.matrix)
        if a == _unit(4, 0):
            result.append(ch)
        elif a == _unit(4, 1) and _unit(4, 0) in (b, c):
            result.append(ch)
    result.append(chart(zip(_unit(4, 2), _unit(4, 0), _unit(4, 1), _unit(4, 3))))
    return tuple(result)


@lru_cache(maxsize=1)
def _total_equations():
    # Keep the six coordinate planes free. Each integral lift of a Plücker
    # coordinate is killed modulo nine by every signed total.
    keys = plane_keys()
    axes = tuple(keys.index(_unit(6, i)) for i in range(6))
    order = tuple(i for i in range(len(keys)) if i not in axes) + axes
    rows = []
    for ch in all_charts():
        signs = {key: sign for sign, key in ch.points}
        rows.append([signs.get(keys[i], 0) for i in order])
    reduced, pivots = DomainMatrix.from_Matrix(Matrix(rows)).convert_to(GF(3)).rref()
    if len(pivots) != 65 or any(order[j] in axes for j in pivots):
        raise ArithmeticError("Unexpected rank or pivot in signed totals")
    matrix = reduced.to_Matrix()
    equations = tuple((order[j], tuple((order[k], _chi(int(matrix[i, k])))
                                       for k in range(len(keys)) if matrix[i, k]))
                      for i, j in enumerate(pivots))
    return axes, equations


@dataclass(frozen=True)
class ChartLevel:
    """Columns of a basis for simultaneous agreement, in plane_keys() order."""
    columns: tuple
    index: int


def chart_level(modulus, *, expanded=False):
    """Full kernel modulo m on integer weight differences, across all 520 flags.

    Use the compact tests by default, or the raw sums (before normalization).
    The construction uses the line and signed-total arguments in CLVIII.
    """
    if type(modulus) is not int or modulus < 2 or type(expanded) is not bool:
        raise ValueError("Expected modulus at least two and a Boolean selector")
    keys = plane_keys()
    n = len(keys)
    # The raw sum has an overall scalar 3. Remove it from both sides.
    m = modulus//3 if expanded and modulus % 3 == 0 else modulus
    if m % 3:
        return ChartLevel(tuple(tuple(m*x for x in _unit(n, j)) for j in range(n)), m**n)

    axes, equations = _total_equations()
    pivots = {j for j, _ in equations}
    # A basis of the kernel of signed totals modulo three, lifted to Z.
    # Each nonpivot column is the corresponding free unit with solved pivots.
    columns = [list(_unit(n, j)) for j in range(n)]
    if expanded:
        for pivot, row in equations:
            for j, value in row:
                if j != pivot:
                    columns[j][pivot] = -value
    lift = not expanded or m % 9 == 0
    if lift:
        for k, axis in enumerate(axes):
            columns[axis] = [_chi(key[k]) for key in keys]

    # Relative to this unimodular basis the constraints are diagonal.
    # A lifted minor saves one factor of 3 for compact, two for G times compact.
    scales = [m]*n
    if expanded:
        for j in range(n):
            if j not in pivots:
                scales[j] //= 3
    if lift:
        for j in axes:
            scales[j] //= 3
    index = 1
    result = []
    for scale, column in zip(scales, columns):
        index *= scale
        result.append(tuple(scale*x for x in column))
    return ChartLevel(tuple(result), index)


def main():
    print("Flags and exact cover", len(all_charts()), len(exact_cover()))
    for m in (3, 9, 27):
        for raw in (False, True):
            level = chart_level(m, expanded=raw)
            index, exponent = level.index, 0
            while index % 3 == 0:
                index //= 3
                exponent += 1
            print("Raw" if raw else "Compact", m, "index", f"3^{exponent}")


if __name__ == "__main__":
    main()
