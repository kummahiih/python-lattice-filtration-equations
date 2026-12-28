"""CCXXII. Integral sums of functions of proper subrecords on small supports."""
from fractions import Fraction
from math import prod

from category_equations import from_operator
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import invariant_factors

from .embedding import embed_equation
from .tensor_grades import tensor_grades


def proper_equation(points):
    """Connect distinct joint tuples to all their one-coordinate deletions."""
    points = tuple(dict.fromkeys(map(tuple, points)))
    if not points or len(points[0]) < 2 or any(len(x) != len(points[0]) for x in points):
        raise ValueError("Supply nonempty records of a common width at least two")
    _, _, C = from_operator(lambda source, sink: None)
    term = C()
    for x in points:
        faces = (("omit", i, x[:i] + x[i+1:]) for i in range(len(x)))
        term = term + C(("joint", x)) * C(*faces)
    return term


def _quotient(matrix):
    factors = tuple(abs(int(d)) for d in invariant_factors(matrix, domain=ZZ) if d)
    return matrix.rows - len(factors), tuple(d for d in factors if d > 1)


def quotient(points):
    """Free rank and nontrivial Smith factors modulo proper subrecord sums."""
    graph = embed_equation(proper_equation(points))
    return _quotient(Matrix(graph.adjacency))


def least_multiple(points, target):
    """Least positive k for which k*target is a proper sum, or None."""
    graph = embed_equation(proper_equation(points))
    values = [target(x) for _, x in graph.rows]
    if any(type(y) is not int for y in values):
        raise ValueError("Expected integer target values")
    matrix = Matrix(graph.adjacency)
    before, old = _quotient(matrix)
    after, new = _quotient(matrix.row_join(Matrix(values)))
    return prod(old) // prod(new) if before == after else None


# Bipartite trees with the same weighted degrees and weight product.
TREES = (
    ((0, 2, 6), (1, 0, 3), (1, 1, 6), (1, 2, 2)),
    ((0, 0, 3), (0, 1, 3), (1, 1, 3), (1, 2, 8)),
)


# Here even the nontrivial invariant factors agree.
SAME_GROUP = (
    ((0, 0, 2), (0, 2, 2), (1, 1, 7), (1, 2, 12)),
    ((0, 1, 4), (1, 0, 2), (1, 1, 3), (1, 2, 14)),
)


def signed_records(edges):
    """Triple -> sign. Each (u,v,m) contributes a cyclic block of 8m records.

    Adjacent blocks share a special second or third value. Private values
    carry the nonnegative edge number. Special values have first tag -1.
    """
    signs = {}
    for e, (u, v, m) in enumerate(edges):
        if type(m) is not int or m < 2:
            raise ValueError("Expected integer edge weights at least two")
        b, c = (-1, u), (-1, v)
        for k in range(m):
            i, j = (e, k), (e, (k-1) % m)
            cycle = ((0, b, i), (2, b, i), (2, i, i), (1, i, i),
                     (1, j, i), (0, j, i), (0, i, c), (2, i, c))
            for x, sign in zip(cycle, (1, -1) * 4):
                signs[x] = sign
    return signs


def addition_records(m):
    """Build a cyclic obstruction of order m using a binary addition chain."""
    if type(m) is not int or m < 2:
        raise ValueError("Expected integer order at least two")
    points = []
    x, y, z = (1, 0), (2, 0), (1, 2)

    def square(rows, i, j):
        c = len(points) // 4
        points.extend((a, b, c) for a in rows for b in (i, j))

    def add(i, j):
        # Column i is the last one used. Three new columns copy
        # x_i to y_p, copy x_j to z_r, then add them in x_t.
        p, r, t = i+1, i+2, i+3
        square(x, p, i)
        square(z, p, 0)
        square(x, r, j)
        square(y, r, 0)
        square(y, t, p)
        square(z, t, r)
        return t

    square(y, 1, 0)
    i = 1
    for bit in bin(m)[3:]:  # skip the prefix and leading one
        i = add(i, i)
        if bit == "1":
            i = add(i, 1)
    square(x, i, 0)
    return tuple(points)


def forest_ranks(edges):
    """Apply the proved block criterion to a weighted bipartite forest."""
    grades = []
    components = {}
    for u, v, m in edges:
        if type(m) is not int or m < 2:
            raise ValueError("Expected integer edge weights at least two")
        left = components.setdefault((0, u), {(0, u)})
        right = components.setdefault((1, v), {(1, v)})
        if left is right:
            raise ValueError("The orthogonal sum requires a forest")
        for vertex in right:
            components[vertex] = left
        left.update(right)
        n = 8*m
        if m >= 9:
            grades.extend(((n-1, n), (1, Fraction(m*m, n))))
        else:
            grades.append((n, m*m))
    # Tensoring with a unit line preserves every grade. Reuse the exact
    # ordering and tie merging of CCXIV, including its resource limits.
    ranks = [0]
    for grade in tensor_grades(grades, [(1, 1)]):
        ranks.append(ranks[-1] + grade.rank)
    return tuple(ranks)


def main():
    for edges in (((0, 0, 3),), *TREES, *SAME_GROUP):
        points = signed_records(edges)
        print(len(points), "records, free rank and factors", quotient(points),
              "stage ranks", forest_ranks(edges))


if __name__ == "__main__":
    main()
