"""LV: Boolean operations within a proper admitted top."""

from fractions import Fraction as F

from category_equations import from_operator

from .isometry_congruence import projection_status
from .semantics import context_equal
from .transformations import Lattice, identity_matrix, matmul


def boolean_witness():
    """Compare graph Boolean operations with diagonal typed maps in a fixed frame."""
    J = Lattice("J", ((1, 0, 0), (0, 1, 0), (0, 0, 2)))
    eye = identity_matrix(3)

    def diag(bits):
        return tuple(tuple(bits[i] if i == j else 0 for j in range(3)) for i in range(3))

    def matrix(A):
        live = {edge.source for edge in A.operations}
        return diag(tuple(int(f"input:{i}" in live) for i in range(3)))

    def linear(a, b, x, y):
        return tuple(tuple(x * a[i][j] + y * b[i][j] for j in range(3)) for i in range(3))

    _, O, C = from_operator(lambda a, b: None)
    a, b, c = [O * (C(f"input:{i}") * C(f"output:{i}")) * O for i in range(3)]
    A, B = a + b, b
    p, q = matrix(A), matrix(B)
    expected_meet = matmul(p, q)
    expected_union = linear(linear(p, q, 1, 1), expected_meet, 1, -1)
    expected_xor = linear(linear(p, q, 1, 1), expected_meet, 1, -2)
    meet, union, xor = A - (A - B), A + (B - A), (A - B) + (B - A)
    states = tuple(projection_status(J, matrix(g))[1] for g in (meet, union, xor))
    support_maps_agree = (matrix(meet), matrix(union), matrix(xor)) == (
        expected_meet, expected_union, expected_xor)
    graph_interfaces_agree = all(context_equal(x, y) for x, y in (
        (meet, b), (union, a + b), (xor, a), ((a + b + c) - c, a + b)
    ))
    sign_identity = matmul(linear(eye, p, 1, -2), linear(eye, q, 1, -2)) == linear(
        eye, expected_xor, 1, -2)
    return states, (support_maps_agree, graph_interfaces_agree, sign_identity), projection_status(J, eye)


def nonadmitted_witness():
    """Orthogonality alone cannot imply either commutation or closure under product."""
    J = Lattice("ordinary integer plane", identity_matrix(2))
    p = ((1, 0), (0, 0))
    q = ((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2)))
    pq = matmul(p, q)
    return projection_status(J, p), projection_status(J, q), pq == matmul(q, p), matmul(pq, pq) == pq


if __name__ == "__main__":
    print("Boolean support and signs:", boolean_witness())
    print("Nonadmitted projections:", nonadmitted_witness())
