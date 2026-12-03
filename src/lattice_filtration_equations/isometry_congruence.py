"""LIV: congruence and orthogonal projection witnesses."""

from fractions import Fraction as F

from category_equations import from_operator
from .semantics import context_equal
from .transformations import Lattice, LatticeMap, identity_matrix, matmul, transpose


def congruence_witness():
    """Contrast the sharp modulus-two failure and loss of isometry."""
    J = Lattice("J", ((1, 0), (0, 2)))
    eye = identity_matrix(2)

    def mod_identity(a, modulus):
        return all((a[i][j]-eye[i][j]) % modulus == 0
                   for i in range(2) for j in range(2))

    sign = LatticeMap(J, J, ((-1, 0), (0, 1)))
    shear = LatticeMap(J, J, ((1, 4), (0, 1)))
    y = (1, 0)
    # First column of (h-I)/2 on y=e1.
    v = tuple((F(sign.matrix[i][0]) - eye[i][0]) / 2 for i in range(2))

    def length_sq(z):
        return sum(z[i]*J.gram[i][j]*z[j] for i in range(2) for j in range(2))

    return ((sign.is_isometric_isomorphism, mod_identity(sign.matrix, 2),
             mod_identity(sign.matrix, 4), length_sq(v) < length_sq(y)),
            (shear.is_isometric_embedding, mod_identity(shear.matrix, 4)))


def projection_status(J, p):
    """Orthogonality and the independent condition p(J^sharp)⊆J."""
    orthogonal = matmul(p, p) == p and matmul(transpose(p), J.gram) == matmul(J.gram, p)
    from_dual = matmul(p, J.dual().gram)
    admitted = orthogonal and all(F(x).denominator == 1 for row in from_dual for x in row)
    return orthogonal, admitted


def projection_witness():
    """Graph complement of a rank-one coordinate projection, with typed controls."""
    J = Lattice("J", ((1, 0), (0, 2)))
    unit = Lattice("unimodular comparison", identity_matrix(2))
    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C(f"input:{i}") * C(f"output:{i}")) * O for i in range(2)]
    residual = (a+b)-a
    if not context_equal(residual, b):
        raise ArithmeticError("Graph projection complement changed its interface")
    live = {edge.source for edge in residual.operations}
    p2 = tuple(tuple(int(i == j and f"input:{i}" in live) for j in range(2))
               for i in range(2))
    p1 = tuple(tuple(int(i == j)-p2[i][j] for j in range(2)) for i in range(2))
    zero = ((0, 0), (0, 0))
    order = matmul(p1, zero) == zero and matmul(p1, p1) == p1
    return (projection_status(J, p1), projection_status(J, p2),
            projection_status(unit, p2), order)


if __name__ == "__main__":
    print("Congruence controls:", congruence_witness())
    print("Projection and comparison:", projection_witness())
