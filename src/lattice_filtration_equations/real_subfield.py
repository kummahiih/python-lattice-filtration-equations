"""LXII: a fixed real-subfield Gram and signed-action control."""

from fractions import Fraction as F

from category_equations import from_operator

from .advanced_examples import matmul, transpose
from .dual_examples import determinant
from .semantics import context_equal
from .transformations import identity_matrix


def real_subfield_witness():
    """Trace-pairing check for the signed shift on the ordinary integer four-plane."""
    z = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0))
    zi = transpose(z)
    eye = identity_matrix(4)

    def combine(a, b, sign=1):
        return tuple(tuple(a[i][j] + sign * b[i][j] for j in range(4)) for i in range(4))

    def scaled(a, s):
        return tuple(tuple(s * a[i][j] for j in range(4)) for i in range(4))

    t, k = combine(z, zi), combine(z, zi, -1)
    frame = transpose((tuple(row[0] for row in eye), tuple(row[0] for row in t),
                       tuple(row[1] for row in eye), tuple(row[1] for row in t)))
    h = (((1, 0), (0, F(1, 2))), ((0, F(1, 2)), (1, 0)))

    def trace_at_power(entry, power):
        a, b = entry
        return (a, 2 * b, 2 * a)[power]

    trace_gram = tuple(tuple(trace_at_power(h[i // 2][j // 2], i % 2 + j % 2)
                             for j in range(4)) for i in range(4))
    ambient_pullback = matmul(transpose(frame), frame)

    _, O, C = from_operator(lambda a, b: None)
    a, b = [O * (C("input:0") * C(f"output:{j}")) * O for j in (1, 3)]
    both = a + b
    residual = both - a
    if not context_equal(residual, b):
        raise ArithmeticError("The fixed endpoint residual changed its interface")
    signed_supports_agree = tuple(i for i in range(4) if t[i][0]) == tuple(
        i for i in range(4) if k[i][0])
    return ((abs(determinant(frame)), trace_gram == ambient_pullback),
            (t == transpose(t), matmul(t, t) == scaled(eye, 2)),
            (signed_supports_agree, k == scaled(transpose(k), -1),
             matmul(k, k) == scaled(eye, -2)),
            tuple(sorted(edge.sink for edge in residual.operations)))


if __name__ == "__main__":
    print("Trace metric and signed controls:", real_subfield_witness())
