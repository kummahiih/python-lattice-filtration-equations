"""XXXIV: exact Gram and incidence certificates for Lemma 10.5."""

from fractions import Fraction
from ._rational import native_rational
from itertools import combinations
from math import comb, prod

from category_equations import from_operator
from .dual_examples import determinant
from .semantics import context_equal
from .transformations import Lattice


def tensor_certificate(left, right):
    """Return rank, squared covolume, and its independent power-product prediction."""
    A, B = Lattice("A", left), Lattice("B", right)
    pairs = tuple((i, j) for i in range(A.rank) for j in range(B.rank))
    gram = tuple(tuple(A.gram[i][k] * B.gram[j][l] for k, l in pairs)
                 for i, j in pairs)
    actual = determinant(gram)
    predicted = A.det_squared**B.rank * B.det_squared**A.rank
    if actual != predicted:
        raise ArithmeticError("Kronecker determinant identity failed")
    return len(pairs), actual, predicted


def wedge_incidence(rank, grade):
    """Check constant row degree on the frozen index/subset incidence graph."""
    if type(rank) is not int or type(grade) is not int or not 1 <= grade <= rank:
        raise ValueError("Expected 1 <= grade <= rank")
    indices = tuple("i:" + str(i) for i in range(rank))
    supports = tuple(combinations(range(rank), grade))
    labels = tuple("S:" + ",".join(map(str, s)) for s in supports)
    _, O, C = from_operator(lambda a, b: None)
    all_edges = O * (C(*indices) * C(*labels)) * O

    def star(i, include):
        return O * (C(indices[i]) * C(*(name for name, s in zip(labels, supports)
                                       if (i in s) == include))) * O

    yes, no = C(), C()
    for i in range(rank):
        yes, no = yes + star(i, True), no + star(i, False)
    if not context_equal(all_edges - no, yes):
        raise ArithmeticError("Incidence graph complement failed")
    row_counts = {label: 0 for label in indices}
    for edge in yes.operations:
        row_counts[edge.source] += 1
    counts = tuple(row_counts.values())
    if not (all(x == comb(rank - 1, grade - 1) for x in counts)
            and sum(counts) == grade * len(supports)):
        raise ArithmeticError("Incidence exponent failed")
    return supports, counts


def compound_gram(gram, supports):
    """Compound matrix on an ordered list of equal-cardinality supports."""
    supports = tuple(supports)
    return tuple(tuple(determinant(tuple(tuple(gram[i][j] for j in t) for i in s))
                       for t in supports) for s in supports)


def exterior_certificate(gram, grade):
    """Return exterior rank, Gram determinant, and multiplicity per base index."""
    M = Lattice("M", gram)
    supports, counts = wedge_incidence(M.rank, grade)
    # This is the matrix of all grade-size minors, not just principal minors.
    compound = compound_gram(M.gram, supports)
    actual = determinant(compound)
    if actual != M.det_squared**counts[0]:
        raise ArithmeticError("Compound determinant identity failed")
    return len(supports), actual, counts


def scaling_certificate(grams, scales, weights):
    """Return rank, weighted scale product, and det ratio.

    A real place has weight one and a complex place weight two. This
    checks exact per-place matrices, not a number field or its embeddings.
    """
    grams, scales, weights = tuple(grams), tuple(map(native_rational, scales)), tuple(weights)
    if not grams or len(grams) != len(scales) or len(grams) != len(weights):
        raise ValueError("Expected matching, nonempty place families")
    if any(type(s) not in (int, Fraction) or s <= 0 for s in scales):
        raise ValueError("Expected positive exact Gram scales")
    if any(type(w) is not int or w not in (1, 2) for w in weights):
        raise ValueError("Place weights must be one or two")
    matrices = tuple(Lattice(str(i), g) for i, g in enumerate(grams))
    rank = matrices[0].rank
    if any(M.rank != rank for M in matrices):
        raise ValueError("All places must have the same rank")
    ratios = tuple(determinant(tuple(tuple(u*x for x in row) for row in M.gram))
                   / M.det_squared for u, M in zip(scales, matrices))
    scale_product = prod(Fraction(u)**w for u, w in zip(scales, weights))
    observed = prod(d**w for d, w in zip(ratios, weights))
    if any(d != u**rank for d, u in zip(ratios, scales)) or observed != scale_product**rank:
        raise ArithmeticError("Metric scaling identity failed")
    return rank, scale_product, observed


def main():
    G, H = ((2, 1), (1, 3)), ((2, 0), (0, 3))
    print("tensor:", tensor_certificate(G, H))
    print("exterior:", exterior_certificate(((2, 1, 0), (1, 3, 0), (0, 0, 4)), 2))
    print("weighted scaling:", scaling_certificate((G, H), (4, 64), (1, 2)))


if __name__ == "__main__":
    main()
