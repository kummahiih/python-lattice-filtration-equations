"""XXXIII: exact Euclidean quotient/annihilator isometries of Lemma 10.5."""

from dataclasses import dataclass

from .advanced_examples import matmul, transpose
from .semantics import context_equal
from .transformations import (
    Lattice, LatticeMap, TransformationDiagram, change_basis, identity_matrix,
    prefix_inclusion, prefix_quotient,
)


def _triangle(i, q):
    direct = i.then(q)
    d = TransformationDiagram((i, q, direct))
    C, I, O = d.C, d.I, d.O
    x, y, z = (p.name for p in (i.source, i.target, q.target))
    compact = O * ((C(x) * (C(y) + I)) * C(z)) * O
    explicit = O * ((C(x)*C(y)) + (C(y)*C(z)) + (C(x)*C(z))) * O
    if not context_equal(compact, explicit) or not d.check_commutes(compact):
        raise ArithmeticError("Typed triangle failed")
    return {(e.source, e.sink) for e in compact.operations}, direct


@dataclass(frozen=True)
class DualityCertificate:
    quotient_gram: tuple
    annihilator_gram: tuple
    dual_quotient_gram: tuple
    sublattice_dual_gram: tuple
    quotient_transpose: tuple
    quotient_adjoint: tuple


def duality_certificate(gram, basis, subrank):
    """Certify a nonzero proper saturated prefix in a supplied integral basis."""
    M = change_basis(Lattice("M", gram), basis, "A").source
    k, n = subrank, M.rank
    i = prefix_inclusion(M, k, "W")
    q = prefix_quotient(M, k, "Q").map
    qd, idual = q.dual(), i.dual()
    primal, zero = _triangle(i, q)
    dual, dzero = _triangle(qd, idual)
    rename = {p.name: p.dual().name for p in (i.source, M, q.target)}
    if dual != {(rename[b], rename[a]) for a, b in primal} or dzero != zero.dual():
        raise ArithmeticError("Graph reversal and typed duality disagree")
    if any(x for row in zero.matrix for x in row):
        raise ArithmeticError("Expected the zero composite")

    # In the dual basis the coordinates annihilating W are the last n-k.
    # Reorder them to a prefix to project for the true metric quotient.
    J = identity_matrix(n)
    perm = transpose(J[k:] + J[:k])
    reordered = change_basis(qd.target, perm, "B")
    ann = prefix_inclusion(reordered.source, n-k, "Ann")
    coann = prefix_quotient(reordered.source, n-k, "D").map
    onto_ann = LatticeMap(qd.source, ann.source, identity_matrix(n-k))
    onto_wdual = LatticeMap(coann.target, idual.target, identity_matrix(k))
    if (not onto_ann.is_isometric_isomorphism or not onto_wdual.is_isometric_isomorphism
            or onto_ann.then(ann).then(reordered) != qd
            or reordered.then(idual) != coann.then(onto_wdual)):
        raise ArithmeticError("Dual quotient/subobject isometries failed")
    adjoint = matmul(qd.target.gram, matmul(qd.matrix, q.target.gram))
    return DualityCertificate(q.target.gram, ann.source.gram, coann.target.gram,
                              idual.target.gram, qd.matrix, adjoint)


def worked_example():
    return duality_certificate(((4, 2), (2, 3)), ((1, 0), (0, 1)), 1)


def main():
    c = worked_example()
    print("quotient and annihilator Grams:", c.quotient_gram, c.annihilator_gram)
    print("dual quotient and dual sublattice Grams:",
          c.dual_quotient_gram, c.sublattice_dual_gram)
    print("algebraic transpose and metric adjoint:", c.quotient_transpose, c.quotient_adjoint)


if __name__ == "__main__":
    main()
