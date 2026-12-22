"""XXXII: exact Euclidean certificates for three degree laws of Lemma 10.5."""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_rational
from itertools import combinations

from .dual_examples import determinant
from .semantics import context_equal
from .transformations import (
    Lattice, LatticeMap, TransformationDiagram, change_basis,
    prefix_inclusion, prefix_quotient,
)


def index_identity(mapping):
    """For a full-rank integral map, return index and the two squared volumes."""
    if type(mapping) is not LatticeMap:
        raise TypeError("Expected an integral lattice map")
    if mapping.source.rank != mapping.target.rank:
        raise ValueError("Index requires equal ranks")
    index = abs(determinant(mapping.matrix))
    if not index:
        raise ValueError("Index requires full rank")
    image, target = determinant(mapping.pullback()), mapping.target.det_squared
    if image != index**2 * target:
        raise ArithmeticError("Index identity failed")
    return int(index), image, target


def _psd(a):
    # For a real symmetric matrix, all principal minors characterize PSD.
    # This exponential checker is for small certificates, not optimization.
    return all(determinant(tuple(tuple(a[i][j] for j in idx) for i in idx)) >= 0
               for size in range(1, len(a) + 1)
               for idx in combinations(range(len(a)), size))


@dataclass(frozen=True)
class DegreeCertificate:
    ambient_sq: Fraction
    kernel_sq: Fraction
    quotient_sq: Fraction
    image_sq: Fraction
    bound_sq: Fraction
    rank: int
    index: int | None
    operator_bound: bool

    @property
    def exterior_bound(self):
        return self.image_sq <= self.bound_sq**self.rank * self.quotient_sq


def degree_certificate(mapping, basis, kernel_rank, norm_bound_sq):
    """Check a nonzero map with nonzero proper kernel using an adapted basis.

    The basis and squared norm bound are supplied, not discovered.
    Report the index only if the image has full rank in the target.
    A false operator bound is reported separately from the weaker determinant check.
    """
    if type(mapping) is not LatticeMap:
        raise TypeError("Expected an integral lattice map")
    norm_bound_sq = native_rational(norm_bound_sq)
    if type(norm_bound_sq) not in (int, Fraction) or norm_bound_sq <= 0:
        raise ValueError("Expected a positive exact squared norm bound")
    bound = Fraction(norm_bound_sq)
    adapted = change_basis(mapping.source, basis, "A")
    k = kernel_rank
    inclusion = prefix_inclusion(adapted.source, k, "K")
    quotient = prefix_quotient(adapted.source, k, "Q").map
    mapped = adapted.then(mapping)
    if any(x for row in inclusion.then(mapped).matrix for x in row):
        raise ValueError("Prefix not killed by the map")
    target = Lattice("N", mapping.target.gram)
    mapped = LatticeMap(adapted.source, target, mapped.matrix)
    induced = LatticeMap(quotient.target, target, tuple(row[k:] for row in mapped.matrix))
    h, g = induced.pullback(), quotient.target.gram
    image = determinant(h)
    if image <= 0:
        raise ValueError("Prefix is not the whole kernel")
    d = TransformationDiagram((inclusion, quotient, induced, mapped))
    C, I, O = d.C, d.I, d.O
    # Category product adds the shortcut; the map layer checks its value.
    triangle = O * ((C("A") * (C("Q") + I)) * C("N")) * O
    shortcut = O * (C("A") * C("N")) * O
    sides = O * ((C("A") * C("Q")) + (C("Q") * C("N"))) * O
    if not context_equal(triangle - shortcut, sides) or not d.check_commutes(triangle):
        raise ArithmeticError("Quotient triangle failed")
    if adapted.source.det_squared != inclusion.source.det_squared * quotient.target.det_squared:
        raise ArithmeticError("Additivity identity failed")
    bound_minus_image = tuple(tuple(bound*x-y for x, y in zip(gr, hr))
                              for gr, hr in zip(g, h))
    # In a quotient metric the induced operator and the original have the
    # same norm. Pull the source form back to the original adapted domain
    # as a separate exact check of the same squared bound.
    domain_bound = tuple(tuple(bound*x-y for x, y in zip(gr, hr))
                         for gr, hr in zip(adapted.source.gram, mapped.pullback()))
    certified = _psd(bound_minus_image)
    if certified != _psd(domain_bound):
        raise ArithmeticError("The kernel quotient changed the bound")
    index = index_identity(induced)[0] if induced.source.rank == target.rank else None
    answer = DegreeCertificate(adapted.source.det_squared, inclusion.source.det_squared,
                               quotient.target.det_squared, image, bound,
                               quotient.target.rank, index, certified)
    if certified and not answer.exterior_bound:
        raise ArithmeticError("Operator bound failed to imply the exterior bound")
    return answer


def worked_example(norm_bound_sq=1, target_sq=Fraction(1, 2)):
    M = Lattice("M", ((4, 2), (2, 3)))
    N = Lattice("target", ((target_sq,),))
    return degree_certificate(LatticeMap(M, N, ((2, 2),)), ((1, 0), (-1, 1)),
                              1, norm_bound_sq)


def determinant_only_control():
    """The volume comparison is not sufficient for an operator norm bound."""
    M = Lattice("M", ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
    N = Lattice("target", ((4, 0), (0, Fraction(1, 4))))
    f = LatticeMap(M, N, ((0, 1, 0), (0, 0, 1)))
    return degree_certificate(f, ((1, 0, 0), (0, 1, 0), (0, 0, 1)), 1, 1)


def main():
    print("nonorthogonal kernel and nonsaturated image:", worked_example())
    bad = determinant_only_control()
    print("operator and exterior bounds in the negative control:",
          bad.operator_bound, bad.exterior_bound)


if __name__ == "__main__":
    main()
