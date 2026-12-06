"""CXXIX: exact ordered-kernel agreement on a canonical lattice stage."""

from dataclasses import dataclass
from fractions import Fraction as F

from sympy import Matrix

from .dual_examples import determinant, rational_filtration, restricted_gram
from .transformations import Lattice, LatticeMap, exact_matrix, matmul, transpose


def canonical_stage_inclusion(lattice, stage_index, name="S"):
    """Return the proper positive-rank canonical stage in its solver basis.

    Supported charts are those of rational_filtration: orthogonal rational
    Grams in any positive rank and arbitrary positive-definite rational
    Grams in rank two. The full adapted basis certifies saturation.
    """
    if not isinstance(lattice, Lattice) or type(stage_index) is not int:
        raise ValueError("Expected a typed lattice and integer stage index")
    flag = rational_filtration(lattice.gram)
    if not 0 < stage_index < len(flag)-1:
        raise ValueError("Expected an actual positive proper canonical stage")
    stage = flag[stage_index]
    full = flag[-1].basis
    if (len(full) != lattice.rank
            or any(len(row) != lattice.rank or any(type(x) is not int for x in row)
                   for row in full)
            or abs(determinant(full)) != 1
            or full[:stage.rank] != stage.basis):
        raise ArithmeticError("Canonical stage is not a saturated integral prefix")
    sub = Lattice(name, restricted_gram(lattice.gram, stage.basis))
    inclusion = LatticeMap(sub, lattice, transpose(stage.basis))
    if sub.det_squared != stage.det_squared or not inclusion.is_isometric_embedding:
        raise ArithmeticError("Stage inclusion metric mismatch")
    return inclusion


@dataclass(frozen=True)
class OrderedKernelCertificate:
    """Rational reference and integral replacement, equal on the whole guard kernel.

    The reference matrix uses the source and target charts of replacement.
    It need not be integral on the ambient lattice and is not a LatticeMap.
    The later map is a supplied integral detector, not inferred from a Weyl
    representation. Its entire integral kernel must be the canonical stage.
    """

    reference: tuple
    replacement: LatticeMap
    later: LatticeMap
    stage_index: int
    inclusion: LatticeMap

    def verify(self):
        """Replay the typed, canonical, saturation, kernel and equality checks."""
        try:
            if not all(isinstance(m, LatticeMap) for m in
                       (self.replacement, self.later, self.inclusion)):
                return False
            e, b, j = self.replacement, self.later, self.inclusion
            if b.source != e.source or j.target != e.source:
                return False
            # Directly constructed certificates must be immutable and
            # replayable; factories normalize ordinary matrix inputs.
            if (type(self.reference) is not tuple
                    or any(type(row) is not tuple for row in self.reference)):
                return False
            r = exact_matrix(self.reference, e.target.rank, e.source.rank)
            expected = canonical_stage_inclusion(e.source, self.stage_index,
                                                 j.source.name)
            if j != expected:
                return False
            # A unimodular prefix spans its full integral saturation.
            # Annihilation and complementary rational rank identify ker B.
            if any(x != 0 for row in matmul(b.matrix, j.matrix) for x in row):
                return False
            if Matrix(b.matrix).rank() != e.source.rank-j.source.rank:
                return False
            return matmul(r, j.matrix) == j.then(e).matrix
        except (ValueError, TypeError, AttributeError, IndexError,
                ArithmeticError, NotImplementedError):
            return False

    def restricted_map(self):
        """Materialize an integral typed map only on the certified stage."""
        if not self.verify():
            raise ValueError("Invalid ordered-kernel agreement certificate")
        e, j = self.replacement, self.inclusion
        return LatticeMap(j.source, e.target, matmul(self.reference, j.matrix))


def certify_ordered_kernel(reference, replacement, later, stage_index=1, *,
                           stage_name="S"):
    """Certify equality on an actual canonical stage equal to ker(later).

    A rational reference is allowed, but both maps must use the declared
    replacement charts. Reject a larger or smaller kernel, unsupported
    canonical chart, or a replacement failing on even one stage generator.
    """
    if not isinstance(replacement, LatticeMap) or not isinstance(later, LatticeMap):
        raise ValueError("Expected typed replacement and later-component maps")
    r = exact_matrix(reference, replacement.target.rank, replacement.source.rank)
    j = canonical_stage_inclusion(replacement.source, stage_index, stage_name)
    c = OrderedKernelCertificate(r, replacement, later, stage_index, j)
    if not c.verify():
        raise ValueError("Ordered-kernel agreement failed")
    return c


def worked_example():
    """Identity and shear agree on the short canonical axis, not globally."""
    l = Lattice("L", ((1, 0), (0, 4)))
    t = Lattice("T", l.gram)
    b = LatticeMap(l, Lattice("B", ((4,),)), ((0, 1),))
    e = LatticeMap(l, t, ((1, 1), (0, 1)))
    return certify_ordered_kernel(((1, 0), (0, 1)), e, b)


def main():
    from .transformations import TransformationDiagram
    c = worked_example()
    restricted = c.restricted_map()
    diagram = TransformationDiagram((c.inclusion, c.replacement, restricted))
    C, I = diagram.C, diagram.I
    expanded = C("S")*C("L")*C("T") + C("S")*C("T")
    compact = C("S")*(C("L")+I)*C("T")
    print("Ambient agreement:", c.reference == c.replacement.matrix)
    print("Stage agreement:", c.verify(), restricted.matrix)
    print("Commuting restricted category rewrite:",
          diagram.verify_rewrite(expanded, compact))


if __name__ == "__main__":
    main()
