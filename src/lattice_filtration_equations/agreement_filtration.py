"""CXLIII: intrinsic canonical flags of complete agreement kernels."""
from dataclasses import dataclass
from fractions import Fraction as F

from .dual_examples import determinant, inverse, rational_filtration, restricted_gram
from .guarded_composition import _replacement, compose_guarded
from .saturated_agreement import (
    IntegralKernel, SaturatedAgreementDomain, integral_kernel,
    saturated_agreement_domain,
)
from .transformations import Lattice, LatticeMap, matmul, transpose


def _flag(lattice):
    flag = rational_filtration(lattice.gram)
    full = flag[-1].basis
    n = lattice.rank
    if (len(full) != n or any(len(row) != n or any(type(x) is not int
            for x in row) for row in full) or abs(determinant(full)) != 1
            or flag[0].basis != () or flag[0].det_squared != 1):
        raise ArithmeticError("Incomplete unimodular canonical flag")
    previous, last = flag[0], None
    for stage in flag[1:]:
        r = stage.rank - previous.rank
        d = determinant(restricted_gram(lattice.gram, stage.basis))
        q = d / previous.det_squared
        if (r <= 0 or stage.basis != full[:stage.rank] or d != stage.det_squared
                or q != stage.quotient_det_squared or r != stage.quotient_rank
                or (last is not None and last[0]**r >= q**last[1])):
            raise ArithmeticError("Inconsistent canonical flag metric or slope")
        previous, last = stage, (q, r)
    return flag


@dataclass(frozen=True)
class AgreementStage:
    """Positive intrinsic stage, in kernel and ambient charts."""
    inclusion: LatticeMap
    ambient_entry: LatticeMap
    restricted: LatticeMap
    quotient_rank: int
    quotient_det_squared: F

    @property
    def rank(self):
        return self.inclusion.source.rank


def _stages(domain):
    if type(domain) is not SaturatedAgreementDomain or not domain.verify():
        raise ValueError("Expected verified saturated agreement domain")
    if not domain.rank:
        return ()
    j, c = domain.inclusion, domain.composition
    used = {j.source.name, j.target.name, c.replacement.target.name}
    for step in c.steps:
        e = _replacement(step)
        used.update((e.source.name, e.target.name))
    stages = []
    for stage in _flag(j.source)[1:]:
        name = f"K{stage.rank}"
        while name in used:
            name = "_" + name
        used.add(name)
        sub = Lattice(name, restricted_gram(j.source.gram, stage.basis))
        entry = LatticeMap(sub, j.source, transpose(stage.basis))
        ambient = entry.then(j)
        direct = c.restricted_map(ambient)
        if (not entry.is_isometric_embedding or not ambient.is_isometric_embedding
                or direct != entry.then(domain.restricted_map())):
            raise ArithmeticError("Intrinsic stage restriction failed")
        stages.append(AgreementStage(entry, ambient, direct,
                                     stage.quotient_rank, stage.quotient_det_squared))
    return tuple(stages)


@dataclass(frozen=True)
class AgreementFiltration:
    domain: SaturatedAgreementDomain
    stages: tuple

    @property
    def ranks(self):
        return (0,) + tuple(s.rank for s in self.stages)

    def verify(self):
        try:
            if type(self.stages) is not tuple:
                return False
            for s in self.stages:
                if (type(s) is not AgreementStage or type(s.quotient_rank) is not int
                        or type(s.quotient_det_squared) not in (int,F)
                        or any(type(m) is not LatticeMap for m in
                               (s.inclusion,s.ambient_entry,s.restricted))):
                    return False
            return self.stages == _stages(self.domain)
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False

    def stage_map(self, stage_index):
        """Return the already checked restricted map of a positive stage."""
        if (not self.verify() or type(stage_index) is not int
                or not 1 <= stage_index <= len(self.stages)):
            raise ValueError("Expected a verified positive stage index")
        return self.stages[stage_index-1].restricted


def agreement_filtration(domain):
    """Use the existing rational solver on the induced kernel metric.

    Supported: orthogonal rational Gram in any positive rank, or any
    positive definite rational rank-two Gram, in the supplied chart.
    A zero domain has just the implicit rank-zero stage.
    """
    return AgreementFiltration(domain, _stages(domain))


@dataclass(frozen=True)
class InheritedStage:
    ambient_rank: int
    kernel: IntegralKernel
    intrinsic_index: int | None

    @property
    def rank(self):
        return self.kernel.rank


def _ambient_rows(flag):
    """Rows of the inverse of the ambient full adapted column basis."""
    return inverse(transpose(flag[-1].basis))


def _match(filtration, kernel):
    if kernel.rank == 0:
        return 0
    for i, stage in enumerate(filtration.stages, 1):
        if stage.rank != kernel.rank:
            continue
        # Both sublattices are saturated. Equal rank and containment suffice.
        try:
            for col in transpose(stage.inclusion.matrix):
                kernel.coordinates(tuple(int(x) for x in col))
        except ValueError:
            continue
        return i
    return None


def _inherited(filtration):
    if type(filtration) is not AgreementFiltration or not filtration.verify():
        raise ValueError("Expected a verified intrinsic filtration")
    if not filtration.domain.rank:
        raise ValueError("Inherited comparison requires positive kernel rank")
    j = filtration.domain.inclusion
    flag = _flag(j.target)
    coords = matmul(_ambient_rows(flag), j.matrix)
    return tuple(InheritedStage(s.rank, k, _match(filtration,k))
                 for s in flag
                 for k in (integral_kernel(coords[s.rank:],j.source.rank),))


@dataclass(frozen=True)
class InheritedComparison:
    filtration: AgreementFiltration
    stages: tuple

    def verify(self):
        try:
            if type(self.stages) is not tuple:
                return False
            if any(type(s) is not InheritedStage or type(s.ambient_rank) is not int
                   or type(s.kernel) is not IntegralKernel or not s.kernel.verify()
                   or (s.intrinsic_index is not None and type(s.intrinsic_index) is not int)
                   for s in self.stages):
                return False
            return self.stages == _inherited(self.filtration)
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False


def compare_inherited(filtration):
    """Intersect the ambient canonical flag with K, using exact kernels.

    Keep repeated intersections; report which, if any, equal an intrinsic
    stage as a sublattice, not just as a rank. The ambient solver must
    also support the ambient chart. The zero-kernel comparison is excluded.
    """
    return InheritedComparison(filtration, _inherited(filtration))


def reversal_example(weights=(1,4,9), row=(1,3,0)):
    from .ordered_kernel import worked_example
    a = worked_example()
    source = Lattice("P",tuple(tuple(w if i == j else 0
                      for j in range(len(weights))) for i,w in enumerate(weights)))
    entry = LatticeMap(source,a.replacement.source,
                       ((0,)*(len(weights)-1)+(1,),tuple(row)))
    return saturated_agreement_domain(compose_guarded(entry,a))


def main():
    from .composed_block_guards import worked_example
    from .symbolic_maps import prove_equal
    from .transformations import TransformationDiagram
    for domain in (saturated_agreement_domain(worked_example()),reversal_example()):
        f = agreement_filtration(domain)
        c = compare_inherited(f)
        assert f.verify() and c.verify()
        print("Intrinsic ranks:", f.ranks)
        print("Intrinsic quotient squared covolumes:",
              tuple(str(s.quotient_det_squared) for s in f.stages))
        print("Inherited ranks:", tuple(s.rank for s in c.stages))
        print("Matching intrinsic stages:", tuple(s.intrinsic_index for s in c.stages))
        for s in f.stages:
            assert prove_equal(*domain.composition.restricted_expressions(s.ambient_entry))
            diagram = TransformationDiagram((s.ambient_entry,
                            domain.composition.replacement,s.restricted))
            C,I = diagram.C,diagram.I
            a,b,t = s.ambient_entry.source.name,s.ambient_entry.target.name,s.restricted.target.name
            assert diagram.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                          C(a)*(C(b)+I)*C(t))


if __name__ == "__main__":
    main()
