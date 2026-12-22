"""CXLIV: saturated exact minima stages inside agreement domains.

Reuse the bounded CII successive-minima solver and CXLII integral kernel
certificates. No approximation oracle or unrestricted rank claim.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational

from .agreement_filtration import AgreementFiltration, _match
from .euclidean_minima import MinimaCertificate, successive_minima
from .guarded_composition import _replacement
from .saturated_agreement import IntegralKernel, integral_kernel
from .transformations import Lattice, LatticeMap, matmul, transpose


def saturated_span(vectors, ambient_rank):
    """Integer points in the rational span of integral row vectors.

    First compute the integral annihilator, then its integral kernel.
    The second kernel is the saturation, not the original generator span.
    No Euclidean metric is needed for this coefficient-pairing operation.
    """
    annihilator = integral_kernel(vectors, ambient_rank)
    return integral_kernel(transpose(annihilator.columns), ambient_rank)


@dataclass(frozen=True)
class MinimaStage:
    squared_radius: F
    kernel: IntegralKernel
    inclusion: LatticeMap
    ambient_entry: LatticeMap
    restricted: LatticeMap
    canonical_index: int | None

    @property
    def rank(self):
        return self.kernel.rank


def _stages(flag, minima):
    if (type(flag) is not AgreementFiltration or not flag.verify()
            or not flag.domain.rank or type(minima) is not MinimaCertificate
            or minima.lattice != flag.domain.inclusion.source):
        raise ValueError("Expected a positive verified agreement flag and matching minima")
    j, c = flag.domain.inclusion, flag.domain.composition
    used = {j.source.name, j.target.name, c.replacement.target.name}
    for step in c.steps:
        e = _replacement(step)
        used.update((e.source.name,e.target.name))
    used.update(s.inclusion.source.name for s in flag.stages)
    stages = []
    for r, q in enumerate(minima.squared_minima, 1):
        # Equal thresholds form one stage, irrespective of witness order.
        if r < j.source.rank and q == minima.squared_minima[r]:
            continue
        k = saturated_span(minima.vectors[:r], j.source.rank)
        if k.rank != r:
            raise ArithmeticError("Independent minima prefix has incorrect span rank")
        for vector in minima.vectors[:r]:
            k.coordinates(vector)
        name = f"W{r}"
        while name in used:
            name = "_" + name
        used.add(name)
        cols = k.columns
        gram = matmul(transpose(cols),matmul(j.source.gram,cols))
        entry = LatticeMap(Lattice(name,gram),j.source,cols)
        ambient = entry.then(j)
        direct = c.restricted_map(ambient)
        if (not entry.is_isometric_embedding or not ambient.is_isometric_embedding
                or direct != entry.then(flag.domain.restricted_map())):
            raise ArithmeticError("Minima stage restriction failed")
        stages.append(MinimaStage(q,k,entry,ambient,direct,_match(flag,k)))
    # Check actual nested sublattices, not only increasing dimensions.
    for a,b in zip(stages,stages[1:]):
        for col in transpose(a.kernel.columns):
            b.kernel.coordinates(col)
    return tuple(stages)


@dataclass(frozen=True)
class AgreementMinima:
    flag: AgreementFiltration
    minima: MinimaCertificate
    stages: tuple

    @property
    def ranks(self):
        return (0,) + tuple(s.rank for s in self.stages)

    def verify(self, *, max_candidates=100_000):
        try:
            if (type(self.minima) is not MinimaCertificate
                    or not self.minima.verify(max_candidates=max_candidates)
                    or type(self.stages) is not tuple):
                return False
            for s in self.stages:
                if (type(s) is not MinimaStage
                        or type(s.squared_radius) not in (int,F)
                        or type(s.kernel) is not IntegralKernel or not s.kernel.verify()
                        or any(type(m) is not LatticeMap for m in
                               (s.inclusion,s.ambient_entry,s.restricted))
                        or (s.canonical_index is not None
                            and type(s.canonical_index) is not int)):
                    return False
            return self.stages == _stages(self.flag,self.minima)
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False

    def stage_at(self, squared_radius, *, max_candidates=100_000):
        """Largest exact short-span stage at a supplied squared threshold.

        None denotes the zero stage. This is a span cutoff, not a bound
        on all vectors in that lattice or on the target map's norm.
        """
        squared_radius = native_rational(squared_radius)
        if (type(squared_radius) not in (int,F) or squared_radius < 0
                or not self.verify(max_candidates=max_candidates)):
            raise ValueError("Expected exact nonnegative radius and verified minima")
        return next((s for s in reversed(self.stages)
                     if s.squared_radius <= squared_radius),None)


def agreement_minima(flag, *, max_candidates=100_000):
    """Exact length stages and canonical matches, on supported kernel charts.

    The kernel must have positive rank at most four, and enumeration is
    bounded by the existing CII certified box budget.
    """
    if type(flag) is not AgreementFiltration or not flag.verify() or not flag.domain.rank:
        raise ValueError("Expected positive verified agreement flag")
    m = successive_minima(flag.domain.inclusion.source,max_candidates=max_candidates)
    return AgreementMinima(flag,m,_stages(flag,m))


def tilted_example():
    """A proper rank-two kernel in an orthogonal ambient rank-three chart."""
    from .agreement_filtration import reversal_example, agreement_filtration
    return agreement_filtration(reversal_example((3,3,4),(1,1,1)))


def main():
    from .agreement_filtration import compare_inherited, reversal_example, agreement_filtration
    from .symbolic_maps import prove_equal
    from .transformations import TransformationDiagram
    for f in (tilted_example(),agreement_filtration(reversal_example())):
        m = agreement_minima(f)
        inherited = compare_inherited(f)
        assert m.verify() and inherited.verify()
        print("Minima:",tuple(str(q) for q in m.minima.squared_minima))
        print("Intrinsic degree ranks:",f.ranks)
        print("Minima ranks:",m.ranks)
        print("Canonical matches:",tuple(s.canonical_index for s in m.stages))
        print("Inherited ranks:",tuple(s.rank for s in inherited.stages))
        for s in m.stages:
            c = f.domain.composition
            assert prove_equal(*c.restricted_expressions(s.ambient_entry))
            diagram = TransformationDiagram((s.ambient_entry,c.replacement,s.restricted))
            C,I = diagram.C,diagram.I
            a,b,t = s.ambient_entry.source.name,s.ambient_entry.target.name,s.restricted.target.name
            assert diagram.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                          C(a)*(C(b)+I)*C(t))


if __name__ == "__main__":
    main()
