"""CXXXIX: maximal whole-block domain of a guarded lattice composition."""
from dataclasses import dataclass
from fractions import Fraction as F

from .block_union_guards import BlockCandidate, BlockGuardWitness, certify_block_guard
from .filtration_concentration import orthogonal_filtration_moments
from .guarded_composition import GuardedComposition, compose_guarded
from .transformations import Lattice, LatticeMap, identity_matrix


@dataclass(frozen=True)
class ComposedBlockDomain:
    """Largest union of whole source slope blocks satisfying all guard rows.

    This is not a general kernel basis, canonical stage, or an injection
    certificate. Empty domains have no positive-rank typed inclusion.
    """
    composition: GuardedComposition
    blocks: tuple
    inclusion: LatticeMap | None
    mean_share: F
    variance_share: F

    @property
    def rank(self):
        return 0 if self.inclusion is None else self.inclusion.source.rank

    def verify(self):
        try:
            if (type(self.composition) is not GuardedComposition
                    or type(self.blocks) is not tuple
                    or any(type(i) is not int for i in self.blocks)
                    or type(self.mean_share) not in (int, F)
                    or type(self.variance_share) not in (int, F)
                    or (self.inclusion is not None
                        and type(self.inclusion) is not LatticeMap)):
                return False
            return self == maximal_block_domain(self.composition)
        except (ValueError, TypeError, AttributeError, ArithmeticError, NotImplementedError):
            return False

    def restricted_map(self):
        if not self.verify() or self.inclusion is None:
            raise ValueError("Expected a verified positive-rank block domain")
        return self.composition.restricted_map(self.inclusion)


def maximal_block_domain(composition):
    """Scan all generators of each whole block in the original chart.

    A block is admissible iff all its columns vanish in every pulled-back
    detector. No cancellation between separate blocks or individual axes
    is used to admit an entire block. All admissible blocks may coexist.
    """
    if type(composition) is not GuardedComposition or not composition.verify():
        raise ValueError("Expected a verified guarded composition")
    source = composition.replacement.source
    profile = orthogonal_filtration_moments(source)
    rows = tuple(row for g in composition.guards for row in g.matrix)
    blocks = tuple(i for i, stage in enumerate(profile.stages)
                   if all(row[j] == 0 for row in rows for j in stage.axes))
    axes = tuple(sorted(j for i in blocks for j in profile.stages[i].axes))
    mean = sum((profile.stages[i].mean_share for i in blocks), F(0))
    variance = sum((profile.stages[i].variance_share for i in blocks), F(0))
    entry = None
    if axes:
        name = "S"
        used = {composition.replacement.source.name, composition.replacement.target.name}
        for step in composition.steps:
            e = (step if isinstance(step, LatticeMap) else
                 step.candidate.replacement if type(step) is BlockGuardWitness
                 else step.replacement)
            used.update((e.source.name, e.target.name))
        while name in used:
            name = "_" + name
        gram = tuple(tuple(source.gram[i][j] for j in axes) for i in axes)
        entry = LatticeMap(Lattice(name, gram), source,
                           tuple(tuple(int(i == j) for j in axes)
                                 for i in range(source.rank)))
        if not entry.is_isometric_embedding:
            raise ArithmeticError("Block inclusion metric mismatch")
        composition.restricted_map(entry)  # independently check all rows and equality
    return ComposedBlockDomain(composition, blocks, entry, mean, variance)


def _diagonal(name, weights):
    return Lattice(name, tuple(tuple(w if i == j else 0
                                     for j in range(len(weights)))
                               for i, w in enumerate(weights)))


def worked_example():
    source = _diagonal("L", (1, 1, 4, 9))
    middle = _diagonal("M", (1, 2, 4, 9))
    target = Lattice("T", middle.gram)
    r1 = ((1,0,0,0), (1,1,0,0), (0,0,1,0), (0,0,0,1))
    e1 = LatticeMap(source, middle,
                   ((1,0,0,0), (1,1,0,0), (0,0,1,0), (0,0,0,2)))
    e2 = LatticeMap(middle, target,
                   ((1,0,0,0), (0,2,0,0), (0,0,1,0), (0,0,0,2)))
    a = certify_block_guard(r1, BlockCandidate((0,1), e1),
                           norm_squared_bound=6)
    b = certify_block_guard(identity_matrix(4), BlockCandidate((0,2), e2),
                           norm_squared_bound=1)
    return compose_guarded(a, b)


def main():
    from .symbolic_maps import prove_equal
    from .transformations import TransformationDiagram
    composition = worked_example()
    domain = maximal_block_domain(composition)
    print("Whole blocks:", domain.blocks, "rank:", domain.rank)
    print("Common kernel dimension:", composition.kernel_dimension)
    print("Moment shares:", domain.mean_share, domain.variance_share)
    assert domain.verify()
    assert prove_equal(*composition.restricted_expressions(domain.inclusion))
    d = TransformationDiagram((domain.inclusion, composition.replacement,
                               domain.restricted_map()))
    C, I = d.C, d.I
    assert d.verify_rewrite(C("S")*C("L")*C("T") + C("S")*C("T"),
                            C("S")*(C("L")+I)*C("T"))


if __name__ == "__main__":
    main()
