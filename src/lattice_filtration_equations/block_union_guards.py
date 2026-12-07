"""CXXXVIII: moment-ranked, nonnested unions of orthogonal slope blocks."""
from dataclasses import dataclass
from fractions import Fraction as F

from .filtration_concentration import orthogonal_filtration_moments
from .dual_examples import rational_filtration
from .slope_admissibility import InjectionVolumeCertificate, certify_injection
from .transformations import Lattice, LatticeMap, exact_matrix, matmul


@dataclass(frozen=True)
class BlockCandidate:
    blocks: tuple  # zero-based indices of successive slope quotient blocks
    replacement: LatticeMap


def _axes(profile, blocks):
    if (type(blocks) is not tuple or not blocks
            or any(type(i) is not int or not 0 <= i < len(profile.stages)
                   for i in blocks)
            or tuple(sorted(set(blocks))) != blocks
            or len(blocks) == len(profile.stages)):
        raise ValueError("Expected a sorted nonempty proper subset of whole slope blocks")
    return tuple(sorted(i for j in blocks for i in profile.stages[j].axes))


def _charts(source, axes, target):
    complement = tuple(i for i in range(source.rank) if i not in axes)
    def subgram(indices):
        return tuple(tuple(source.gram[i][j] for j in indices) for i in indices)
    name = "S"
    while name in (source.name, target.name):
        name = "_" + name
    other = "Q"
    while other in (source.name, target.name, name):
        other = "_" + other
    sub = Lattice(name, subgram(axes))
    quotient = Lattice(other, subgram(complement))
    entry = LatticeMap(sub, source, tuple(tuple(int(i == j) for j in axes)
                                         for i in range(source.rank)))
    detector = LatticeMap(source, quotient, tuple(tuple(int(i == j)
                          for j in range(source.rank)) for i in complement))
    return entry, detector


@dataclass(frozen=True)
class BlockGuardWitness:
    reference: tuple
    candidate: BlockCandidate
    inclusion: LatticeMap
    detector: LatticeMap
    injection: InjectionVolumeCertificate

    def verify(self):
        try:
            if (type(self.reference) is not tuple
                    or any(type(row) is not tuple for row in self.reference)
                    or type(self.injection) is not InjectionVolumeCertificate
                    or not self.injection.verify()):
                return False
            a = self.injection.admission
            return self == certify_block_guard(self.reference, self.candidate,
                      norm_squared_bound=a.norm_squared_bound,
                      minimum_index=a.minimum_index, max_entries=a.max_entries)
        except (ValueError, TypeError, AttributeError, ArithmeticError, NotImplementedError):
            return False

    def restricted_map(self):
        if not self.verify():
            raise ValueError("Invalid block guard witness")
        return self.injection.mapping


def _budget(candidate, max_entries, norm_squared_bound, minimum_index):
    if (type(candidate) is not BlockCandidate
            or type(candidate.replacement) is not LatticeMap
            or type(max_entries) is not int or max_entries < 1
            or type(norm_squared_bound) not in (int, F) or norm_squared_bound <= 0
            or type(minimum_index) is not int or minimum_index < 1):
        raise ValueError("Invalid typed candidate or exact budget")
    e = candidate.replacement
    if max(e.source.rank, e.target.rank)**2 > max_entries:
        raise ValueError("Chart exceeds entry budget")
    return e


def certify_block_guard(reference, candidate, *, norm_squared_bound,
                        minimum_index=1, max_entries=4096):
    """Certify a saturated coordinate summand, not necessarily a canonical stage."""
    e = _budget(candidate, max_entries, norm_squared_bound, minimum_index)
    r = exact_matrix(reference, e.target.rank, e.source.rank)
    profile = orthogonal_filtration_moments(e.source)
    axes = _axes(profile, candidate.blocks)
    entry, detector = _charts(e.source, axes, e.target)
    if not entry.is_isometric_embedding:
        raise ArithmeticError("Coordinate inclusion metric mismatch")
    # Complementary coordinate projection has exactly this integral kernel.
    restricted = entry.then(e)
    if matmul(r, entry.matrix) != restricted.matrix:
        raise ValueError("Reference disagrees on the selected block union")
    injection = certify_injection(restricted, norm_squared_bound,
                                  minimum_index=minimum_index, max_entries=max_entries)
    return BlockGuardWitness(r, candidate, entry, detector, injection)


@dataclass(frozen=True)
class BlockSearch:
    mean_shares: tuple
    variance_shares: tuple
    ranks: tuple
    order: tuple
    attempted: tuple
    witness: BlockGuardWitness | None

    @property
    def winner(self):
        return self.attempted[-1] if self.witness is not None else None


def select_block_guard(reference, candidates, *, objective, max_rank,
                       norm_squared_bound, minimum_index=1, max_entries=4096):
    """First feasible supplied candidate in exact descending objective order."""
    if (type(candidates) is not tuple or not 1 <= len(candidates) <= 128
            or objective not in ("mean", "variance") or type(objective) is not str
            or type(max_rank) is not int or max_rank < 1):
        raise ValueError("Invalid finite search specification")
    maps = tuple(_budget(c, max_entries, norm_squared_bound, minimum_index)
                 for c in candidates)
    source, target = maps[0].source, maps[0].target
    if any((e.source, e.target) != (source, target) for e in maps):
        raise ValueError("All maps must share the typed charts")
    r = exact_matrix(reference, target.rank, source.rank)
    profile = orthogonal_filtration_moments(source)
    rational_filtration(target.gram)  # unsupported target is an input error
    axes = tuple(_axes(profile, c.blocks) for c in candidates)
    ranks = tuple(len(a) for a in axes)
    mean = tuple(sum((profile.stages[j].mean_share for j in c.blocks), F(0))
                 for c in candidates)
    variance = tuple(sum((profile.stages[j].variance_share for j in c.blocks), F(0))
                     for c in candidates)
    scores = mean if objective == "mean" else variance
    order = tuple(sorted(range(len(candidates)), key=lambda i: (-scores[i], i)))
    attempted = []
    for i in order:
        attempted.append(i)
        if ranks[i] > min(max_rank, target.rank):
            continue
        try:
            witness = certify_block_guard(r, candidates[i],
                          norm_squared_bound=norm_squared_bound,
                          minimum_index=minimum_index, max_entries=max_entries)
        except ValueError:
            continue
        if not witness.verify():
            raise ArithmeticError("Block witness replay failed")
        return BlockSearch(mean, variance, ranks, order, tuple(attempted), witness)
    return BlockSearch(mean, variance, ranks, order, tuple(attempted), None)


def worked_example():
    g = tuple(tuple(w if i == j else 0 for j in range(4))
              for i, w in enumerate((1, 5, 6, 9)))
    source, target = Lattice("L", g), Lattice("T", g)
    reference = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    # Both maps disagree outside their selected domains.
    def candidate(blocks):
        matrix = tuple(tuple((1 if j in blocks else 2) if i == j else 0
                             for j in range(4)) for i in range(4))
        return BlockCandidate(blocks, LatticeMap(source, target, matrix))
    return reference, (candidate((0, 3)), candidate((1, 2)))


def main():
    from .transformations import TransformationDiagram
    r, candidates = worked_example()
    for objective in ("mean", "variance"):
        result = select_block_guard(r, candidates, objective=objective,
                                    max_rank=2, norm_squared_bound=1)
        w = result.witness
        diagram = TransformationDiagram((w.inclusion, w.candidate.replacement,
                                         w.restricted_map()))
        C, I = diagram.C, diagram.I
        assert diagram.verify_rewrite(C("S")*C("L")*C("T") + C("S")*C("T"),
                                      C("S")*(C("L")+I)*C("T"))
        print(objective, result.winner, result.mean_shares, result.variance_shares)


if __name__ == "__main__":
    main()
