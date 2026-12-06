"""CXXXVII: exact moment-guided selection of supplied canonical guards."""
from dataclasses import dataclass
from fractions import Fraction as F

from sympy import Matrix

from .dual_examples import rational_filtration
from .filtration_concentration import orthogonal_filtration_moments
from .ordered_kernel import OrderedKernelCertificate, certify_ordered_kernel
from .slope_admissibility import InjectionVolumeCertificate, certify_injection
from .transformations import Lattice, LatticeMap, exact_matrix, identity_matrix


@dataclass(frozen=True)
class GuardCandidate:
    stage_index: int
    replacement: LatticeMap
    detector: LatticeMap


@dataclass(frozen=True)
class GuardWitness:
    agreement: OrderedKernelCertificate
    injection: InjectionVolumeCertificate

    def verify(self):
        """Check both independent obligations and their common restricted map."""
        try:
            return (type(self.agreement) is OrderedKernelCertificate
                    and type(self.injection) is InjectionVolumeCertificate
                    and self.agreement.verify() and self.injection.verify()
                    and self.agreement.restricted_map() == self.injection.mapping)
        except (ValueError, TypeError, AttributeError, ArithmeticError, NotImplementedError):
            return False


@dataclass(frozen=True)
class GuardSearch:
    """Search report, not a proof of global optimality over unknown maps."""
    ranks: tuple
    mean_shares: tuple
    variance_shares: tuple
    order: tuple
    attempts: tuple
    witness: GuardWitness | None

    @property
    def winner(self):
        return self.attempts[-1][0] if self.witness is not None else None


def select_guard(reference, candidates, *, max_rank, norm_squared_bound,
                 minimum_index=1, max_entries=4096, guided=True):
    """Select a supplied positive proper canonical prefix and parallel map.

    Orthogonal rational source chart, supported rational target chart.
    Both moment objectives have identical order on nested stages.
    Ties preserve input order. False candidate guards are rejected; malformed
    input or unsupported charts fail explicitly. A norm/index certificate
    is attempted only for an injective restricted map. No ambient equality.
    """
    if (type(candidates) is not tuple or not 1 <= len(candidates) <= 128
            or any(type(c) is not GuardCandidate
                   or type(c.replacement) is not LatticeMap
                   or type(c.detector) is not LatticeMap for c in candidates)):
        raise ValueError("Expected 1 to 128 immutable typed candidates")
    if (type(max_rank) is not int or max_rank < 1
            or type(max_entries) is not int or max_entries < 1
            or type(minimum_index) is not int or minimum_index < 1
            or type(norm_squared_bound) not in (int, F) or norm_squared_bound <= 0
            or type(guided) is not bool):
        raise ValueError("Invalid exact search budget or order")
    source, target = candidates[0].replacement.source, candidates[0].replacement.target
    if max(source.rank, target.rank, *(c.detector.target.rank for c in candidates))**2 > max_entries:
        raise ValueError("Chart exceeds entry budget")
    if any((c.replacement.source, c.replacement.target) != (source, target)
           or c.detector.source != source for c in candidates):
        raise ValueError("Candidate and detector charts must match")
    r = exact_matrix(reference, target.rank, source.rank)
    profile = orthogonal_filtration_moments(source)
    # Unsupported target charts are input errors, not an unsuccessful search.
    rational_filtration(target.gram)
    if any(type(c.stage_index) is not int
           or not 0 < c.stage_index < len(profile.filtration)-1 for c in candidates):
        raise ValueError("Expected actual positive proper canonical stage indices")
    ranks = tuple(profile.filtration[c.stage_index].rank for c in candidates)
    mean = tuple(sum((s.mean_share for s in profile.stages[:c.stage_index]), F(0))
                 for c in candidates)
    variance = tuple(sum((s.variance_share for s in profile.stages[:c.stage_index]), F(0))
                     for c in candidates)
    order = tuple(sorted(range(len(candidates)), key=lambda i: (-ranks[i], i)))
    # Replay the two exact score orders; no float or heuristic tie threshold.
    if (order != tuple(sorted(range(len(candidates)), key=lambda i: (-mean[i], i)))
            or order != tuple(sorted(range(len(candidates)), key=lambda i: (-variance[i], i)))):
        raise ArithmeticError("Canonical prefix moment order mismatch")
    if not guided:
        order = tuple(range(len(candidates)))
    stage_name = "S"
    while stage_name in (source.name, target.name):
        stage_name = "_" + stage_name
    attempts = []
    for i in order:
        c = candidates[i]
        try:
            agreement = certify_ordered_kernel(r, c.replacement, c.detector,
                                               c.stage_index, stage_name=stage_name)
        except ValueError:
            attempts.append((i, "ordered-kernel"))
            continue
        if ranks[i] > max_rank or ranks[i] > target.rank:
            attempts.append((i, "rank-budget"))
            continue
        restricted = agreement.restricted_map()
        if Matrix(restricted.matrix).rank() != restricted.source.rank:
            attempts.append((i, "noninjective"))
            continue
        try:
            injection = certify_injection(restricted, norm_squared_bound,
                                          minimum_index=minimum_index,
                                          max_entries=max_entries)
        except ValueError:
            attempts.append((i, "norm-index-budget"))
            continue
        witness = GuardWitness(agreement, injection)
        if not witness.verify():
            raise ArithmeticError("Guard witness replay failed")
        attempts.append((i, "accepted"))
        return GuardSearch(ranks, mean, variance, order, tuple(attempts), witness)
    return GuardSearch(ranks, mean, variance, order, tuple(attempts), None)


def worked_example():
    source = Lattice("L", ((4, 0, 0, 0), (0, 1, 0, 0),
                           (0, 0, 16, 0), (0, 0, 0, 4)))
    target = Lattice("T", source.gram)
    r = identity_matrix(4)
    good = LatticeMap(source, target, ((1, 0, 1, 0), (0, 1, 0, 0),
                                       (0, 0, 1, 0), (0, 0, 0, 1)))
    bad = LatticeMap(source, target, ((2, 0, 0, 0), (0, 1, 0, 0),
                                      (0, 0, 1, 0), (0, 0, 0, 1)))
    small = LatticeMap(source, Lattice("B3", identity_matrix(3)),
                       ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)))
    large = LatticeMap(source, Lattice("B1", ((1,),)), ((0, 0, 1, 0),))
    return r, (GuardCandidate(1, good, small), GuardCandidate(2, bad, large),
               GuardCandidate(2, good, large))


def main():
    from .transformations import TransformationDiagram
    r, candidates = worked_example()
    options = dict(max_rank=3, norm_squared_bound=1)
    baseline = select_guard(r, candidates, guided=False, **options)
    guided = select_guard(r, candidates, **options)
    print("Mean shares:", guided.mean_shares)
    print("Variance shares:", guided.variance_shares)
    print("Input-order attempts:", baseline.attempts)
    print("Guided attempts:", guided.attempts)
    c = guided.witness.agreement
    diagram = TransformationDiagram((c.inclusion, c.replacement, c.restricted_map()))
    C, I = diagram.C, diagram.I
    expanded = C("S")*C("L")*C("T") + C("S")*C("T")
    compact = C("S")*(C("L")+I)*C("T")
    print("Restricted category rewrite:", diagram.verify_rewrite(expanded, compact))


if __name__ == "__main__":
    main()
