"""CXXXII: fixed-basis tensor weights as guarded transformation search guides."""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction

from .ordered_kernel import OrderedKernelCertificate, certify_ordered_kernel
from .transformations import Lattice, LatticeMap, exact_matrix
from .weighted_flag_certificate import convex_support_certificate


def _rational(x):
    if type(x) not in (int, F):
        raise ValueError("Expected exact rational coefficient")
    return native_fraction(x)


def _exact_tree(value):
    if type(value) is tuple:
        return all(_exact_tree(x) for x in value)
    return type(value) in (int, F)


def _integer_tree(value):
    if type(value) is tuple:
        return all(_integer_tree(x) for x in value)
    return type(value) is int


def _guide(lattice, terms, coefficients):
    if not isinstance(lattice, Lattice):
        raise ValueError("Expected a typed lattice")
    if not isinstance(terms, tuple) or not 1 <= len(terms) <= 256:
        raise ValueError("Expected 1 to 256 tensor terms")
    combined = {}
    degree = None
    for word, c in terms:
        if (not isinstance(word, tuple) or not 1 <= len(word) <= 16
                or any(type(i) is not int or not 0 <= i < lattice.rank for i in word)):
            raise ValueError("Invalid tensor word or degree")
        if degree is None:
            degree = len(word)
        if len(word) != degree:
            raise ValueError("Tensor must have homogeneous degree")
        combined[word] = combined.get(word, F(0)) + _rational(c)
    canonical = tuple(sorted((w, c) for w, c in combined.items() if c))
    if not canonical:
        raise ValueError("Zero tensor has no nonempty weight support")
    weights = tuple(sorted({tuple(w.count(i) for i in range(lattice.rank))
                            for w, _ in canonical}))
    if not isinstance(coefficients, tuple):
        raise ValueError("Expected immutable convex coefficients")
    coefficients = tuple(_rational(c) for c in coefficients)
    point, norm2, pairings, accepted = convex_support_certificate(weights, coefficients)
    if not accepted:
        raise ValueError("Convex witness is not a least-norm point")
    return canonical, coefficients, weights, point, norm2, pairings


@dataclass(frozen=True)
class FixedBasisGuide:
    """Least-norm certificate for the actual nonzero signed tensor support."""

    lattice: Lattice
    terms: tuple
    coefficients: tuple
    weights: tuple
    point: tuple
    norm_squared: F
    pairings: tuple

    def verify(self):
        try:
            if (not _exact_tree((self.terms, self.coefficients, self.weights,
                                 self.point, self.norm_squared, self.pairings))
                    or type(self.weights) is not tuple
                    or not _integer_tree(self.weights)):
                return False
            return _guide(self.lattice, self.terms, self.coefficients) == (
                self.terms, self.coefficients, self.weights, self.point,
                self.norm_squared, self.pairings)
        except (ValueError, TypeError, AttributeError, IndexError, ArithmeticError):
            return False


def fixed_basis_guide(lattice, terms, coefficients):
    """Supply convex coefficients in sorted DISTINCT weight order.

    Equal words cancel by signed coefficient addition; distinct words of
    equal weight remain distinct basis tensors, not canceling scalar terms.
    This checks a supplied witness, not a global flag optimizer.
    """
    return FixedBasisGuide(lattice, *_guide(lattice, terms, coefficients))


def _score(point, reference, candidate):
    g = candidate.target.gram
    n = candidate.target.rank
    return sum((w * sum(g[i][k] * (reference[i][j]-candidate.matrix[i][j])
                        * (reference[k][j]-candidate.matrix[k][j])
                        for i in range(n) for k in range(n))
                for j, w in enumerate(point)), F(0))


@dataclass(frozen=True)
class CandidateTrial:
    attempted: tuple
    certificate: OrderedKernelCertificate | None

    @property
    def winner(self):
        return self.attempted[-1] if self.certificate is not None else None


def _first(reference, candidates, later, stage_index, order):
    attempted = []
    for i in order:
        attempted.append(i)
        try:
            certificate = certify_ordered_kernel(reference, candidates[i], later,
                                                 stage_index)
        except ValueError:
            continue
        return CandidateTrial(tuple(attempted), certificate)
    return CandidateTrial(tuple(attempted), None)


@dataclass(frozen=True)
class GuidedSearch:
    guide: FixedBasisGuide
    reference: tuple
    candidates: tuple
    later: LatticeMap
    stage_index: int
    scores: tuple
    ranked_indices: tuple
    baseline: CandidateTrial
    guided: CandidateTrial

    def verify(self):
        """Replay the same ranking and both independent certificate searches."""
        try:
            if (type(self.guide) is not FixedBasisGuide or not self.guide.verify()
                    or type(self.reference) is not tuple
                    or any(type(row) is not tuple for row in self.reference)
                    or not _exact_tree((self.reference, self.scores))
                    or type(self.ranked_indices) is not tuple
                    or not _integer_tree(self.ranked_indices)):
                return False
            for trial in (self.baseline, self.guided):
                if (type(trial) is not CandidateTrial
                        or type(trial.attempted) is not tuple
                        or not _integer_tree(trial.attempted)):
                    return False
                if trial.certificate is not None and (
                        type(trial.certificate) is not OrderedKernelCertificate
                        or not trial.certificate.verify()):
                    return False
            return search_weighted(self.guide, self.reference, self.candidates,
                                   self.later, self.stage_index) == self
        except (ValueError, TypeError, AttributeError, IndexError,
                ArithmeticError, NotImplementedError):
            return False


def search_weighted(guide, reference, candidates, later, stage_index=1):
    """Rank supplied parallel maps by weighted target-metric residual.

    Compare first-success trials against original candidate order. A score
    is only a heuristic; every attempted map must pass CXXIX. Stable ties
    use original index. Counts exclude guide/ranking/preflight work and
    therefore do not measure runtime or total arithmetic cost.
    """
    if not isinstance(guide, FixedBasisGuide) or not guide.verify():
        raise ValueError("Expected a verified fixed-basis guide")
    if (not isinstance(candidates, tuple) or not 1 <= len(candidates) <= 128
            or not all(isinstance(e, LatticeMap) for e in candidates)):
        raise ValueError("Expected 1 to 128 typed candidate maps")
    source, target = candidates[0].source, candidates[0].target
    if (source != guide.lattice
            or any((e.source, e.target) != (source, target) for e in candidates)
            or not isinstance(later, LatticeMap) or later.source != source):
        raise ValueError("Candidate, guide and detector charts must match")
    r = exact_matrix(reference, target.rank, source.rank)
    zero = tuple((0,)*source.rank for _ in range(target.rank))
    # Check the canonical stage and entire detector kernel separately.
    # An invalid guard is not a search with no successful candidates.
    certify_ordered_kernel(zero, LatticeMap(source, target, zero), later, stage_index)
    scores = tuple(_score(guide.point, r, e) for e in candidates)
    order = tuple(sorted(range(len(candidates)), key=lambda i: (scores[i], i)))
    baseline = _first(r, candidates, later, stage_index, range(len(candidates)))
    guided = _first(r, candidates, later, stage_index, order)
    return GuidedSearch(guide, r, candidates, later, stage_index, scores, order,
                        baseline, guided)


def worked_example():
    l = Lattice("L3", ((1, 0, 0), (0, 1, 0), (0, 0, 4)))
    t = Lattice("T3", l.gram)
    guide = fixed_basis_guide(l, (((0, 0), 1), ((1, 1), -2),
                                  ((2, 2), 1), ((2, 2), -1)),
                              (F(1, 2), F(1, 2)))
    r = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    candidates = tuple(LatticeMap(l, t, e) for e in (
        ((2, 0, 0), (0, 1, 0), (0, 0, 1)),
        ((1, 0, 0), (0, 2, 0), (0, 0, 1)),
        ((1, 0, 1), (0, 1, 0), (0, 0, 1))))
    later = LatticeMap(l, Lattice("B", ((4,),)), ((0, 0, 1),))
    return search_weighted(guide, r, candidates, later)


def main():
    report = worked_example()
    print("Fixed-basis weight:", report.guide.point)
    print("Scores:", report.scores)
    print("Baseline attempts:", report.baseline.attempted)
    print("Guided attempts:", report.guided.attempted)
    print("Restricted map:", report.guided.certificate.restricted_map().matrix)


if __name__ == "__main__":
    main()
