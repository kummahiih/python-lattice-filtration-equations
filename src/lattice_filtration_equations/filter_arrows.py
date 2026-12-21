"""CXCIX. Directed comparisons induced by the stages of a marked lattice.

The input chain supplies the filtration. The network encodes its order in
a chosen adapted basis. A separate readout uses diagonal quotient volumes.
"""
from dataclasses import dataclass
from fractions import Fraction

from sympy import integer_nthroot

from .categorical_foundations import Frame
from .discard_roots import meet, seal
from .equations import FiltrationEquations, filtration_equations
from .filtration import canonical_filtration
from .probability_root import root_filter


@dataclass(frozen=True)
class FilterNetwork:
    """One vertex per adapted basis vector, including ties and self-loops."""

    frame: Frame
    equations: FiltrationEquations
    prefixes: tuple
    term: object

    @property
    def ranks(self):
        return tuple(map(len, self.prefixes))

    @property
    def edges(self):
        return self.frame.state(self.term).edges

    def violations(self, selected):
        """Keep exactly the arrows from missing to selected labels."""
        x = frozenset(selected)
        if not x <= self.frame.universe:
            raise ValueError("Selection outside the labelled basis")
        c = self.frame.C
        return meet((c(*self.frame.labels) - c(*x)) * c(*x), self.term)

    def entry_rank(self, label):
        """A singleton sees every other axis required at its stage."""
        return 1 + len(self.violations((label,)).operations)

    def missing(self, pairs):
        """Subtract the network from a closed list of requested arrows."""
        c = self.frame.C
        mask = c()
        for u, v in pairs:
            if u not in self.frame.universe or v not in self.frame.universe:
                raise ValueError("Arrow outside the labelled basis")
            mask = mask + c(u)*c(v)
        return seal(self.frame, mask) - self.term


def stage_network(stages, *, names=None, frame=None):
    """Use the final prefix basis in its supplied order, optionally renaming it.

    filtration_equations checks strict nesting. Canonicality is a premise of
    that input, independent of compiling its arrows.
    """
    stages = tuple(stages)
    equations = filtration_equations(stages)
    labels = stages[-1].basis if names is None else tuple(names)
    if len(labels) != stages[-1].rank or len(set(labels)) != len(labels):
        raise ValueError("Need one distinct name per adapted basis vector")
    if frame is None:
        frame = Frame(labels)
    if frame.universe != frozenset(labels):
        raise ValueError("Frame must contain exactly the named basis")
    prefixes = tuple(frozenset(labels[:s.rank]) for s in stages)
    c = frame.C
    graph = c()
    for before, after in zip(prefixes, prefixes[1:]):
        graph = graph + c(*after) * c(*(after-before))
    return FilterNetwork(frame, equations, prefixes, seal(frame, graph))


@dataclass(frozen=True)
class SieveArrows(FilterNetwork):
    """R and D mean even and odd deletion parity over the given draws."""

    mass: int
    draws: int

    def excess(self):
        """Return the missing R-to-D arrows as a category term."""
        return self.missing(((n, side), (n, "D"))
                            for n, side in self.frame.labels if side == "R")

    def roots(self, n):
        """Return arrival n's roots in (R, D) order, regardless of the frame.

        Only for equal-length orthogonal blocks with a unit offset. The
        denominators are for unconditional events on the original walk.
        """
        return self._read_roots(((n, "R"), (n, "D")))

    @property
    def probability_roots(self):
        """Return all roots in frame.labels order for population recovery."""
        return self._read_roots(self.frame.labels)

    def _read_roots(self, labels):
        stages = {s.rank: s for s in self.equations.stages.values()}

        def read(label):
            stage = stages[self.entry_rank(label)]
            det = stage.quotient_det_squared
            if det.denominator != 1:
                raise ValueError("Expected an integral diagonal block")
            length, exact = integer_nthroot(det.numerator, stage.quotient_rank)
            if not exact:
                raise ValueError("Expected equal squared lengths in this block")
            return Fraction(int(length)-1, self.mass**self.draws)

        return tuple(read(label) for label in labels)


def sieve_network(cutoff, arrivals=None, *, draws=1, frame=None):
    """Use the original marked flags for one and two draws, counts thereafter.

    Each additional draw has the same arrival and an independent origin.
    Higher powers count histories without materializing the history lists.
    """
    if type(draws) is not int or draws < 1:
        raise ValueError("Use a positive integer number of draws")
    flag = root_filter(cutoff, arrivals, histories=draws == 2)
    axes = tuple((n, side) for n in flag.origins for side in ("R", "D"))
    stages = flag.stages
    if draws > 2:
        diagonal = []
        for kept, deleted in flag.origins.values():
            total = (len(kept)+len(deleted))**draws
            gap = (len(kept)-len(deleted))**draws
            diagonal.extend((1+(total+gap)//2, 1+(total-gap)//2))
        gram = tuple(tuple(a if i == j else 0 for j in range(len(axes)))
                     for i, a in enumerate(diagonal))
        stages = canonical_filtration(gram)
    # The diagonal solver returns a permutation of the original units.
    names = tuple(axes[v.index(1)] for v in stages[-1].basis)
    base = stage_network(stages, names=names, frame=frame)
    return SieveArrows(base.frame, base.equations, base.prefixes, base.term,
                       flag.mass, draws)


def main():
    first = sieve_network(12, [5, 7])
    second = sieve_network(12, [5, 7], draws=2, frame=first.frame)
    for net in (first, second):
        print("Draw count", net.draws, net.ranks, net.equations.chain)
        print("Marked comparisons", sorted(net.frame.state(net.excess()).edges))
    print("Lost arrows", sorted(first.frame.state(first.term-second.term).edges))
    print("Arrival 3 at cutoff 15", sieve_network(15, [3]).roots(3))


if __name__ == "__main__":
    main()
