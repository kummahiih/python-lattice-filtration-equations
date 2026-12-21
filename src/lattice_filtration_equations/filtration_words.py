"""CC. A marked filtration as one word, its roots and a finite experiment.

Small explicit models. A label denotes a member of an adapted basis.
The word uses ordinary singleton factors and one fixed connector.
"""
from dataclasses import dataclass
from fractions import Fraction

from .categorical_foundations import Frame
from .discard_roots import meet, seal
from .filter_arrows import FilterNetwork, stage_network
from .filtration import canonical_filtration
from .graph_completion import framed_gram


def _chain(frame, roots):
    choices = tuple(sorted({frozenset(s) for s in roots}, key=len))
    if (not frame.labels or not choices or choices[0] or choices[-1] != frame.universe
            or any(not a < b for a, b in zip(choices, choices[1:]))):
        raise ValueError("Need nested selections from empty to the whole nonempty frame")
    return choices


def legal_cuts(letters):
    """Positions after which no label on the left occurs again."""
    letters = tuple(letters)
    last = {v: i for i, v in enumerate(letters, 1)}
    cuts = [0]
    end = 0
    for i, v in enumerate(letters, 1):
        end = max(end, last[v])
        if i == end:
            cuts.append(i)
    return tuple(cuts)


@dataclass(frozen=True)
class FiltrationWord:
    frame: Frame
    letters: tuple
    term: object
    cuts: tuple
    stages: tuple

    def violations(self, selected):
        """The closed intersection of the missing-to-selected product and the word."""
        x = frozenset(selected)
        if not x <= self.frame.universe:
            raise ValueError("Selection outside the word")
        c = self.frame.C
        return meet((c(*self.frame.labels) - c(*x)) * c(*x), self.term)


def read_word(frame, letters):
    """Build the actual sealed product and independently decode its roots."""
    letters = tuple(letters)
    if not letters or frozenset(letters) != frame.universe:
        raise ValueError("The word must cover exactly the nonempty frame")
    term = frame.C(letters[0])
    for v in letters[1:]:
        term = term * frame.C(v)
    cuts = legal_cuts(letters)
    stages = tuple(frozenset(letters[:i]) for i in cuts)
    return FiltrationWord(frame, letters, seal(frame, term), cuts, stages)


def from_roots(frame, roots):
    """Compile the supplied root family to a shortest covering singleton word."""
    stages = _chain(frame, roots)
    letters = []
    for before, after in zip(stages, stages[1:]):
        block = after - before
        run = [v for v in frame.labels if v in block]
        letters.extend(run)
        if len(run) > 1:
            letters.append(run[0])
    return read_word(frame, letters)


def from_graph(frame, graph):
    """Recover a chain from the prerequisite arrows or reject incomparable roots.

    Only the arrow relation is observed. Discarding ports is explicit.
    """
    state = frame.state(graph)
    if state.passes:
        raise ValueError("Use an ordinary graph without identity ports")
    incoming = {v: set() for v in frame.labels}
    for u, v in state.edges:
        incoming[v].add(u)
    roots = [frozenset()]
    for v in frame.labels:
        seen, todo = {v}, [v]
        while todo:
            for u in incoming[todo.pop()]:
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
        roots.append(frozenset(seen))
    return from_roots(frame, roots)


@dataclass(frozen=True)
class Experiment:
    """One labelled outcome per copy of an absent cell, plus unused outcomes."""

    weights: tuple
    counts: tuple
    population: int
    outcome_frame: Frame
    incidence: object
    gram: tuple
    network: FilterNetwork

    @property
    def probability_roots(self):
        """Nonnegative roots of same-label coincidences in frame order."""
        return tuple(Fraction(h, self.population) for h in self.counts)


def experiment(frame, roots, *, weights=None, population=None):
    """Construct a disjoint uniform experiment using just a chain and optional sizes.

    Weight i copies each absent cell of stage i. The full stage needs no
    weight. Only the initial weight may be zero. Extra outcomes give no label.
    Use small weights, as every labelled outcome becomes an explicit column.
    """
    stages = _chain(frame, roots)
    k = len(stages)-1
    weights = (1,)*k if weights is None else tuple(weights)
    if (len(weights) != k or any(type(w) is not int or w < 0 for w in weights)
            or any(w == 0 for w in weights[1:])):
        raise ValueError("Use one integer per proper stage, positive after stage zero")
    size = sum(w * (len(frame.labels)-len(s)) for w, s in zip(weights, stages))
    if population is None:
        population = size
    if type(population) is not int or population < 1 or population < size:
        raise ValueError("Population must be positive and cover every labelled outcome")

    # Separate the row and outcome namespaces, even for tuple-valued labels.
    rows = tuple(("row", v) for v in frame.labels)
    groups = [tuple(("cell", i, v, t) for i, w in enumerate(weights)
                    if v not in stages[i] for t in range(w))
              for v in frame.labels]
    columns = tuple(cell for own in groups for cell in own)
    counts = tuple(map(len, groups))
    outcome_frame = Frame(rows + columns)
    c = outcome_frame.C
    incidence = c()
    for row, own in zip(rows, groups):
        incidence = incidence + c(row) * c(*own)
    gram = framed_gram(incidence, rows, columns)
    flag = canonical_filtration(gram)
    names = tuple(frame.labels[v.index(1)] for v in flag[-1].basis)
    network = stage_network(flag, names=names, frame=frame)
    return Experiment(weights, counts, population, outcome_frame, incidence, gram, network)


def main():
    frame = Frame("abcd")
    for letters in ("abcdb", "abcdc"):
        word = read_word(frame, letters)
        model = experiment(frame, word.stages)
        print(letters, "cuts", word.cuts, "ranks", model.network.ranks)
        print("Probability roots", model.probability_roots)


if __name__ == "__main__":
    main()
