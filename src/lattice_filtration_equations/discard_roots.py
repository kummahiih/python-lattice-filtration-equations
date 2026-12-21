"""CXCVIII. Subtraction, exact roots and pairwise masks on a finite frame.

All outputs are ordinary category expressions on one connector. The
variable is a flat selection unless an operation explicitly accepts graphs.
Recovery queries an external observer. The terms themselves use only
the existing operations.
"""
from dataclasses import dataclass
from itertools import combinations, product
from math import comb

from .categorical_foundations import Frame
from .semantics import context_equal


def _ordinary(frame, term):
    state = frame.state(term)
    if state.passes:
        raise ValueError("This construction excludes identity ports")
    return state


def _flat(frame, term):
    state = _ordinary(frame, term)
    if state.edges or state.sinks != state.sources:
        raise ValueError("Expected a flat selection with equal ports and no edges")
    return state.sinks


def seal(frame, term):
    """Keep the frozen arrows and close both boundaries."""
    _ordinary(frame, term)
    zero = frame.C()
    return zero * term * zero


def meet(x, y):
    """Componentwise intersection on a common connector."""
    return x - (x - y)


def delta(x, y):
    """Componentwise symmetric difference on a common connector."""
    return (x - y) + (y - x)


def raw_product(frame, x, a, b):
    """The literal product. Its outer ports may survive even with no arrows."""
    for term in (x, a, b):
        _ordinary(frame, term)
    return (x - a) * (x - b)


def two_roots(frame, x, a, b):
    """An empty ordinary term exactly for the two prescribed selections."""
    for term in (x, a, b):
        _flat(frame, term)
    return seal(frame, delta(x, a) * delta(x, b))


def tagged_test(frame, x, a, b):
    """Return a new frame and a two-root term comparing whole graph states.

    Labelling a state is an explicit observation outside the term algebra.
    The Python encoding includes the shared pass bit of a balanced Frame.
    """
    def labels(term):
        state = frame.state(term)
        return ([("left", u) for u in frame.labels if u in state.sinks]
                + [("right", u) for u in frame.labels if u in state.sources]
                + [("edge", u, v) for u, v in product(frame.labels, repeat=2)
                   if (u, v) in state.edges]
                + ([("pass",)] if state.passes else []))

    marks = [labels(t) for t in (x, a, b)]
    observed = Frame(tuple(dict.fromkeys(k for row in marks for k in row)), frame.connector)
    return observed, two_roots(observed, *(observed.C(*row) for row in marks))


def missing_arrows(frame, x, graph):
    """Both orientations are required for each distinct pair. Ignore loops."""
    _flat(frame, x)
    _ordinary(frame, graph)
    c = frame.C
    diagonal = c()
    for u in frame.labels:
        diagonal = diagonal + c(u) * c(u)
    return seal(frame, (x * x) - (graph + diagonal))


def _edge_term(frame, pairs):
    """Factor equal rows into complete directed rectangles."""
    groups = {}
    for u in frame.labels:
        row = tuple(v for v in frame.labels if (u, v) in pairs)
        if row:
            groups.setdefault(row, []).append(u)
    c = frame.C
    term = c()
    for row, sources in groups.items():
        term = term + c(*sources) * c(*row)
    return seal(frame, term)


@dataclass(frozen=True)
class MaskProgram:
    """Four sealed edge masks in 00,01,10,11 order and two port masks."""

    frame: Frame
    edges: tuple
    ports: tuple

    def __call__(self, x):
        """Generate the expression using only fixed terms and +, -, *."""
        _flat(self.frame, x)
        side = (self.frame.C(*self.frame.labels) - x, x)
        result = meet(side[0], self.ports[0]) + meet(side[1], self.ports[1])
        for (start, end), mask in zip(product(side, repeat=2), self.edges):
            if mask.operations:  # Constant for the entire program.
                result = result + meet(start * end, mask)
        return result


class ForcedRoot(ValueError):
    """A certificate that three requested roots force another one."""

    def __init__(self, witnesses, forced):
        self.witnesses = witnesses
        self.forced = forced
        super().__init__(f"Coordinatewise majority forces the missing root {forced!r}")


def _selection(frame, values):
    s = frozenset(values)
    if not s <= frame.universe:
        raise ValueError("A label is outside the frame")
    return s


def recover_two_roots(frame, count, start=()):
    """Find both selections given exact two_roots arrow counts alone.

    count takes a frozenset of labels. Try each label once per pass,
    starting the second pass at the complement of the first answer.
    This promise on count cannot be verified from the probes alone.
    """
    def read(selection):
        value = count(selection)
        if type(value) is not int or not 0 <= value <= len(frame.labels)**2:
            raise ValueError("Expected an exact arrow count on the frame")
        return value

    def descend(x):
        score = read(x)
        for label in frame.labels:
            if score == 0:
                break
            candidate = x ^ {label}
            trial = read(candidate)
            if trial < score:
                x, score = candidate, trial
        if score:
            raise ValueError("These counts cannot come from two_roots")
        return x

    first = descend(_selection(frame, start))
    return first, descend(frame.universe - first)


def compile_roots(frame, roots):
    """Require exactly the listed selections, or raise ForcedRoot.

    Small explicit families only. The majority check inspects triples of
    listed selections. Evaluation never loops through the list of roots.
    """
    if not frame.labels:
        raise ValueError("Root synthesis needs a nonempty frame")
    choices = tuple(dict.fromkeys(_selection(frame, s) for s in roots))
    allowed = frozenset(choices)
    for a, b, c in combinations(choices, 3):
        vote = (a & b) | (a & c) | (b & c)
        if vote not in allowed:
            raise ForcedRoot((a, b, c), vote)

    forbidden = [set() for _ in range(4)]
    for i, u in enumerate(frame.labels):
        for v in frame.labels[i:]:
            seen = {2 * (u in s) + (v in s) for s in choices}
            for case in ((0, 3) if u == v else range(4)):
                if case not in seen:
                    forbidden[case].add((u, v))
    return MaskProgram(frame, tuple(_edge_term(frame, m) for m in forbidden),
                       (frame.C(), frame.C()))


def probe_sets(frame):
    """Binary covering array of strength two. Probe both bits for one label."""
    if not frame.labels:
        raise ValueError("Probing needs a nonempty frame")
    size = 2
    while comb(size-1, size//2-1) < len(frame.labels):
        size += 1
    # All columns contain row 0. The remaining rows encode distinct
    # subsets of equal size, so neither of two columns contains the other.
    yield frame.universe
    columns = dict(zip(frame.labels, combinations(range(1, size), size//2-1)))
    for i in range(1, size):
        yield frozenset(u for u, support in columns.items() if i in support)


def from_probes(frame, observations):
    """Recover an ordinary expression's graph action, including its ports.

    Supply (selection, term) pairs. The guarantee assumes one fixed
    expression in the chapter grammar. The samples alone cannot prove it.
    """
    samples = [(_selection(frame, s), term) for s, term in observations]
    if not set(probe_sets(frame)) <= {s for s, _ in samples}:
        raise ValueError("Missing a required probe")
    pairs = [set() for _ in range(4)]
    ports = [frame.C(), frame.C()]
    for s, term in samples:
        state = _ordinary(frame, term)
        for u, v in state.edges:
            pairs[2 * (u in s) + (v in s)].add((u, v))
        boundary = term - seal(frame, term)
        for bit, selected in enumerate((frame.universe - s, s)):
            ports[bit] = ports[bit] + meet(frame.C(*selected), boundary)
    program = MaskProgram(frame, tuple(_edge_term(frame, m) for m in pairs), tuple(ports))
    if any(not context_equal(program(frame.C(*s)), term) for s, term in samples):
        raise ValueError("Observations disagree on a port or an edge")
    return program


def main():
    f = Frame("abc")
    c = f.C
    a, b = c("a"), c("b")
    for x in (c(), a, b, a+b, c("c")):
        raw = raw_product(f, x, a, b)
        exact = two_roots(f, x, a, b)
        print(x, "raw arrows", len(raw.operations), "exact arrows", len(exact.operations))
    def count(s):
        return len(two_roots(f, c(*s), a, b).operations)

    print("From counts alone", [sorted(r) for r in recover_two_roots(f, count)])
    program = compile_roots(f, ["", "a", "ab", "abc"])
    print("Unexpected choices in ac:", sorted(f.state(program(c("a", "c"))).edges))


if __name__ == "__main__":
    main()
