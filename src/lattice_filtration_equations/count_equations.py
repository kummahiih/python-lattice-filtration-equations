"""CCIII. Compile bounded count vectors into ordinary category equations.

Compilation is for small finite examples. Evaluation uses the same fixed
term on every flat selection, without rerunning the population search.
"""
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from fractions import Fraction

from .categorical_foundations import Frame
from .discard_roots import _flat, compile_roots, meet, two_roots
from .filtration_words import read_word
from .population_counts import PopulationCounts
from .rounded_roots import recover_rounded
from .semantics import context_equal


@dataclass(frozen=True)
class CountEquation:
    """A fixed equation on a new frame and the interpretation of its roots."""

    frame: Frame
    _term: Callable
    _read: Callable

    def __call__(self, x):
        """Evaluate at a flat category term on this equation's frame."""
        return self._term(x)

    def decode(self, selection) -> tuple[int, ...]:
        """Check the equation before reading a selection as counts."""
        selected = frozenset(selection)
        if not selected <= self.frame.universe:
            raise ValueError("Selection outside the count frame")
        c = self.frame.C
        if not context_equal(self(c(*selected)), c()):
            raise ValueError("Selection is not a root")
        return self._read(selected)


def _threshold_equation(labels, vectors):
    limits = [max(1, max((h[i] for h in vectors), default=0)) for i in range(len(labels))]
    frame = Frame((v, k) for v, limit in zip(labels, limits) for k in range(1, limit + 1))
    roots = [frozenset((v, k) for v, h in zip(labels, vector) for k in range(1, h + 1))
             for vector in vectors]

    if len(roots) == 2:
        a, b = (frame.C(*s) for s in roots)

        def term(x):
            return two_roots(frame, x, a, b)
    else:
        term = compile_roots(frame, roots)

    def read(selected):
        counts = dict.fromkeys(labels, 0)
        for v, _ in selected:
            counts[v] += 1
        return tuple(counts.values())

    return CountEquation(frame, term, read)


def _step_equation(vectors):
    # Step i carries the signed change from vector i-1 to vector i.
    frame = Frame(range(1, max(2, len(vectors))))
    if len(vectors) < 2:
        # Keep a nonempty frame even for no solutions or just the empty cut.
        term = compile_roots(frame, [()] if vectors else [])
    else:
        path = read_word(frame, frame.labels).term
        full = frame.C(*frame.labels)

        def term(x):
            _flat(frame, x)
            return meet((full - x) * x, path)

    base = vectors[0] if vectors else ()
    changes = tuple(tuple(y - x for x, y in zip(a, b))
                    for a, b in zip(vectors, vectors[1:]))

    def read(selected):
        counts = list(base)
        for i, change in enumerate(changes, 1):
            if i in selected:
                for j, delta in enumerate(change):
                    counts[j] += delta
        return tuple(counts)

    return CountEquation(frame, term, read)


def count_equation(frame: Frame, solutions: Iterable[PopulationCounts], *,
                   encoding="threshold") -> CountEquation:
    """Make one root per distinct count tuple from recover_rounded.

    Threshold bits (label, k) mean count >= k. If the family is not
    majority closed, compile_roots raises ForcedRoot with a witness.
    Use encoding="steps" for a prefix code that works for every family.
    Both encodings forget population multiplicity. Use the same input
    frame and label order as for recovery.
    """
    if not frame.labels or encoding not in ("threshold", "steps"):
        raise ValueError("Use a nonempty frame and 'threshold' or 'steps'")
    distinct = set()
    for row in solutions:
        counts = tuple(row.counts)
        if len(counts) != len(frame.labels) or any(type(h) is not int or h < 0 for h in counts):
            raise ValueError("Need one nonnegative integer count per label")
        distinct.add(counts)
    vectors = sorted(distinct)
    if encoding == "steps":
        return _step_equation(vectors)
    return _threshold_equation(frame.labels, vectors)


def main():
    frame = Frame("ab")
    rows = recover_rounded(frame, ("", "ab"), (Fraction("0.04"),) * 2, max_population=50)
    equation = count_equation(frame, rows)
    for selected in ([("a", 1), ("b", 1)], equation.frame.labels):
        print(tuple(selected), "decodes to", equation.decode(selected))


if __name__ == "__main__":
    main()
