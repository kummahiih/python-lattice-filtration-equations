"""Exploratory optional-factor products using the real category API.

The word model is a reference for singleton factors, not a replacement
for the upstream operators. All metrics are on an explicit fixed frame.
"""
from functools import reduce
from itertools import product
from operator import mul

from sympy import Matrix, Rational, pi

from .categorical_foundations import Frame, State
from .semantics import context_equal
from .graph_completion import framed_gram
from .filtration import canonical_filtration
from .geometry import geometric_from_operator, generator_vectors, generator_gram, t


def word_state(word):
    """Independent model: singleton support and ordered two-letter subsequences."""
    w = tuple(word)
    support = frozenset(w)
    edges = frozenset((a, b) for i, a in enumerate(w) for b in w[i+1:])
    return State(support, support, edges, True)


def optional_product(frame, word):
    """Build actual (C(a)+I)*... terms and check the independent word model."""
    w = tuple(word)
    if not set(w) <= frame.universe:
        raise ValueError("Word outside frame")
    term = reduce(mul, (frame.C(a) + frame.I for a in w), frame.unit)
    if frame.state(term) != word_state(w):
        raise AssertionError("Optional product differs from subsequence model")
    return term


def endpoints(word):
    """Retain first and last occurrence; singleton occurrences are retained once."""
    w = tuple(word)
    first, last = {}, {}
    for i, a in enumerate(w):
        first.setdefault(a, i)
        last[a] = i
    keep = set(first.values()) | set(last.values())
    return tuple(a for i, a in enumerate(w) if i in keep)


def minimal_factors(frame, word):
    """Construct a shortest singleton factorization and verify its lower bound."""
    w = tuple(word)
    target = optional_product(frame, w)
    reduced = endpoints(w)
    state = frame.state(target)
    lower = len(state.sinks) + sum((a, a) in state.edges for a in state.sinks)
    if len(reduced) != lower or not context_equal(target, optional_product(frame, reduced)):
        raise AssertionError("Minimal factor certificate failed")
    return reduced


def gram(frame, word, regularizer=1):
    """Keep isolated labels and zero rows so the lattices share a coefficient frame."""
    return framed_gram(optional_product(frame, word), frame.labels, frame.labels,
                       regularizer)


def determinant_polynomial(frame, word, variable):
    """Characteristic-style regularizer polynomial on the fixed coefficient frame."""
    from sympy import eye
    m = Matrix(gram(frame, word)) - eye(len(frame.labels))
    return (m + variable * eye(len(frame.labels))).det().expand()


def exhaustive_check(alphabet="abc", max_length=5):
    """Finite control: actual contextual classes, shortest lengths and square saturation."""
    frame = Frame(tuple(alphabet))
    shortest = {}
    representatives = {}
    count = 0
    for n in range(max_length + 1):
        for w in product(alphabet, repeat=n):
            term = optional_product(frame, w)
            state = frame.state(term)
            shortest.setdefault(state, n)
            rep = representatives.setdefault(state, term)
            if not context_equal(rep, term):
                raise AssertionError("State class not contextual")
            if len(minimal_factors(frame, w)) != shortest[state]:
                raise AssertionError("Reduction not shortest")
            squared = term * term
            if not context_equal(squared, squared * term):
                raise AssertionError("Square not stable")
            count += 1
    return count, len(shortest)


def rotation_case(x, y):
    """Return actual term and Gram after exact rotations; collisions deduplicate."""
    I, _, C = geometric_from_operator(2)
    a = C((1, 0))
    term = (t(a, x) + I) * (t(a, y) + I)
    return term, generator_gram(term)


def shear_case(x, y):
    """Build the exact sheared coordinate columns in a single connector.

    This is not a new shear operator. The two independent elementary
    shears send e1 to (1,x) and e2 to (y,1).
    """
    I, _, C = geometric_from_operator(2)
    term = (C((1, x)) + I) * (C((y, 1)) + I)
    return term, generator_gram(term)


def main():
    frame = Frame(tuple("ab"))
    for w in ("ab", "aab", "abb", "aba", "abab", "baba"):
        g = gram(frame, w)
        stages = canonical_filtration(g)
        print(w, "edges", sorted(frame.state(optional_product(frame, w)).edges),
              "Gram", g, "det", Matrix(g).det(),
              "ranks", [s.rank for s in stages])
    print("exhaustive words/classes:", exhaustive_check())
    for name, result in (
        ("rotation 60 degrees", rotation_case(0, pi/3)),
        ("rotation 180 degrees", rotation_case(0, pi)),
        ("shear dependent", shear_case(2, Rational(1, 2))),
        ("shear collision", shear_case(1, 1)),
    ):
        term, g = result
        print(name, generator_vectors(term), "Gram determinant", g.det())


if __name__ == "__main__":
    main()
