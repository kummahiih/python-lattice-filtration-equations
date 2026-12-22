"""CLXXXVI. Prime-preserving projections and stationary coincidences.

The cutoff is a prime *value*, so 0 leaves all rows and 2 processes one.
Only the dense examples construct category terms and canonical flags.
The independent verifier works directly with counts at large cutoffs.
"""
from fractions import Fraction
from ._rational import native_rational
from math import isqrt

from category_equations import TermIs, from_operator

from .divisibility_walk import DivisibilityWalk, support
from .filtration import canonical_filtration
from .transformations import Lattice


def _natural(value, minimum):
    if type(value) is not int or value < minimum:
        raise ValueError(f"Expected an integer at least {minimum}")


def stage_rows(n, cutoff):
    """Project out each processed principal filter after emitting its row."""
    _natural(n, 2)
    _natural(cutoff, 0)
    live = set(range(2, n + 1))
    rows = {}
    for i in range(2, n // 2 + 1):
        block = live.intersection(support(n, i))
        if not block:
            continue
        # A previous prime dividing i would have removed its whole filter.
        block.remove(i)
        if block:
            rows[i] = frozenset(block)
        if i <= cutoff:
            live.difference_update(block)
            live.remove(i)
    return rows


def ranked_rows(n):
    """Recover the last stage using only ranks and membership in the filters."""
    _natural(n, 2)
    # The rank of the principal filter at i is floor(n/i).
    levels = {}
    for i in range(2, n + 1):
        levels.setdefault(n // i, []).append(i)
    live = set(range(2, n + 1))
    rows = {}
    for rank in sorted(levels, reverse=True):
        used = set()
        for i in levels[rank]:
            block = live.intersection(support(n, i))
            if used.intersection(block):
                raise ArithmeticError("Overlapping first claims at equal ranks")
            used.update(block)
            if len(block) > 1:
                rows[i] = frozenset(block - {i})
        live.difference_update(used)
    return rows


def allocation(n, theta):
    """Keep a fraction theta in each row and send the rest to g(j).

    g(j) is the largest prime divisor whose square is at most j.
    Fractions are exact. This implements the limiting family, not the
    separate two-row transfer used to minimize total variation.
    """
    theta = native_rational(theta)
    if type(theta) not in (int, Fraction) or not 0 <= theta <= 1:
        raise ValueError("theta must be an exact rational in [0, 1]")
    rows = ranked_rows(n)
    out = {p: set() for p in rows}
    for p, children in rows.items():
        for k, j in enumerate(sorted(children), 1):
            keep = k * theta // 1 > (k - 1) * theta // 1
            q = p if keep else max(q for q in rows if q <= isqrt(j) and j % q == 0)
            out[q].add(j)
    return {p: frozenset(children) for p, children in out.items()}


def products(term):
    """Count binary connections in the positive expression tree."""
    if TermIs.terminal(term):
        return 0
    pair = term.processed_term
    return products(pair.sink) + products(pair.source) + int(TermIs.arrow(term))


def network(n, cutoff, walkers=2, *, move_to_three=()):
    """Build the symmetric category term and exact common-tail lattice.

    The optional transfers from 2 to 3 are allowed on a completed sieve.
    """
    _natural(n, 2)
    _natural(walkers, 1)
    if n > 32:
        raise ValueError("The dense walk supports at most 32 labels")
    rows = stage_rows(n, cutoff)
    moved = tuple(move_to_three)
    if moved:
        if (cutoff < isqrt(n) or 3 not in rows or
                any(type(j) is not int or not 1 <= j <= n or j % 6 for j in moved)
                or len(set(moved)) != len(moved)):
            raise ValueError("Transfer distinct multiples of six on a completed sieve")
        rows[2] = rows[2].difference(moved)
        rows[3] = rows[3].union(moved)
    edges = set()
    identity, _, C = from_operator(lambda i, j: edges.add((i, j)))
    labels = range(1, n + 1)
    hub = C(1, identity)
    middle = C(*range(2, n + 1))
    for p, children in rows.items():
        middle = middle + C(p) * C(*sorted(children)) * C(p)
    term = hub * middle * hub
    term.evaluate()
    forward = {(1, j) for j in range(2, n + 1)}
    forward.update((p, j) for p, children in rows.items() for j in children)
    if edges != forward.union((j, i) for i, j in forward):
        raise ArithmeticError("Term and projected rows disagree")
    if term.sources != set(labels) or term.sinks != set(labels):
        raise ArithmeticError("Lost an exposed label")
    degrees = tuple(sum(i == x for i, _ in edges) for x in labels)
    gram = tuple(tuple(d**walkers if i == j else 0 for j in labels)
                 for i, d in enumerate(degrees, 1))
    return DivisibilityWalk(term, frozenset(edges), degrees, walkers,
                            Lattice(f"Sieve({n},{cutoff},{walkers})", gram),
                            canonical_filtration(gram))


def coefficients(cutoff, k=2):
    """Exact (A, B, residue) for F(k) = A + B*zeta(k) and the pole at one."""
    _natural(cutoff, 0)
    _natural(k, 2)
    primes = []
    survival = fixed = euler = Fraction(1)
    for p in range(2, cutoff + 1):
        if any(p % q == 0 for q in primes if q <= isqrt(p)):
            continue
        primes.append(p)
        fixed += (survival / p)**k
        survival *= Fraction(p - 1, p)
        euler *= 1 - Fraction(1, p**k)
    return fixed - survival**k, survival**k * euler, survival**2


def main():
    for t in (0, 2, 3):
        walk = network(12, t)
        print(t, walk.degrees, sum(x**2 for x in walk.degrees), walk.mass(2))
    print("Final degree blocks", walk.blocks())
    print("Products", products(walk.term))
    print("First stage coefficients", coefficients(2))


if __name__ == "__main__":
    main()
