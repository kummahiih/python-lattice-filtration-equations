"""CLXXXV. Degree-preserving switches of the twelve-label divisibility walk.

Generate graphs by their residual neighborhoods and quotient by permutations
within the canonical degree blocks. Use Chapter CLXXXIV's determinant for
return probabilities and the category solver for the minimum product counts.
An independent standard-library verifier checks the resulting certificate.
"""
import argparse
from collections import Counter
import csv
from dataclasses import replace
from fractions import Fraction
from functools import reduce
from io import StringIO
from itertools import combinations, permutations, product
import json
from operator import add
from pathlib import Path

from .categorical_foundations import Frame, State
from .categorical_completion import KaroubiArrow, KaroubiObject
from .compositional_deduction import expression_cost
from .divisibility_minimum import minimum_connections, minimum_hub_tree
from .divisibility_walk import network
from .hom_enrichment import ZeroArrow, bits
from .residuation import left_factor, right_factor
from .walker_zeta import denominator, transition


V = tuple(range(1, 13))
STAR = frozenset((1, i) for i in V[1:])
SIEVE = frozenset((i, j) for i, j in combinations(V, 2) if j % i == 0)
LOWER = (SIEVE - {(3, 12), (5, 10)}) | {(3, 5), (10, 12)}
HIGHER = (SIEVE - {(2, 4), (3, 9)}) | {(2, 3), (4, 9)}
EXAMPLES = {"sieve": SIEVE, "lower": LOWER, "higher": HIGHER}


def _arcs(edges):
    return frozenset(edges) | frozenset((j, i) for i, j in edges)


def hub_interval():
    """Recover the least and greatest middle states, with H = C(1, I)."""
    walk = network(12)
    frame = Frame(V, walk.term.operator)
    unit = KaroubiObject(frame, frame.state(frame.unit))

    def lifted(state):
        return ZeroArrow.lift(KaroubiArrow(unit, unit, state))

    hub = lifted(frame.state(frame.C(1, frame.I)))
    target = lifted(frame.state(walk.term))
    # Solve Y * H <= W, then solve H * X <= Y_max.
    first = left_factor(hub, target)
    second = right_factor(hub, first.factor)
    if not first.exact or not second.exact or second.factor.ordinary is None:
        raise ArithmeticError("Residual fails to attain the target")
    high = second.factor.ordinary.state
    ports = frozenset(V[1:])
    low = State(ports, ports, _arcs(SIEVE - STAR))
    if high != State(ports, ports, walk.arcs) or not low.leq(high):
        raise ArithmeticError("Unexpected upper endpoint")
    for x in (low, high):
        if hub.then(lifted(x)).then(hub) != target:
            raise ArithmeticError("Endpoint changes an edge or exposed port")
    compact = minimum_hub_tree(walk)
    middle = compact.term.processed_term.sink.processed_term.source
    if frame.state(middle) != low or expression_cost(middle) + 6 != compact.cost:
        raise ArithmeticError("The fixed-hub expression failed the restriction test")
    return low, high


def marker_check():
    """Exercise all 512 ordinary balanced states on two labels, with marker 3."""
    frame = Frame((1, 2, 3))
    probe = frame.C(3, frame.I)
    pairs = tuple(product((1, 2), repeat=2))
    observed = set()
    for k in range(512):
        s = frozenset(i for i in (1, 2) if k & (1 << (i-1)))
        t = frozenset(i for i in (1, 2) if k & (1 << (i+1)))
        e = frozenset(a for i, a in enumerate(pairs) if k & (1 << (i+4)))
        x = State(s, t, e, bool(k & 256))
        arcs = frame.state(probe * frame.term(x) * probe).edges
        expected = e | {(3, j) for j in s} | {(i, 3) for i in t}
        if x.passes:
            expected |= {(3, 3)}
        if arcs != expected or arcs in observed:
            raise ArithmeticError("Fresh-label test lost state information")
        observed.add(arcs)
    return len(observed)


def _realizations(remaining):
    """Choose the whole neighborhood of a vertex of largest remaining degree."""
    if not remaining:
        yield frozenset()
        return
    i = max(remaining, key=remaining.get)
    rest = remaining.copy()
    d = rest.pop(i)
    for chosen in combinations(rest, d):
        child = rest.copy()
        for v in chosen:
            child[v] -= 1
            if child[v] == 0:
                del child[v]
        if any(k >= len(child) for k in child.values()):
            continue
        additions = frozenset((min(i, j), max(i, j)) for j in chosen)
        for below in _realizations(child):
            yield additions | below


def _classes(walk):
    # The hub is fixed. Swapping the two leaves acts trivially off the hub.
    blocks = [labels for degree, labels in walk.blocks() if 1 < degree < len(V)-1]
    residual = {i: walk.degrees[i-1]-1 for block in blocks for i in block}
    graphs = set(_realizations(residual))
    labels = sum(blocks, ())
    group = [dict(zip(labels, sum(images, ())))
             for images in product(*(permutations(b) for b in blocks))]
    for core in sorted(graphs, key=sorted):
        if core not in graphs:
            continue
        orbit = {frozenset(tuple(sorted((p[i], p[j]))) for i, j in core) for p in group}
        if not orbit <= graphs:
            raise ArithmeticError("Degree orbit missing a graph")
        graphs -= orbit
        # Keep the original labelings for the three displayed examples.
        example = next((name for name, g in EXAMPLES.items() if g - STAR in orbit), "")
        yield example, EXAMPLES.get(example, core | STAR), len(orbit)


def mean_returns(edges):
    """Uniform-start return probabilities t = 1,...,5 via Newton identities."""
    p = transition(12, [(i-1, j-1, 1) for i, j in sorted(edges)])
    c = denominator(p)
    traces = [Fraction(0)]  # index zero unused
    for t in range(1, 6):
        traces.append(-t*c[t] - sum(c[t-k]*traces[k] for k in range(1, t)))
    return tuple(value/12 for value in traces[1:])


def switched_walk(walk, edges):
    """Realize the given simple graph, checking degrees before reusing the flag."""
    edges = tuple(edges)
    if len(walk.degrees) != 12 or not all(type(i) is type(j) is int and 1 <= i < j <= 12
                                          for i, j in edges):
        raise ValueError("Expected ordered pairs of distinct labels from 1 through 12")
    arcs = _arcs(edges)
    if len(arcs) != 2*len(edges):
        raise ValueError("Repeated edge")
    degrees = Counter(i for i, _ in arcs)
    if tuple(degrees[i] for i in V) != walk.degrees:
        raise ValueError("The switch changes the degree lattice")
    frame = Frame(V, walk.term.operator)
    c = frame.C
    term = reduce(add, (c(i)*c(*(j for j in V if (i, j) in arcs)) for i in V))
    if frame.state(term) != State(frozenset(V), frozenset(V), arcs):
        raise ArithmeticError("Star construction changed the graph or its ports")
    return replace(walk, term=term, arcs=arcs)


def census():
    """Produce one representative and one minimum directed cover per orbit."""
    walk = network(12)
    rows = []
    for label, edges, size in _classes(walk):
        result = minimum_connections(switched_walk(walk, edges))
        values = mean_returns(edges)
        core = sorted(edges - STAR)
        rows.append((core, {
            "example": label, "labeled_graphs": size, "products": result.products,
            **{f"return_{t}": str(x) for t, x in enumerate(values, start=1)},
            "core_edges": json.dumps(core, separators=(",", ":")),
            "directed_rectangles": json.dumps(result.blocks, separators=(",", ":")),
        }))
    return [{"class": i, **row} for i, (_, row) in enumerate(sorted(rows), start=1)]


def certificate(rows):
    out = StringIO()
    writer = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", type=Path, help="compare a complete rebuild with this CSV")
    mode.add_argument("--csv", action="store_true", help="print the rebuilt CSV")
    args = parser.parse_args()
    rows = census()
    if args.csv:
        print(certificate(rows), end="")
        return
    if args.check is not None and certificate(rows) != args.check.read_text(encoding="utf-8"):
        raise ArithmeticError("Rebuilt census disagrees with the reference file")
    low, high = hub_interval()
    print("Fixed-hub middles:", 2**len(bits(high) - bits(low)))
    print("States recovered with one fresh label:", marker_check())
    print("Labeled graphs:", sum(r["labeled_graphs"] for r in rows))
    print("Isomorphism classes:", len(rows))
    print("Classes by product minimum:", sorted(Counter(r["products"] for r in rows).items()))
    sieve = next(r for r in rows if r["example"] == "sieve")
    for t in range(1, 6):
        key = f"return_{t}"
        values = Counter(r[key] for r in rows)
        print(f"Step {t}: {len(values)} distinct readings, {values[sieve[key]]} match the sieve")


if __name__ == "__main__":
    main()
