"""What can several observations determine together? Finite, exact examples."""
from collections import Counter, defaultdict
from itertools import product

from category_equations import from_operator

from .embedding import embed_equation
from .orbit_overlap import PeriodOrbit
from .quantum_supports import MinimumSupports


def answer_table(cases, read, target):
    """Count cases by observable record, then by the answer of interest.

    Both functions must return hashable values. Repeated cases have weight
    one per occurrence. Unattainable records are absent.
    """
    rows = defaultdict(Counter)
    for case in cases:
        rows[read(case)][target(case)] += 1
    return dict(rows)


def answer_equation(cases, read, target):
    """One edge per possible (record, answer), irrespective of frequency."""
    _, _, C = from_operator(lambda source, sink: None)
    term = C()
    for record, answers in answer_table(cases, read, target).items():
        term = term + C(("record", record)) * C(*(("answer", y) for y in answers))
    return term


def determines(cases, read, target):
    """Check that every attained record has exactly one outgoing answer."""
    graph = embed_equation(answer_equation(cases, read, target))
    return all(len(neighbors) == 1 for neighbors in graph.neighborhoods)


def parity_example():
    """Each observer sees the parity of a difference involving the same b."""
    cases = tuple(product(range(2), repeat=3))

    def left(row):
        a, b, _ = row
        return (a - b) % 2

    def right(row):
        _, b, c = row
        return (b - c) % 2

    def outside(row):
        a, _, c = row
        return (a - c) % 2

    reads = (left, right, lambda row: (left(row), right(row)))
    return tuple(determines(cases, read, outside) for read in reads)


def rank_census():
    """Group all minimal (7, 3) supports by pair counts, then (triple, rank)."""
    model = MinimumSupports(7, 3)
    orbits = (PeriodOrbit(model, sites) for sites in model.supports()
              if len(sites) == 4*model.b + 2)

    def triple_and_rank(orbit):
        sites = set(orbit.sites)
        # A site in D, D+90 and D+180 has two predecessors in D.
        triple = sum((x-90) % model.levels in sites and
                     (x-180) % model.levels in sites for x in sites)
        return triple, model.periods * len(orbit.profile)

    return answer_table(orbits, lambda orbit: orbit.overlaps, triple_and_rank)


def main():
    print("Endpoint parity determined by left, right, both:", parity_example())
    census = rank_census()
    print("Supports:", sum(sum(counts.values()) for counts in census.values()))
    print("Distinct pair records:", len(census))
    for row, counts in census.items():
        if len({rank for _, rank in counts}) > 1:
            print("Ambiguous record:", row)
            for (triple, rank), count in sorted(counts.items()):
                print(f"Triple count {triple} gives rank {rank} on {count} supports")


if __name__ == "__main__":
    main()
