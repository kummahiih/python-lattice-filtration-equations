"""CXXXVI: matched exact goal-directed routing with certified stage heuristics."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from statistics import median
from time import perf_counter_ns
import argparse
import json
import platform
import tracemalloc

from .euclidean_minima import distance_squared
from .filtration_concentration import orthogonal_filtration_moments
from .orthogonal_components import Component, certify_components
from .symbolic_shortest_path import (
    SymbolicPathGraph, compare_lengths, length_expression, _valid_witness_records,
)
from .transformations import Lattice, LatticeMap


METHODS = ("dijkstra", "euclidean", "canonical-stages")


def _heuristics(graph, goal, method):
    points = dict(graph.points)
    if method == "dijkstra":
        return {v: () for v in points}
    if method == "euclidean":
        return {v: (distance_squared(graph.lattice, x, points[goal]),)
                for v, x in points.items()}
    if method != "canonical-stages":
        raise ValueError("Unknown routing method")
    lattice = graph.lattice
    profile = orthogonal_filtration_moments(lattice)
    blocks = tuple(s.axes for s in profile.stages)
    components = []
    for i, axes in enumerate(blocks):
        target = Lattice(f"route-block-{i}", tuple(
            tuple(lattice.gram[j][k] for k in axes) for j in axes))
        mapping = LatticeMap(lattice, target, tuple(
            tuple(int(j == k) for k in range(lattice.rank)) for j in axes))
        components.append(Component(mapping.matrix, mapping))
    cert = certify_components(tuple(components), max_entries=64)
    if not cert.verify() or any(c != 1 for c in cert.scales_squared):
        raise ArithmeticError("Orthogonal stage projection certificate failed")

    def block_squares(x, y):
        return tuple(sum((lattice.gram[i][i]*(x[i]-y[i])**2
                          for i in axes), F(0)) for axes in blocks)

    # Mixed-component edges need a different heuristic. Never assume
    # their length equals the sum of their projected lengths.
    for u, v in graph.edges:
        if sum(q != 0 for q in block_squares(points[u], points[v])) != 1:
            raise ValueError("Edge crosses multiple canonical stages")
    return {v: block_squares(x, points[goal]) for v, x in points.items()}


@dataclass(frozen=True)
class GoalCertificate:
    graph: SymbolicPathGraph
    start: str
    goal: str
    method: str
    settled: tuple

    @property
    def path(self):
        return dict(self.settled).get(self.goal)

    @property
    def squared_edges(self):
        if self.path is None:
            return None
        weights = self.graph.edge_squares()
        return tuple(weights[a, b] for a, b in zip(self.path, self.path[1:]))

    @property
    def length(self):
        q = self.squared_edges
        return None if q is None else length_expression(q)

    def verify(self, *, max_bits=256):
        """Check feasible witnesses, heuristic consistency and the settled cut."""
        try:
            if (type(self.graph) is not SymbolicPathGraph
                    or type(self.start) is not str or type(self.goal) is not str
                    or type(self.method) is not str
                    or type(max_bits) is not int or not 1 <= max_bits <= 1024
                    or not _valid_witness_records(self.settled)):
                return False
            points = dict(self.graph.points)
            if self.start not in points or self.goal not in points:
                return False
            h = _heuristics(self.graph, self.goal, self.method)
            w = self.graph.edge_squares()
            compare = lambda a, b: compare_lengths(a, b, max_bits=max_bits)
            if compare(h[self.goal], ()) != 0:
                return False
            routes = dict(self.settled)
            if (len(routes) != len(self.settled) or not routes.keys() <= points.keys()
                    or routes.get(self.start) != (self.start,)):
                return False
            g = {}
            for v, p in routes.items():
                if (type(p) is not tuple or not p or len(p) > len(points)
                        or p[0] != self.start or p[-1] != v or len(set(p)) != len(p)):
                    return False
                g[v] = tuple(w[a, b] for a, b in zip(p, p[1:]))
            for (u, v), q in w.items():
                if compare(h[u], (q,)+h[v]) > 0:
                    return False
                if u not in g:
                    continue
                if v in g:
                    if compare(g[v], g[u]+(q,)) > 0:
                        return False
                elif self.goal not in g or compare(
                        g[u]+(q,)+h[v], g[self.goal]) < 0:
                    return False
            return True
        except (ValueError, TypeError, KeyError, AttributeError,
                IndexError, ArithmeticError, NotImplementedError):
            return False


@dataclass(frozen=True)
class RoutingRun:
    certificate: GoalCertificate
    comparisons: int
    relaxations: int

    @property
    def expanded(self):
        return len(self.certificate.settled)


def route(graph, start, goal, method="dijkstra", *, max_bits=256):
    """Same exact scan queue and goal stop for every heuristic."""
    if type(graph) is not SymbolicPathGraph:
        raise TypeError("Expected a SymbolicPathGraph")
    if type(max_bits) is not int or not 1 <= max_bits <= 1024:
        raise ValueError("Invalid comparison budget")
    points = dict(graph.points)
    if start not in points or goal not in points:
        raise ValueError("Unknown endpoint")
    h = _heuristics(graph, goal, method)
    outgoing = {v: [] for v in points}
    for (u, v), q in graph.edge_squares().items():
        outgoing[u].append((v, q))
    comparisons = relaxations = 0

    def compare(a, b):
        nonlocal comparisons
        comparisons += 1
        return compare_lengths(a, b, max_bits=max_bits)

    paths, costs = {start: (start,)}, {start: ()}
    done = set()
    while True:
        pending = sorted(costs.keys()-done)
        if not pending:
            break
        u = pending[0]
        for v in pending[1:]:
            c = compare(costs[v]+h[v], costs[u]+h[u])
            if c < 0 or (c == 0 and compare(h[v], h[u]) < 0):
                u = v
        done.add(u)
        if u == goal:
            break
        for v, q in outgoing[u]:
            relaxations += 1
            if v in done:
                continue
            cost = costs[u]+(q,)
            if v not in costs or compare(cost, costs[v]) < 0:
                costs[v] = cost
                paths[v] = paths[u]+(v,)
    result = GoalCertificate(graph, start, goal, method,
                             tuple((v, paths[v]) for v in sorted(done)))
    return RoutingRun(result, comparisons, relaxations)


def _grid(name, shape, diagonal, blocked=()):
    n = len(shape)
    lattice = Lattice(name, tuple(tuple(g if i == j else 0
                                       for j in range(n))
                                 for i, g in enumerate(diagonal)))
    def label(x):
        return ":".join(map(str, x))
    points = set(product(*(range(k) for k in shape)))-set(blocked)
    edges = []
    for x in sorted(points):
        for i in range(n):
            for d in (-1, 1):
                y = tuple(v+d if j == i else v for j, v in enumerate(x))
                if y in points:
                    edges.append((label(x), label(y)))
    graph = SymbolicPathGraph(lattice, tuple((label(x), x) for x in sorted(points)),
                              tuple(edges))
    return graph


def benchmark_cases():
    return (
        ("rectangle", _grid("rectangle", (10, 8), (1, 4)), "0:0", "9:5", METHODS),
        ("wall", _grid("wall", (10, 8), (1, 4), tuple((4, y) for y in range(7))),
         "0:0", "9:5", METHODS),
        ("three-dimensional", _grid("3D", (5, 5, 5), (1, 4, 9)),
         "0:0:0", "4:4:4", METHODS),
        ("irrational", _grid("irrational", (5, 5), (2, 3)),
         "0:0", "4:3", METHODS),
        ("tied-slopes", _grid("tied", (5, 5), (1, 1)),
         "0:0", "4:3", METHODS),
    )


def benchmark(repeat=3):
    if type(repeat) is not int or not 1 <= repeat <= 20:
        raise ValueError("Expected 1 to 20 repeats")
    records = []
    for name, graph, start, goal, methods in benchmark_cases():
        expected = None
        for method in methods:
            run = route(graph, start, goal, method)
            if not run.certificate.verify():
                raise ArithmeticError("Warm-up route certificate failed")
            q = run.certificate.squared_edges
            if q is None:
                raise ArithmeticError("Benchmark fixture unexpectedly unreachable")
            if expected is not None and compare_lengths(q, expected) != 0:
                raise ArithmeticError("Methods disagree")
            expected = q
            solve, replay = [], []
            for _ in range(repeat):
                t = perf_counter_ns()
                run = route(graph, start, goal, method)
                solve.append(perf_counter_ns()-t)
                t = perf_counter_ns()
                ok = run.certificate.verify()
                replay.append(perf_counter_ns()-t)
                if not ok:
                    raise ArithmeticError("Route certificate failed")
            peaks = []
            for fn in (lambda: route(graph, start, goal, method),
                       run.certificate.verify):
                tracemalloc.start()
                try:
                    value = fn()
                    peaks.append(tracemalloc.get_traced_memory()[1])
                finally:
                    tracemalloc.stop()
                if value is False:
                    raise ArithmeticError("Allocation-pass verification failed")
            records.append(dict(case=name, method=method, vertices=len(graph.points),
                                edges=len(graph.edges), length=str(run.certificate.length),
                                expanded=run.expanded, comparisons=run.comparisons,
                                relaxations=run.relaxations,
                                search_ns=int(median(solve)), replay_ns=int(median(replay)),
                                search_peak_bytes=peaks[0], replay_peak_bytes=peaks[1]))
    return dict(python=platform.python_version(), platform=platform.platform(),
                repeat=repeat, records=records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    result = benchmark(args.repeat)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        for row in result["records"]:
            print(row["case"], row["method"], "length", row["length"],
                  "settled", row["expanded"], "comparisons", row["comparisons"],
                  "search ns", row["search_ns"], "replay ns", row["replay_ns"],
                  "peak bytes", row["search_peak_bytes"], row["replay_peak_bytes"])


if __name__ == "__main__":
    main()
