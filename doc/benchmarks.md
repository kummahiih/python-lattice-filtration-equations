# Lattice search benchmarks

[Back to README](../README.md#benchmarks-and-lightweight-certificates)

Reproducible comparisons on matched inputs, with exact mathematical
objectives and independently checked results. Timing and allocation
measurements are environment-dependent; deterministic work counts
are not substitutes for total cost.

| Benchmark | Objective | Methods |
| --- | --- | --- |
| [CVIII / CXXXVI shortest-path routing](shortest-path-benchmark.md) | Minimum sum of Euclidean edge lengths on a finite directed lattice graph | Goal-directed Dijkstra, Euclidean A*, canonical-stage A*; original full-source Dijkstra as test control |
| [CVI shortest-vector comparison](svp-benchmark.md) | Minimum squared length of a nonzero lattice vector | Unit/pair-seeded enumeration, Gauss, symbolic and lightweight certificates |
| [CVII lightweight SVP extension](lightweight-svp.md) | First-minimum bound and certificate | Direct length bound, signed proposals and exact baselines |

## Routing work-count preview

The independent exact control gives settled counts 74 / 47 / 15
for the rectangular grid and 125 / 114 / 13 for the three-dimensional
grid (Dijkstra / Euclidean A* / canonical-stage A*). The obstructed
wall example has fewer settled vertices but more comparisons with the
stage heuristic. See the [complete work-count table](shortest-path-benchmark.md#independently-reproduced-work-counts)
for all five cases, exact costs, counterexamples and verification scope.

## Run the matched comparisons

```bash
python -m lattice_filtration_equations.shortest_path_benchmark --repeat 3 --json
python -m lattice_filtration_equations.svp_benchmark --repeat 5 --json
```

Routing and SVP solve different problems; do not compare their timings
as if they were interchangeable solvers. Both report search or
construction separately from additional verification and trace Python
allocation in a separate pass. See the linked chapters for exact
measurement protocols, fixture limitations and negative controls.

For geometric intuition see the illustrated
[shortest-path tutorial](symbolic-shortest-path.md) and
[shortest-vector tutorial](symbolic-shortest-vector.md).
The [factored and symbolic geometry index](examples/symbolic-lattice-geometry.md)
also describes lazy metrics and symbolic cuts, with their own scoped
measurements.
