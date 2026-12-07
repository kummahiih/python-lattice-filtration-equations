# Lattice search benchmarks

[Back to README](../README.md#benchmarks-and-lightweight-certificates)

Reproducible comparisons on matched inputs, with exact mathematical
objectives and independently checked results. Timing and allocation
measurements are environment-dependent; deterministic work counts
are not substitutes for total cost.

| Benchmark | Objective | Methods |
| --- | --- | --- |
| [CVIII / CXXXVI shortest-path routing](#shortest-path-routing) | Minimum sum of Euclidean edge lengths on a finite directed lattice graph | Goal-directed Dijkstra, Euclidean A*, canonical-stage A*; original full-source Dijkstra as test control |
| [CVI shortest-vector comparison](svp-benchmark.md) | Minimum squared length of a nonzero lattice vector | Unit/pair-seeded enumeration, Gauss, symbolic and lightweight certificates |
| [CVII lightweight SVP extension](lightweight-svp.md) | First-minimum bound and certificate | Direct length bound, signed proposals and exact baselines |

## Shortest-path routing

CXXXVI compares goal-directed Dijkstra, Euclidean A* and
canonical-stage A* on the same finite directed lattice graphs.
All three minimize the sum of Euclidean edge lengths, and all
three must pass a goal optimality certificate. The original CVIII
full-source Dijkstra serves as an independent control in the tests.
See the [mathematical derivation and certificate](shortest-path-benchmark.md)
and [illustrated routing tutorial](symbolic-shortest-path.md).

### Matched cases

| Case | Graph | Gram diagonal | Purpose |
| --- | --- | --- | --- |
| rectangle | 10 by 8 grid | (1, 4) | Anisotropy, unobstructed route |
| wall | Same grid with seven blocked sites | (1, 4) | Detour |
| three-dimensional | 5 by 5 by 5 grid | (1, 4, 9) | Three stages |
| irrational | 5 by 5 grid | (2, 3) | Radical comparisons |
| tied-slopes | 5 by 5 grid | (1, 1) | One-stage control |

### Independently reproduced work counts

An independent exact-arithmetic control uses integer squarefree radical
normalization and integer dyadic intervals, separate from the repository's
rational square-class comparator. It reproduces the same scan queue,
tie rule, and permitted grid edges, and checks all consistency and
settled-cut inequalities. The deterministic counts below were independently calculated and then
confirmed by both Python CI jobs in [PR #201](https://github.com/kummahiih/python-lattice-filtration-equations/pull/201):

| Case | Exact optimum | Settled Dijkstra / Euclidean / stages | Comparisons Dijkstra / Euclidean / stages |
| --- | --- | --- | --- |
| rectangle | 19 | 74 / 47 / 15 | 760 / 491 / 194 |
| wall | 27 | 52 / 43 / 37 | 215 / 165 / 336 |
| three-dimensional | 24 | 125 / 114 / 13 | 2883 / 2756 / 246 |
| irrational | 4√2 + 3√3 | 23 / 14 / 8 | 80 / 77 / 50 |
| tied-slopes | 7 | 24 / 14 / 14 | 119 / 78 / 78 |

The independent counts are regression-tested against the installed
repository in CI; both Python versions passed. The wall is an important counterexample:
the stronger heuristic settles fewer vertices but performs more
comparisons with this scan queue. The tied case gives identical work
counts for the two A* methods. Work counts alone do not establish wall-clock improvement.

### Recorded CI measurements

Source: [PR #201, successful CI run 47639520358](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47639520358),
2026-12-06, exact head commit
[91761bf](https://github.com/kummahiih/python-lattice-filtration-equations/commit/91761bf33ea1fc8f28386dea27ac271b2c5e23ba).
Both jobs used one timed repetition after warm-up; these are actual
observations on shared CI runners, not repeatable speed guarantees.
Search time includes the heuristic and component certificate setup.
All optimality checks passed.

#### Python 3.10 search time (ms)

| Case | Dijkstra | Euclidean A* | Stage A* |
| --- | ---: | ---: | ---: |
| rectangle | 74.94 | 66.64 | **28.29** |
| wall | 33.12 | **28.90** | 41.79 |
| three-dimensional | 236.32 | 389.65 | **58.44** |
| irrational | 8.65 | 8.53 | **6.99** |
| tied-slopes | **7.53** | 7.79 | 8.79 |

#### Python 3.12 search time (ms)

| Case | Dijkstra | Euclidean A* | Stage A* |
| --- | ---: | ---: | ---: |
| rectangle | 38.50 | 34.51 | **15.50** |
| wall | 16.74 | **14.75** | 22.12 |
| three-dimensional | 119.64 | 200.07 | **29.86** |
| irrational | 4.51 | 4.52 | **3.88** |
| tied-slopes | **3.97** | 4.05 | 4.80 |

On the three-dimensional grid, the recorded stage search time is
about 4.04 times faster than Dijkstra and 6.67 times faster than
Euclidean A* on Python 3.10; the Python 3.12 ratios are about
4.01 and 6.70. This is a search-only comparison, not a combined
search-and-verification speedup. The wall and tied-slope cases
show slower stage search on both runners.

<details>
<summary>Certificate replay and traced allocation peaks (both Python versions)</summary>

Python 3.10 ([job log](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47639520358/job/146050447723)):

| Case | Method | Replay (ms) | Search peak (bytes) | Replay peak (bytes) |
| --- | --- | ---: | ---: | ---: |
| rectangle | Dijkstra | 43.21 | 251976 | 180552 |
| rectangle | Euclidean A* | 41.08 | 194300 | 114312 |
| rectangle | Stage A* | 29.31 | 83144 | 79344 |
| wall | Dijkstra | 33.53 | 102592 | 100848 |
| wall | Euclidean A* | 36.21 | 84176 | 85640 |
| wall | Stage A* | 33.63 | 91531 | 78936 |
| three-dimensional | Dijkstra | 93.58 | 114160 | 89204 |
| three-dimensional | Euclidean A* | 117.05 | 121200 | 138648 |
| three-dimensional | Stage A* | 73.39 | 98702 | 113768 |
| irrational | Dijkstra | 7.97 | 22512 | 19480 |
| irrational | Euclidean A* | 23.31 | 65320 | 72624 |
| irrational | Stage A* | 8.76 | 37168 | 43552 |
| tied-slopes | Dijkstra | 8.03 | 41520 | 47512 |
| tied-slopes | Euclidean A* | 9.03 | 35944 | 30624 |
| tied-slopes | Stage A* | 10.05 | 36656 | 31324 |

Python 3.12 ([job log](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47639520358/job/146050447945)):

| Case | Method | Replay (ms) | Search peak (bytes) | Replay peak (bytes) |
| --- | --- | ---: | ---: | ---: |
| rectangle | Dijkstra | 22.75 | 248056 | 177928 |
| rectangle | Euclidean A* | 22.01 | 191048 | 111688 |
| rectangle | Stage A* | 16.05 | 80528 | 77792 |
| wall | Dijkstra | 17.47 | 99304 | 98200 |
| wall | Euclidean A* | 19.13 | 80880 | 83384 |
| wall | Stage A* | 18.21 | 88928 | 77960 |
| three-dimensional | Dijkstra | 47.76 | 107344 | 84032 |
| three-dimensional | Euclidean A* | 60.23 | 114320 | 133320 |
| three-dimensional | Stage A* | 37.96 | 93984 | 110824 |
| irrational | Dijkstra | 4.33 | 21232 | 18576 |
| irrational | Euclidean A* | 5.15 | 35088 | 27432 |
| irrational | Stage A* | 4.91 | 26144 | 23112 |
| tied-slopes | Dijkstra | 4.44 | 21064 | 18672 |
| tied-slopes | Euclidean A* | 4.87 | 21256 | 19504 |
| tied-slopes | Stage A* | 5.65 | 21896 | 20088 |

</details>

The traced allocation peaks are Python allocations, not process RSS.
Replay is an additional independent certificate check, measured
separately. No general complexity or runtime claim follows from
these small fixtures.

### Reproduction and verification

The grid edges are explicitly supplied in both directions. The original
CVIII API can also freeze edges from a category-equation term. Unit
tests compare every fixture to the original full-source certificate,
verify exact costs and deterministic settled counts, reject diagonal
edges in the stage heuristic, and test tampered and unreachable proofs.

```pycon
>>> from lattice_filtration_equations.shortest_path_benchmark import benchmark_cases, route
>>> _, graph, start, goal, methods = benchmark_cases()[0]
>>> runs = [route(graph, start, goal, m) for m in methods]
>>> [r.certificate.length for r in runs]
[19, 19, 19]
>>> all(r.certificate.verify() for r in runs)
True
>>> runs[2].expanded < runs[1].expanded
True

```

Run the shortest-path benchmark and tests:

```bash
python -m lattice_filtration_equations.shortest_path_benchmark --repeat 3
python -m lattice_filtration_equations.shortest_path_benchmark --repeat 3 --json
python -m unittest discover -s tests -p test_shortest_path_benchmark.py -v
```

The JSON contains case, method, graph size, exact length, settled vertices
(including the goal), examined outgoing edges (relaxations), search radical
comparisons, median search and independent replay nanoseconds, and separate
Python allocation peaks. Setup of the heuristic and component certificates
is included in search and replay. Graph construction is common and excluded.
The allocation pass is separate from timing; traced allocation is not RSS.
CI runs the small comparison on both Python versions. No timing threshold
is a correctness test; absolute runner timings vary. Reduced settled counts
alone do not prove reduced runtime. Rank, vertex and edge budgets remain
those of CVIII; radical comparisons fail closed on precision exhaustion.
No new dependencies or Lean claims are introduced.

<details>
<summary>Typeset irrational optimum (GitHub browser)</summary>

```math
4\sqrt{2}+3\sqrt{3}.
```

</details>

## Shortest-vector benchmarks

The existing [CVI matched SVP comparison](svp-benchmark.md) and
[CVII lightweight extension](lightweight-svp.md) remain on their
original pages.

```bash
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

**Python example sources:** [`shortest_path_benchmark.py`](../src/lattice_filtration_equations/shortest_path_benchmark.py) · [`svp_benchmark.py`](../src/lattice_filtration_equations/svp_benchmark.py)
