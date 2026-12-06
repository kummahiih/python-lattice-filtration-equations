# CXXXVI — Certified shortest-path benchmark with canonical-stage A*

[Benchmark index](benchmarks.md) · [CVIII tutorial](symbolic-shortest-path.md)

The equations below use readable Unicode notation so they also work in
GitHub Mobile without a LaTeX renderer. Expand the typeset-equations
section for the original LaTeX on GitHub in a web browser.

## Objective and methods

All methods minimize the sum of actual Euclidean lengths of supplied
directed edges. They do not minimize hop count, sum of squared lengths,
or the shortest nonzero lattice vector. The original CVIII full-source
Dijkstra implementation remains unchanged and is an independent control
in the tests. The new goal-directed Dijkstra and both A* methods use
the same exact scan queue, edge relaxations, radical comparator,
goal stopping rule and certificate format. Ties in priority favor
smaller remaining heuristic, then the original sorted vertex label.

For a goal t, the Euclidean heuristic is the straight-line
distance to t. The new heuristic uses [CXXVIII](filtration-concentration.md)
to obtain actual canonical orthogonal quotient groups and
[CXXXIII](orthogonal-components.md) to certify their component maps
and metric adjoints with squared norm scales one. Write Pⱼ for
their orthogonal projections. If each permitted edge belongs to a
single component, set

**h(x) = ∑ⱼ ‖Pⱼ(t − x)‖.**

For an edge from x to y, the triangle inequality in each component
and the single-component premise imply

**h(x) ≤ ∑ⱼ ‖Pⱼ(y − x)‖ + h(y)**

**= ‖y − x‖ + h(y).**

Thus the heuristic is consistent, vanishes at the goal and gives
a lower bound on every remaining allowed route. It is at least the
Euclidean heuristic by orthogonality. When the flag has just one
stage, it is the ordinary Euclidean heuristic. The implementation
checks every edge and rejects a mixed-component edge rather than
assuming the displayed equality. The verifier also independently
checks consistency on all graph edges with exact radical comparisons.
No edge is created, deleted or repriced. This is classical A* and
a block-norm argument, not a new Weyl theorem or a general speedup.

## Independent goal certificate

Each settled vertex has a feasible witness route with cost g(v).
Verify the source cost zero and every edge between settled vertices
against g(v) ≤ g(u) + w(u,v). If the goal was settled, also verify
every edge exiting the settled set against

**g(u) + w(u,v) + h(v) ≥ g(t).**

Any possible route either stays inside the set, where the edge
inequalities telescope, or exits it for the first time, where the
exit inequality and heuristic lower bound apply. The goal witness
attains the resulting lower bound. If the goal is absent, require
closure under outgoing edges, proving unreachability. This verifies
optimality without trusting the search order, though checking every
edge has its own cost. The search API returns a candidate certificate;
the benchmark and tests require its independent verification.

<details>
<summary>Typeset equations (GitHub browser)</summary>

```math
h(x)=\sum_j\lVert P_j(t-x)\rVert.
```

```math
h(x)\le \sum_j\lVert P_j(y-x)\rVert+h(y)
=\lVert y-x\rVert+h(y).
```

```math
g(v)\le g(u)+w(u,v).
```

```math
g(u)+w(u,v)+h(v)\ge g(t).
```

```math
4\sqrt{2}+3\sqrt{3}.
```

</details>

## Matched cases and measurement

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
settled-cut inequalities. The expected deterministic counts are:

| Case | Exact optimum | Settled Dijkstra / Euclidean / stages | Comparisons Dijkstra / Euclidean / stages |
| --- | --- | --- | --- |
| rectangle | 19 | 74 / 47 / 15 | 760 / 491 / 194 |
| wall | 27 | 52 / 43 / 37 | 215 / 165 / 336 |
| three-dimensional | 24 | 125 / 114 / 13 | 2883 / 2756 / 246 |
| irrational | 4√2 + 3√3 | 23 / 14 / 8 | 80 / 77 / 50 |
| tied-slopes | 7 | 24 / 14 / 14 | 119 / 78 / 78 |

These are independently calculated expected work counts, not a local
execution of the installed repository; the unit tests replay them against
the repository implementation. The wall is an important counterexample:
the stronger heuristic settles fewer vertices but performs more
comparisons with this scan queue. The tied case gives identical work
counts for the two A* methods. No wall-clock improvement is inferred.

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

Run:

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
