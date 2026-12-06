# CXXXVI — Certified shortest-path benchmark with canonical-stage A*

[Benchmark index](benchmarks.md) · [CVIII tutorial](symbolic-shortest-path.md)

## Objective and methods

All methods minimize the sum of actual Euclidean lengths of supplied
directed edges. They do not minimize hop count, sum of squared lengths,
or the shortest nonzero lattice vector. The original CVIII full-source
Dijkstra implementation remains unchanged and is an independent control
in the tests. The new goal-directed Dijkstra and both A* methods use
the same exact scan queue, edge relaxations, radical comparator,
goal stopping rule and certificate format. Ties in priority favor
smaller remaining heuristic, then the original sorted vertex label.

For a goal $t$, the Euclidean heuristic is the straight-line
distance to $t$. The new heuristic uses [CXXVIII](filtration-concentration.md)
to obtain actual canonical orthogonal quotient groups and
[CXXXIII](orthogonal-components.md) to certify their component maps
and metric adjoints with squared norm scales one. Write $P_j$ for
their orthogonal projections. If each permitted edge belongs to a
single component, set

```math
h(x)=\sum_j\lVert P_j(t-x)\rVert.
```

For an edge from $x$ to $y$, the triangle inequality in each component
and the single-component premise imply

```math
h(x)\le \sum_j\lVert P_j(y-x)\rVert+h(y)
=\lVert y-x\rVert+h(y).
```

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

Each settled vertex has a feasible witness route with cost $g(v)$.
Verify the source cost zero and every edge between settled vertices
against $g(v)\le g(u)+w(u,v)$. If the goal was settled, also verify
every edge exiting the settled set against

```math
g(u)+w(u,v)+h(v)\ge g(t).
```

Any possible route either stays inside the set, where the edge
inequalities telescope, or exits it for the first time, where the
exit inequality and heuristic lower bound apply. The goal witness
attains the resulting lower bound. If the goal is absent, require
closure under outgoing edges, proving unreachability. This verifies
optimality without trusting the search order, though checking every
edge has its own cost. The search API returns a candidate certificate;
the benchmark and tests require its independent verification.

## Matched cases and measurement

| Case | Graph | Gram diagonal | Purpose |
| --- | --- | --- | --- |
| rectangle | 10 by 8 grid | (1, 4) | Anisotropy, unobstructed route |
| wall | Same grid with seven blocked sites | (1, 4) | Detour |
| three-dimensional | 5 by 5 by 5 grid | (1, 4, 9) | Three stages |
| irrational | 5 by 5 grid | (2, 3) | Radical comparisons |
| tied-slopes | 5 by 5 grid | (1, 1) | One-stage control |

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
