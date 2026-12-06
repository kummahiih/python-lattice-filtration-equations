# CXXXVI — Certified shortest-path benchmark with canonical-stage A*

[Shortest-path benchmark results](benchmarks.md#shortest-path-routing) · [CVIII tutorial](symbolic-shortest-path.md)

The equations below use readable Unicode notation so they also work in
GitHub Mobile without a LaTeX renderer. Expand the typeset-equations
section for the original LaTeX on GitHub in a web browser.

## Objective and methods

All methods minimize the sum of actual Euclidean lengths of supplied
directed edges. They do not minimize hop count, sum of squared lengths,
or the shortest nonzero lattice vector. The original CVIII full-source
Dijkstra search algorithm is an independent control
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

</details>

## Matched cases and measurement

All shortest-path performance comparisons, fixture definitions, exact
work counts, recorded CI measurements, executable comparison and
reproduction commands are maintained in the
[shortest-path section of the benchmark subpage](benchmarks.md#shortest-path-routing).

### Independently reproduced work counts

The [complete work-count table](benchmarks.md#independently-reproduced-work-counts)
is now on the benchmark subpage. This heading remains for historical
links.

The [Lean path certificate model](../lean/CertifiedShortestPath.lean)
proves consistency telescopes and the settled cut yields optimality
for arbitrary finite walks over supplied ordered additive cost laws.
A feasible goal witness attains the lower bound; forward closure proves
unreachability. The separate integer component ledger assumes its
triangle bounds and edge cost identity. The real metric, actual radical
comparator, canonical solver and Python queue are not formalized.
The Python verifier also requires immutable witness records and a valid
comparison budget.
