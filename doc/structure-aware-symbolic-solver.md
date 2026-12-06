# Research design: lattice-guided equality saturation

## Goal and scope

Can geometric structure reduce the search required to discover compact
graph equations? This is a classical research hypothesis inspired by
[Anthropic's canonical lattice filtration research](https://github.com/anthropics/formal-math/tree/main/lattices),
not an implementation of its quantum algorithm. We separate exact
mathematical filtration, heuristic candidate discovery, semantic verification,
and symbolic cost extraction.

The reference algebra is
[python-category-equations 1.0.0](https://github.com/kummahiih/python-category-equations):
addition unions connections, multiplication connects exposed endpoints,
discard subtracts, and identity/zero affect boundaries. Graph equality
includes the connector, sinks, sources and connections. Printed expressions
are not unique structural states.

## Embedding

Let A be the binary adjacency matrix, with one row per vertex with outgoing
edges and one column per vertex with incoming edges. Store row neighborhoods
as sets; no connector is executed. Given a positive integer regularizer
lambda, define

$$
\begin{aligned}
G&=AA^T+\lambda I\cr 
\|v\|_G^2&=\|A^Tv\|_2^2+\lambda\|v\|_2^2.
\end{aligned}
$$

G is positive definite even when A is rank deficient. Its Euclidean lattice
is on integer row coefficients. Row and column permutations do not change
the geometric problem except for a corresponding coordinate permutation.
The regularizer and embedding are design choices, not a proven optimal
representation. The dual construction $A^TA$ could expose shared sources;
it is future work.

A short difference e_i-e_j measures the symmetric difference of the two
neighborhoods plus 2 lambda. Short multi-row relations such as
e_a+e_b-e_c-e_d can reveal collective dependencies. A short relation is
not itself an algebraic rewrite or proof, and a relation in ordinary
integer arithmetic need not be a valid factorization in the idempotent
graph algebra.

## First implemented experiment

For every pair of rows with common neighbors, take the rank-two principal
Gram matrix. Run the existing exact rank-two canonical filtration. Propose
a factorization only if the canonical first stage is a primitive line
spanned by (1,-1) up to sign. This is a deliberately restrictive heuristic,
not the canonical filtration of the full row lattice.

The worked example uses six common destinations and one distinct destination
per row. Its Gram matrix is ((8,6),(6,8)), determinant 28. The shortest
difference has squared length 4, so $4^2\lt 28$ and the canonical filtration
has a rank-one intermediate stage. The factorization shares the common
neighborhood and keeps each residual row.

    >>> from category_equations import from_operator
    >>> from lattice_filtration_equations import embed_equation, lattice_candidates
    >>> I, O, C = from_operator(lambda a, b: None)
    >>> original = C("a") * C(1,2,3,4,5,6,7) + C("b") * C(1,2,3,4,5,6,8)
    >>> embed_equation(original).gram
    ((8, 6), (6, 8))
    >>> candidate, = lattice_candidates(original)
    >>> candidate.filtration[1].basis
    ((1, -1),)
    >>> candidate.filtration[1].det_squared
    4
    >>> candidate.expression == C("a","b") * C(1,2,3,4,5,6) + C("a") * C(7) + C("b") * C(8)
    True
    >>> candidate.expression == original
    True
    >>> candidate.savings > 0
    True

The candidate constructor now repairs the row-star boundary to match the
input, using the original algebra: C(S)*O exposes only sinks, O*C(T)
exposes only sources, subtraction removes extra endpoints without removing
edges, and addition restores missing ones. The geometry is still on the
edge matrix; endpoint sets and literal dispatch flags are retained as
metadata and checked, not inferred from adjacency. An edgeless input has
no pair candidates. All accepted candidates are checked using full
contextual equality, including both endpoint sets. The certificate stores the pair Gram matrix and exact
filtration stages; the expression is checked by graph equality, not by
assuming the lattice implies equality. No claim is made that the candidate
is the shortest expression or an elementary rewrite path.

## Controls and falsifiable hypothesis

The immediate control is direct pairwise neighborhood intersection using
the same construction, semantic check and cost. It does not run filtration.
Every guided candidate belongs to the control's candidate set; a pair scan
already computes the intersection. Therefore the lattice filter cannot be
claimed to discover more pairwise candidates or to be inherently faster.
It may reduce downstream work at the cost of missing useful rewrites.
The current pair scan is quadratic in row count and pays the cost of set
intersections and, for guided pairs, exact rank-two reduction. Measure
whether the filter helps before adopting it.

Compare: (A) upstream bounded best-first rewrite search, (B) direct graph
factoring, (C) ordinary equality saturation, (D) geometry-guided equality
saturation. The first experiment implemented B and the candidate-generation
part of D. The second adds bounded C and D modes. Compare wall time, peak memory, proposed/verified candidates,
expanded states or e-nodes, final cost, and proof length. Use seeded synthetic
graphs with known repeated motifs, unrelated random graphs, and adversarial
cases where the filter misses useful factorizations; include permutations,
regularizer choices and matched search budgets. Start at 8–64 vertices.
Measure geometry cost separately and report negative results. Printed
character count is the current simple cost; a later extraction cost should
include operator count, atom references and sharing.

## Second experiment: equality saturation

The initial e-graph is now implemented. See [equality saturation](equality-saturation.md)
for executable examples, supported grammar, congruence invariants, witness
semantics and the three saturation modes. The architecture below describes
the broader research direction beyond the bounded concrete-matching prototype.

## Later architecture

    category equation -> adjacency/Gram -> filtration or short relations
                       -> candidate generator -> semantic verifier
                       -> e-graph -> cost extraction -> expression + proof

Use a structural expression DAG and an e-graph with congruence closure:
intern nodes by operation and child e-class IDs, union only verified
equivalences, rebuild congruence, and extract the lowest-cost expression
within a budget. Keep semantic signatures separate from syntax and retain
rewrite witnesses with actual intermediate expressions. The graph algebra's
semantic equality is an oracle for complete candidate equations; using it
for arbitrary subexpression equivalences requires checking congruence and
special identity/zero semantics. Do not equate expressions merely because
their printed strings match. The existing upstream solver is a useful
reference, not an equality-saturation engine.

For higher-order geometry, add exact low-rank algorithms or clearly labeled
heuristic lattice reduction, then attempt to turn multi-row relations into
candidate bicliques or shared motifs. Use a full-lattice filtration only
where its mathematics is actually implemented; the current exact solver
handles diagonal Gram matrices of arbitrary rank and general rank two.
Orthogonal decomposition and graph component partitioning are different
operations; neither implies the other. Decomposition is safe only when
boundary semantics and the objective permit recombination. A native Rust
backend can be evaluated after algorithmic benchmarks identify the real
bottlenecks.

Research hypothesis: geometry-guided proposals improve search cost at
matched final expression quality on structured problems compared with
non-geometric controls. No evidence of such an improvement is established
by the current prototype.
