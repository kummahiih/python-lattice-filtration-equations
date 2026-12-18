# Minimizing the divisibility walk equation

[Original construction](divisibility-walk.md) ·
[Runnable solver](../src/lattice_filtration_equations/divisibility_minimum.py) ·
[Lean proof](../lean/LatticeFiltration/DivisibilityMinimum.lean) ·
[Independent checks](../tests/test_divisibility_minimum.py)

The twelve-label graph needs exactly **ten connections** in the positive
category language. The following expression achieves that number. It also
costs **44** in the repository's additive tree metric, down from 115.
The two minimum claims have different scopes.

## The equation

Read `C(2, 5)` as the group containing 2 and 5. A product connects every
exposed source of its left term to every exposed sink of its right term.
Addition takes the union of edges and ports. The identity port `I` lets
the other side's boundary pass through.

```python
H = C(1, I)
B = lambda s, t: C(*s) * C(*t) * C(*s)
M = (B([3], [6, 9, 12]) +
     B([10], [2, 5]) +
     B([8, 12], [2, 4]) +
     B([4, 6], [2, 12]) +
     C(2, 5, 7, 9, 11))
W = H * M * H
```

Each `B(S,T)` connects the two groups in both directions. Its two exposed
boundaries are both S. The final group of five labels supplies the missing
ports so that M exposes every label from 2 through 12. The two outer
products connect 1 to all of them and leave all twelve labels exposed.
Removing the two identity ports keeps the same edges but leaves only
label 1 exposed. A larger equation can detect that change.

The two bottom blocks both supply the edge between 4 and 12. Set union
keeps it once. Direct matrix addition would give 48 arc occurrences
instead of 46. Take the union before computing degrees and normalizing
the transition matrix. The adjacency matrix has rational rank 11. Ten
rank-one rectangle matrices therefore cannot give it by ordinary
addition, even though ten rectangles suffice for Boolean union.

```pycon
>>> from lattice_filtration_equations.divisibility_walk import network
>>> from lattice_filtration_equations.divisibility_minimum import (
...     minimum_connections, minimum_hub_tree, count_products)
>>> from lattice_filtration_equations.compositional_deduction import expression_cost
>>> from lattice_filtration_equations.semantics import context_equal
>>> w = network(12)
>>> exact, small = minimum_connections(w), minimum_hub_tree(w)
>>> count_products(w.term), expression_cost(w.term)
(12, 115)
>>> exact.products, small.products, small.cost
(10, 10, 44)
>>> context_equal(w.term, small.term), context_equal(w.term, exact.term)
(True, True)
>>> len(small.term.operations), small.repair
(46, (2, 5, 7, 9, 11))
>>> w.mass(2), w.mass(3), w.mass(6)
(Fraction(37, 86), Fraction(61, 258), Fraction(41, 258))

```

## What the canonical lattice filtration contributes

The common-tail lattice has one coordinate for each label. For two
walkers its Gram diagonal consists of the squared degrees. More generally
raise each degree to the number of walkers. The canonical filtration
introduces equal-degree coordinates together in increasing degree order.
The first block of unit-length axes is precisely the set of leaves,
whenever there are leaves and no isolated vertices.

```pycon
>>> w.blocks()
((1, (7, 11)), (2, (5, 9)), (3, (8, 10)), (4, (3, 4, 6)), (5, (12,)), (6, (2,)), (11, (1,)))
>>> [(p.unit, p.leaf, p.center) for p in exact.peels]
[((7, 11), 7, 1), ((5, 9), 5, 10), ((9,), 9, 3)]

```

For any cutoff of at least three, a vertex other than 1 is a leaf
exactly when it is prime and exceeds half the cutoff. Every label has
1 as a neighbor except 1 itself. A composite has another proper divisor,
and a label in the lower half has its double. Conversely an upper-half
prime has neither. The Lean lemma `leaf_iff` checks this characterization
for non-hub labels.

This gives a general factorization. Remove 1 and set aside the first
unit block P. Let K describe the remaining induced graph with all its
ports. Then the whole graph is `H * (K + C(*P)) * H`, omitting empty
summands. The protected unit block needs no internal edges. The term
for K can still need extra ports.

A second application gives an exact reduction of the search. If a leaf
has sole neighbor h, the arc from the leaf to h forces a rectangle with
right side contained in the singleton h. Its reverse forces a different
rectangle with left side contained in that singleton. Neither can help
with any edge remaining after h is removed. Conversely the two stars at
h cover every incident arc. Thus removing h reduces the minimum product
count by exactly two. This argument concerns arcs, so isolated vertices
may be supplied by a free-standing group without any products.

Repeat on the remaining graph. Drop isolates before constructing the
new positive definite metric. Recompute the degrees and canonical
filtration at each step. This is different from reading off successive
blocks of the original flag. In the example the first three forced
centers are 1, 10 and 3. Only five active labels remain, namely 2, 4,
6, 8 and 12. They carry 14 directed arcs.

The metric helps find the leaves. Determining their actual neighbors
requires the labelled incidence relation. For example, 5 and 9 have equal
initial degree but become leaves of different centers. Compressing each
degree block to one vertex would lose the required connections.

## The one-way sieve is already optimal

If only arrows from a smaller label to a proper multiple are wanted,
one star per possible smaller endpoint suffices. There are exactly
floor(N/2) such endpoints. Take the arrow from each i to its double.
For i smaller than j, a rectangle containing both doubling arrows
would have to include the arrow from j to twice i. This is impossible
because the smallest strict multiple of j is twice j. Thus the stars
minimize the number of products for every cutoff. The Lean declaration
`upward_lower` proves the lower bound. On twelve labels the one-way
optimum is six. Optimizing each direction separately would miss the
ten-product solution for the actual walk.

## Proof that ten products are necessary

Consider arbitrary nested positive expressions made from vertex groups,
`+` and `*` with optional identity ports. A product contributes at most
one rectangle of ordinary arcs. A rectangle contains every directed edge
from a set S to a set T. Addition only unions existing rectangles.

Pick both directions of these five edges.

| Endpoints | Reason to look here |
| --- | --- |
| 1 and 7 | First leaf |
| 10 and 5 | Second leaf |
| 3 and 9 | Third leaf |
| 2 and 8 | Remaining core |
| 6 and 12 | Remaining core |

If one rectangle contains two arcs `a → b` and `c → d`, it must also
contain `a → d` and `c → b`. For each of the 45 pairs among the ten
chosen arcs at least one of the two cross edges is absent. Thus every
rectangle contains at most one chosen arc. The displayed equation uses
ten products, attaining the lower bound. This is the standard fooling-set
argument for biclique covers, applied to this connection matrix.

In [DivisibilityMinimum.lean](../lean/LatticeFiltration/DivisibilityMinimum.lean),
`rectangle_semantics` derives the reduction from the repository's
`GraphAlgebra` model. Theorems `minimum_connections` and `optimal` give
the lower bound. Theorems `upper_arcs`, `upper_boundary` and `upper_count`
check the ten-product expression, including the endpoints and its
ordinary arcs. Subtraction is outside the lower bound because a later
difference could remove a forbidden cross edge.

For other cutoffs the solver searches the residual graph. It suffices to
try maximal rectangles for the product objective. A rectangle can be
enlarged inside the graph, never losing an arc. Intersect the selected
adjacency rows to find all common columns, then take all rows containing
those columns. An exact set-cover recursion picks an uncovered arc and
tries every candidate containing it. The cache key is the remaining arc
set. The search supports cutoffs 2 through 20.

## What the cost of 44 minimizes

The repository's `expression_cost` counts one per listed label or
identity, one per binary operation and one for an empty group. Every
occurrence counts, including both occurrences of H. This is a tree
cost. Printed length and execution time are separate questions.

| Twelve-label representation | Products | Additive tree cost |
| --- | ---: | ---: |
| Original two stars per lower endpoint, written with singleton sums | 12 | 115 |
| Same stars using grouped vertices | 12 | 81 |
| Cheapest flat sum of directed rectangles | 10 | 67 |
| Best symmetric form with the two outer H factors | 10 | 44 |

Here the symmetric form permits any number of `B(S,T)` blocks off
vertex 1, with nonempty disjoint sides, plus a single group restoring
the missing ports when needed. The solver tries all such rectangles,
including nonmaximal ones. The state records both uncovered undirected
edges and missing boundary labels. An optimal cover never needs a
redundant block solely for ports because supplying its exposed labels
in the repair group costs less. This justifies branching only on a
still-uncovered edge. This exact search supports cutoffs 2 through 15.

### A short lower-bound certificate for the tree costs

Give each directed edge weight one except for the following changes,
applied in both directions.

| Weight | Unordered endpoints |
| ---: | --- |
| 0 | (1,2), (1,6), (1,12), (4,12) |
| 2 | (2,6) |
| 3 | (6,12) |
| 4 | (1,7), (3,9), (4,8), (5,10) |

The [independent test](../tests/test_divisibility_minimum.py) checks all
4,490 nonempty directed rectangles in the graph. Every rectangle has
total weight at most the combined size of its sides plus two. It checks
the following two totals as well.

1. The directed graph has weight 68. A flat sum of products costs the
   sum of side sizes plus two per rectangle, less one for the last
   unused addition. Its cost is at least 67. The test constructs a
   matching expression.
2. The undirected graph off vertex 1 has weight 23. Let there be b
   symmetric blocks. Each contributes its side sizes plus two, then
   one extra copy of its exposed side. Their combined first contributions
   are at least 23. The extra copies and port repair together account for
   at least eleven labels. There must be a repair because 7 and 11 are
   isolated here, so there are b additions. At least four blocks are
   necessary by the eight remaining witness arcs. Finally the two H
   groups and their two products cost six. The lower bound is
   **23 + 11 + 4 + 6 = 44**.

There is also a lower bound for arbitrarily nested positive terms
without identity ports. Twice their cost pays for all exposed ports on
both sides, the total edge weight, and twice their number of additions.
This follows by induction. A group pays for both of its boundaries.
Overlay unions them and the edge sets. A product consumes one pair of
boundaries and gains two more units of credit, enough for its rectangle.
Every intermediate edge survives, so all rectangles satisfy the bound.
A chain with no additions and nonempty ordinary groups cannot expose
all labels on its first boundary without introducing a loop at its first
connection. An empty group would itself contribute two unused units.
Thus the cost is at least **(24 + 68 + 2) / 2 = 47**. The identity
port in H gives a real advantage over this entire fragment.

The cost statements use the enumerated weight certificate and written
arguments. Lean checks the connection optimum. The least additive tree
cost over arbitrary nested expressions with identity ports or subtraction
is open here.

## Checks at other cutoffs

```pycon
>>> [(n, a.products, b.products, b.cost) for n in (6, 8, 10, 12, 14)
...  for a in [minimum_connections(network(n))]
...  for b in [minimum_hub_tree(network(n))]]
[(6, 6, 6, 22), (8, 7, 8, 30), (10, 10, 10, 39), (12, 10, 10, 44), (14, 12, 12, 52)]

```

Eight labels show why both solvers are useful. A general directed cover
needs seven connections. The symmetric form always uses an even number.

```bash
python -m lattice_filtration_equations.divisibility_minimum
python -m unittest discover -s tests -p test_divisibility_minimum.py
python -m doctest doc/divisibility-minimum.md
lake build
lake env leanchecker -v LatticeFiltration.DivisibilityMinimum
```

The [research neighbors](../neighbors.md#stationary-coincidences-on-the-divisibility-graph)
give context for biclique covers, weighted lower bounds and the connector
semantics. No general novelty or speed claim is made.

[Chapter CLXXXV](sieve-walk.md) solves for every possible middle state
between the two hub factors. It also gives degree-preserving changes
that lower the minimum to eight products or raise it to eleven.
