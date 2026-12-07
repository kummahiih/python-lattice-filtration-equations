# CI — Certificate-preserving category-equation simplification

This increment joins the original category graph saturation
with the typed transformation calculus and the replayable
[Chapter C polygon proofs](derived-geometric-certificates.md).
It extends the earlier [typed diagram layer](transformation-calculus.md)
rather than redefining upstream C, I, O, +, * or -.

## 1. Interpret the actual frozen graph

A TypedGraphFrame snapshots the supplied named lattice maps and
the original connector. The registry is not the graph: a map
in the registry cannot be used unless its edge actually occurs
in the frozen term. Ordinary exposed sinks are the left/input
boundary; ordinary exposed sources are the right/output boundary
in the upstream connection product. The frozen edges are directed
from their source labels to their sink labels.

For a finite acyclic graph, compute a topological ordering.
For each start vertex retain a composite, one representative
path and the number of paths reaching every reachable vertex.
Start with the empty identity path. Extend each retained
composite along each outgoing edge. If the destination already
has a composite, require equality of the exact typed maps,
add the path counts and retain the lexicographically least
representative. By induction on the ordering every path to
the current vertex has the same composite. Conversely a
disagreement is an explicit failure of the required parallel-path
equality. This checks internal as well as exposed paths.

The ledger includes exposed interfaces, actual edge set,
identity/zero dispatch, and all reachable boundary pairs with
their exact typed composites, path counts and representatives.
Unreachable pairs are absent, not zero maps. A common exposed
vertex has an empty identity path. Graph union does not add
the matrices of parallel paths. Cycles, foreign connectors,
unassigned edges and nonordinary exposed labels are rejected.
Literal I must first be given a typed ordinary interpretation;
the generic graph identity has no single named lattice.

The dynamic program uses at most the number of vertices
times the number of edges in composite operations (ignoring
matrix arithmetic cost); it need not enumerate exponentially
many paths. The implementation budgets vertices, registry
edges and compositions. Path counts describe the finite
frozen graph, not syntactic multiplicity of repeated summands.

## 2. Carry explicit geometric obligations

Each obligation selects an actual reachable boundary pair and
a replayable PolygonProof at the source. It is not inferred
from graph equality or matching scalar determinants.
For an isometry obligation, apply the Chapter C isometric
transport to the common composite. Intermediate edges need
not themselves be isometries.

For a full-ambient quotient obligation, specify a nonzero
proper supplied stage rank $a$. Let $B$ be the verified
adapted row basis and let $q$ be the integral coordinate
projection of the projected quotient. The required composite
in ambient coefficient columns is

```math
q(B^{\mathsf T})^{-1}.
```

Check the exact matrix and the projected target Gram,
not just its kernel rank or determinant. Chapter C then
derives the subquotient polygon with the original error factor.
A different target name in the same projected coefficient
basis is identified by an explicit identity-matrix isometry.
An arbitrary map to a lattice with the right metric need
not be this quotient map and is rejected.

These are two specific obligation kinds; general maps,
arbitrary quotient coordinate changes, finite-level label
descent and arbitrary internal certificate obligations are
not silently inferred.

## 3. Graph extraction and independent replay

Use the existing saturation engine with its contextual
graph witnesses. Verify the whole expression's contextual
equality, including connector and dispatch, and nonincreasing
structural cost. Independently compute the graph ledgers
before and after extraction; require exact ledger equality.
Then replay the specified polygon obligations on both
boundary ledgers and compare the resulting raw geometric
states with the recorded outcomes.

The intermediate graph rewrite witnesses are checked for
their graph semantics, not asserted to be independently
typed subdiagram proofs. The final typed ledger and obligation
replay are separate checks. This is intentionally a final
extraction verifier, not a proof of an unrestricted
typed congruence rule for every local graph context.

    >>> from lattice_filtration_equations.certified_graph import worked_example
    >>> c = worked_example()
    >>> c.verify()
    True
    >>> c.solution.cost
    7
    >>> c.solution.cost < c.solution.original_cost
    True
    >>> c.original_ledger.boundary[0].count
    2
    >>> c.original_ledger.mapping("L","Q").matrix
    ((Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)))
    >>> tuple(map(int,c.outcomes[0].determinants)),c.outcomes[0].exact
    ((1, 4, 36), True)

Here the expanded graph is L*A*Q + L*Q and the optional
middle expression is L*(A+I)*Q (with C around ordinary
labels). Both paths realize the same integral quotient from
the rank-three diagonal lattice. Its factored root uses
exponent 40, so replay derives the quotient certificate without
expanding the enormous tensor witnesses. The optional middle
is graph syntax, not the sum of an isometry and an identity
matrix of incompatible types.

## 4. Negative controls and scope

The existing noncommuting triangle has graph-equivalent
expanded and factored expressions but composites 6 and 5.
The graph verifier rejects both before attempting to transport
any certificate. A separate isometric example has maps
with equal metric pullbacks but unequal matrices; that
triangle is likewise rejected. Independent tests enumerate
paths in a small acyclic graph to compare the dynamic-program
counts and composites. They also reject absent paths,
foreign connectors, cycles, wrong quotient maps even with
the correct target metric, foreign polygon sources and
tampered result records.

The original and extracted upstream terms are not immutable
objects. Replay recomputes their ledgers and checks against
the stored original ledger, rather than assuming that a
previous result is automatically valid after mutation.
The supplied typed frame stores immutable lattice maps.
This is a mathematical verification API, not a security
sandbox for arbitrary Python objects.

No dependency changes, new local Lean theorem, general
graph-to-map inference, speedup or complete e-matching
claim is made. Browser-rendered math was not independently
inspected. This completes the proposed implementation
sequence for unified symbolic geometry, subject to CI and
integration; whole-paper work remains closed.

Run with `python -m lattice_filtration_equations.certified_graph`.

**Python example source:** [`certified_graph.py`](../src/lattice_filtration_equations/certified_graph.py)
