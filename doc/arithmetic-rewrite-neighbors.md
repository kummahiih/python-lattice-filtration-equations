# DSP IV · Arithmetic guards on category-equation rewrites

[Chapter](arithmetic-rewrites.md) · [DSP II sources](filter-equation-neighbors.md) · [DSP III sources](stream-equation-neighbors.md) · [Research neighbors](../neighbors.md)

## 1. Which algebra is actually available?

The dependency is
[77fe468](https://github.com/kummahiih/python-category-equations/tree/77fe468c8b05159eb74de25540d649afc9f26395)
of python-category-equations (version 1.1.0). On 24 December 2026 its
actual default branch **master** was
[6f392eb](https://github.com/kummahiih/python-category-equations/commit/6f392ebdc70c21d07a80016ee78b831e5eac78aa).
The diff from the pin to that head changes only README.md, adding
project history. Inspect the pinned
[term.py](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/term.py),
[category.py](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/category.py),
[operation.py](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/operation.py),
[analysis.py](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/analysis.py)
and [regressions](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/test_regressions.py).
No dependency update is needed.

An ordinary generator exposes two sets of labels; multiplication
adds the Cartesian product of exposed right and left labels as
frozen connector calls. Addition unions and subtraction discards
sets of calls and endpoints independently. Special literal identity
and zero dispatch matters. Evaluation has no arithmetic signal
meaning until a connector and a gate interpretation supply it.
Structural factorization of chains and single-layer diamonds is
opt-in in the upstream `EquationMap`. It reconstructs a candidate
from edges and rechecks exposures and equality; `get_route` is bounded
syntactic search, not an arithmetic path solver. The upstream
[Lean slice](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/lean/README.md)
formalizes a Set/product reading, not the Python multiplication.
The contextual key in this repository retains connector identity,
literal dispatch and interfaces. It does not contain a gain table,
clock, state lattice or metric.

## 2. Established categories of diagrams and partial maps

- Baez and Erbele, [Categories in Control](https://math.ucr.edu/home/baez/control.pdf),
  §§3–4, present linear maps and linear relations over a field as
  PROPs with specified generators and equations. The upstream set of
  frozen connectors is not such a PROP presentation. Our state-square
  interpretation is linear but does not confer its axioms on graph operations.
- Bonchi, Sobociński and Zanasi, [The Calculus of Signal Flow Diagrams I:
  Linear Relations on Streams](https://discovery.ucl.ac.uk/id/eprint/1561409/1/paperInfComp.pdf),
  give denotational equality and a stream diagram realizability
  theorem. [Zanasi's thesis](https://arxiv.org/abs/1805.03032)
  compares operational and denotational behavior. Our operational
  constraint is integrality of a particular common state grid at
  each implementation along a rewrite, not merely realizability as
  a signal-flow graph.
- Fong, [Decorated Cospans](https://arxiv.org/abs/1502.00872),
  gives a categorical construction of compositional decorated open
  systems. A decoration here is an explicit gate interpretation and
  an ordered interface, not a proof that C,+,* satisfy a cospan calculus.
- Cockett and Lack,
  [Restriction Categories I: Categories of Partial Maps](https://doi.org/10.1016/S0304-3975(00)00382-0),
  develop partial maps via a stable class of monics and restriction
  idempotents. Our composed domains are pullbacks of inclusions;
  because our maps are bijective onto their images, they are partial
  isomorphisms. This is a specialization of established theory.
- Exel, [Partial Actions of Groups and Actions of Inverse Semigroups](https://arxiv.org/abs/funct-an/9511003),
  relates partial group actions to inverse semigroup actions.
  The maximal endpoint transports arise by restricting a total
  action on order-tagged chart points. Composites of elementary
  restricted maps can be proper restrictions of that endpoint action.
  Do not identify the two as ordinary group representations.
- Studenmund, [Abstract commensurators of lattices in Lie groups](https://doi.org/10.4171/CMH/354),
  §3, works with equivalence of isomorphisms on finite-index subgroups.
  This equivalence deliberately forgets the choice of finite-index
  domain, which is exactly the information our rewrite problem needs.

## 3. Permutations, local lattices and search

Björner and Brenti, [Combinatorics of Coxeter Groups](https://link.springer.com/book/10.1007/3-540-27596-7),
Chapters 1 and 3, distinguish Coxeter length and weak order. The
ordinary adjacent generators of the symmetric group give the
permutohedron graph and the braid moves between reduced words.
Our permitted swaps form a state-dependent induced subgraph;
the reduced-word theorem for the ambient group is not a theorem
about guarded paths. The downward ideal property at one prime is
a consequence of the particular rational swap coefficient. The
four-label example even in one such ideal is not geodesically convex.
Globally disconnected examples rule out linear extensions of a poset
in general. We have not proved a building, greedoid or general
Bruhat-order identification; such statements would require separate
axioms and a comparison map.

The local lattice method is the familiar exactness of localization
and primary decomposition of finite abelian groups. The contribution
in DSP IV is applying the valuation-sort route to *the whole endpoint
lattice* at once: this gives a finite join of integer path domains
equal to the endpoint domain, even though no route may realize it.
The Smith and Hermite tests are classical algorithms. The
[CCXVI glue](glue-extension.md) and [CCXVII shifted sections](shifted-sections.md)
give more detailed tests on fixed lattices, not on the connectivity
of the graph of labelled implementations. Dijkstra's
[shortest path paper](https://doi.org/10.1007/BF01386390) underlies
the bottleneck adaptation; the antichain search uses exact lattice
inclusion, unlike a scalar cost-only shortest path.

## 4. State modules and conditional equality

Sontag's [linear realization over integral domains](https://sontaglab.org/FTPDIR/lat.pdf)
and Rouchaleau–Sontag,
[Minimal realizations over Noetherian domains](https://sontaglab.org/FTPDIR/rouchaleau_sontag_minimal_realizations_noetherian_domains_jcss_1979.pdf),
treat reachable state modules and realization questions over rings.
The state grid here need not be invariant under a tick. The fixed
horizon integer source history is a different object from an invariant
state module over a ring. Forney,
[Minimal Bases of Rational Vector Spaces, with Applications to
Multivariable Linear Systems](https://doi.org/10.1137/0313029),
provides polynomial matrix factorizations and controllability indices
over a field. DSP V must account for arithmetic module structure
over the integers, not simply take a minimal polynomial basis over
the rationals. The DSP III sources distinguish the numerical Hankel
and character counts; Kalman and Willems are relevant to the former
and behavioral observation but do not imply a graph of integral
state rewrites.

Singher and Itzhaky,
[Colored E-Graph: Equality Reasoning with Conditions](https://arxiv.org/abs/2305.19203),
represent equality under multiple assumptions. Our indexed
common-chart guard is a specific condition. Its domain composition
is intersection, and the join theorem is not a license to merge
conditioned equivalences at the lattice sum. Any integration with
colored equality saturation must preserve the observation, transport,
and the exact guard. The implementation uses an explicit typed
route graph rather than claiming a general conditional e-graph.

For canonical geometry, Grayson's
[Reduction Theory Using Semistability, Corollary 1.29](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=14)
gives the ordered semistable quotient test. Canonical flags are
isometry invariants but need not be invariant under a lattice
bijection. See the rank-two example in DSP IV.

## 5. Formalization and priority

[Mathlib's Coxeter length API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Coxeter/Length.html)
defines `CoxeterSystem.length` and `CoxeterSystem.IsReduced`. Its group
relations concern the ambient group, not partial guards. Mathlib
localization, submodule and finite quotient theories could be useful
in a future formal join theorem. This project retains its no-Mathlib
policy and the existing toolchain; the small local Lean model states
the predicate and ring closure premises explicitly. The exact
localization, sorting, finite-index, HNF and graph-distance proofs in
the chapter remain written arguments.

The source comparisons concern established mathematics. In particular
partial bijections, pullbacks, local arithmetic, reduced words and
Pareto search are not novel concepts. The DSP IV results are the
specific arithmetic obstruction and detour examples, valuation-sort
feasibility and endpoint-domain join for these category-equation
implementations. No claim that these results are historically first
is made without a more extensive comparison of integral
realization and reconfiguration literature.
