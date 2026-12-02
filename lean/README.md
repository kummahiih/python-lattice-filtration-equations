# Lean formalization

This directory extends the upstream Lean slice in
[python-category-equations](https://github.com/kummahiih/python-category-equations/tree/a7ccdb30877c09a3ea24b77225e3eef53caa520c/lean).
It uses the same Lean toolchain and no Mathlib. Build from the repository root:

```sh
lake build
```

- **CategoryEquations.lean** is the upstream file copied unchanged at commit
  a7ccdb30877c09a3ea24b77225e3eef53caa520c, under its MIT license
  (see UPSTREAM-LICENSE). It proves the Set/product reading of
  pipe-branch-mapPair. Its I is the identity function, not the Python
  singleton I. This is not a proof of Python multiplication.
- **GraphAlgebra.lean** models the actual graph operators with predicates
  for exposed sinks, sources and frozen directed edges, and a distinct
  literal kind for I/O. The connector is fixed. It proves congruence for
  contextual equality, shows a graph-equality counterexample for literal
  identity, proves boundary construction and repair using C, O, + and -,
  and proves pairwise neighborhood factoring at the relation level.
- **LatticeFiltration.lean** formalizes the integer rank-two Gram
  embedding in terms of shared/exclusive neighborhood counts, proves the
  difference-vector norm formula and positivity, and checks both the
  destabilizing and contrasting examples with exact arithmetic.

## Scope

The predicate model generalizes finite sets, but does not formalize Python
runtime objects, arbitrary category-valued atoms, callback execution, or
the exact implementation of the e-graph. The literal kind models the
upstream dispatch and the term equality model retains it. Boundary repair
is specified by removing the entire old boundary and adding the desired
one; the Python code uses only the differences. The pairwise factoring
lemma is a relation-level identity, not a theorem that every lattice
relation yields a graph rewrite.

The lattice arithmetic proves the stated certificate, not general
canonical filtration, shortest-vector optimality, or Gauss reduction.
A full proof of the rank-two canonical filtration algorithm, exact
delta-repair equivalence, and e-graph extraction remain future work.
There are no admitted theorems (sorry) in these files.
