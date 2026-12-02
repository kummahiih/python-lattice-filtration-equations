# Canonical lattice filtration equations

A small classical research prototype that computes exact canonical filtrations of selected Euclidean lattices and expresses the resulting inclusion graphs with [python-category-equations](https://github.com/kummahiih/python-category-equations). Inspired by the canonical filtration used in Anthropic's November 2026 [lattice research](https://github.com/anthropics/formal-math/tree/main/lattices), not an implementation of its quantum algorithm or a cryptographic attack.

## Install and run

Python 3.10+ and Git are required. The dependency is pinned to a specific upstream commit.

```sh
python -m pip install .
python -m lattice_filtration_equations
python -m lattice_filtration_equations --gram '[[5,6],[6,8]]'
python -m unittest discover -s tests -v
```

The first command-line example uses the Gram matrix $\mathrm{diag}(1,4,16)$, i.e. an orthogonal basis with lengths 1, 2 and 4. The predicted filtration is

```text
L0 = 0
L1 = Z e1
L2 = Z e1 + Z e2
L3 = Z e1 + Z e2 + Z e3
```

Here the $`e_i`$ are coefficient vectors in the supplied basis, rather than ambient Euclidean unit vectors. The successive quotient covolumes are 1, 2 and 4. Squared cumulative covolumes are 1, 1, 4 and 64.

## Equations

The library builds genuine terms using `from_operator`:

```python
from lattice_filtration_equations import canonical_filtration, filtration_equations

stages = canonical_filtration([[1, 0, 0], [0, 4, 0], [0, 0, 16]])
e = filtration_equations(stages)
print(e.chain)
print(e.adjacent)
print(e.transitive)
assert e.chain_edges == e.adjacent_edges
```

In the notation of the underlying library, these three terms are:

```text
chain      = C(L0) * C(L1) * C(L2) * C(L3)
adjacent   = C(L0)*C(L1) + C(L1)*C(L2) + C(L2)*C(L3)
transitive = C(L0)*C(L1,L2,L3) + C(L1)*C(L2,L3) + C(L2)*C(L3)
```

The transitive term is constructed in expanded pairwise form in the code. The grouped expression above describes the same edges. `+` is a union of connections; `*` creates directed connections. `evaluate()` calls the real connector callback to collect inclusion edges. The chain and adjacent representations should have the same edges, **not necessarily the same exposed sinks and sources**; they are not claimed to be equal as library objects. `transitive` explicitly constructs all strict inclusion edges; it does not pretend the library automatically computes graph closure. Node labels map to `Stage` objects containing the actual integer coefficient bases, squared covolumes and quotient ranks.

## Mathematics and exactness

For a Euclidean lattice L, define the slope of a nonzero lattice M as $\log(\det M)/\mathrm{rank}(M)$, where det means covolume. We use the convention with increasing slopes (equivalently, decreasing slopes if one uses negative log covolume). The canonical filtration is the increasing chain of saturated sublattices with semistable orthogonal-projection quotients and strictly increasing successive slopes. Semistability means every nonzero sublattice has slope at least that of the whole lattice. Rank zero has covolume 1 by convention.

The prototype implements two exact cases:

1. **Orthogonal basis, arbitrary rank.** Sort the squared lengths and group ties. For any rank-r sublattice with integer coefficient basis, Cauchy–Binet expresses its squared covolume as a sum of products of r squared axis lengths times squared integer minors. At least one minor is nonzero, so the covolume is no smaller than that of the r shortest axes. At a strict gap, their span is the unique minimizing rank-r subspace; equal-length axes form a single semistable block. This gives exactly the canonical filtration.
2. **Arbitrary rank-two positive definite integer Gram matrix.** Gauss reduction finds a primitive shortest vector u with squared norm a. Let D be the Gram determinant. The line Zu is destabilizing exactly when $a^2<D$. If it is, the projected quotient has squared covolume $D/a$, which is strictly greater than a. Otherwise the full lattice is semistable, including equality, and no intermediate step is added. In the destabilizing case the line is unique: two independent vectors with squared lengths a would generate a sublattice of squared covolume at most $a^2<D$, impossible. The returned rank-two basis is unimodular in the original coordinates.

All determinant and threshold computations use Python integers and fractions, not floating-point logarithms. A rank-r quotient's squared covolume is stored as a rational number; its slope is $\log(d)/(2r)$, where $d$ is its squared covolume. The graph uses the actual filtration stages as nodes. The library is not itself a numerical lattice solver: the arithmetic algorithm determines which stages are canonical, then the graph equations encode them.

General canonical flag discovery for nonorthogonal lattices of rank three or greater is deliberately unsupported; the worked examples can certify supplied flags with rank-one/two quotients. diagonal Gram matrices are supported at any positive rank. This is not a general Harder–Narasimhan algorithm, a speedup claim, or a recreation of the paper's quantum sampler. The orthogonal method takes $O(n^2)$ input inspection and $O(n\log n)$ sorting; the graph closure uses $O(k^2)$ explicit edges for k stages. Graph term construction may cost more due to upstream implementation details.

## Tests and verification

- Exact arithmetic tests cover equal slopes, noncoordinate shortest vectors, stable lattices, invalid input and a brute-force rank-two cross-check.
- Graph integration tests check the actual library's evaluated edges for a multi-step filtration and a semistable lattice.
- The arithmetic suite was executed successfully when this project was assembled. The integration suite was not executable in that environment because the upstream package was not installed and network access was unavailable. GitHub Actions is configured to run both suites when published.

## Worked examples for human reasoning

[Executable lattice examples](doc/worked-lattice-examples.md) show how
canonical stages, equal-slope refinements, optional paths, boundary
termination, subtraction and changes of basis become readable symbolic
equations. They retain exact lattice metadata and check the inclusions.
Run `python -m lattice_filtration_equations.examples` to compare all
three solver modes with hand-written forms. The [second collection](doc/advanced-lattice-examples.md)
adds summand interleavings, slope merging, meet/join and exact projected
quotient maps. Run `python -m lattice_filtration_equations.advanced_examples`
for the corresponding solver comparisons. The [third collection](doc/dual-lattice-examples.md)
adds oblique decompositions, rational quotient metrics, dual canonical flags
and annihilator reversal of refinement diagrams. Run
`python -m lattice_filtration_equations.dual_examples` for its comparisons. The [fourth collection](doc/coupled-lattice-examples.md)
certifies supplied higher-rank flags in coupled semistable components and
uses the symbolic algebra to select the canonical subdiagram. Run
`python -m lattice_filtration_equations.coupled_examples`.

The [fifth collection](doc/automatic-discovery.md) automatically discovers
mixed rank-two blocks in coupled higher-rank metrics and certifies the
resulting flag. It also compares the upstream opt-in structural rule
with the original solver. Run `python -m lattice_filtration_equations.discovery`.
The search is bounded and does not discover arbitrary higher-rank flags.

The [sixth collection](doc/collective-relations.md) discovers collective
signed relations across three components and rank-one/two flags without
a prescribed coordinate pairing. It includes a reusable symbolic selection
identity and exact metric expansion. Run
`python -m lattice_filtration_equations.collective`.

The [seventh collection](doc/transformation-calculus.md) adds typed lattice
maps, changes of basis, quotient projections, duality and metric cancellation,
with exact path equality and commuting-diagram checks alongside graph
rewriting. Run `python -m lattice_filtration_equations.transformations`.

The [eighth collection](doc/symbolic-transformations.md) adds typed symbolic
map expressions, bounded semantic-class saturation, checked algebraic
witnesses and explicit pullback metric expansions. Run
`python -m lattice_filtration_equations.symbolic_examples`.

The [ninth collection](doc/parametric-families.md) derives exact symbolic
parameter regions for equal coupled A2 components and a three-component
LDL family. It checks rational specializations with the existing flag
certifier, merges equal-slope blocks by the extension theorem, and
retains symbolic and typed metric identities separately. Run
`python -m lattice_filtration_equations.parametric`.

The [tenth collection](doc/equal-family-classification.md) completes the
equal-component rank-four family by symmetry: the swap and common A2
rotation exclude every other proper canonical stage. This proves
semistability for the entire weak-coupling region, independently of
bounded discovery. Run
`python -m lattice_filtration_equations.equal_classification`.

The [eleventh collection](doc/unequal-family-classification.md) classifies
every positive binary K tensor A2, including unequal components, by
rotation-invariant planes and exact rank-two reduction. Run
`python -m lattice_filtration_equations.unequal_classification`.

The [twelfth collection](doc/a2-larger-blocks.md) certifies supplied A2 tensor
flags with genuine rank-four semistable quotient blocks, and derives exact
rank-six parameter regions and equality walls. Run
`python -m lattice_filtration_equations.a2_blocks`.

## Dependency security

See the [dependency vulnerability assessment](doc/vulnerability-assessment.md)
for the reviewed dependency inventory, known advisories, CI hash checks and
residual risks. [AGENTS.md](AGENTS.md) links the research and security guidance
for contributors and coding agents.

## Research directions

[Continuation prompt](doc/continuation-prompt.md): research checkpoint and next parametric lattice-family experiments.

See [the research design and executable examples](doc/structure-aware-symbolic-solver.md).
Version 0.2.0 adds graph-to-lattice embedding, exact rank-two filtration-guided
factorization candidates, and a direct neighborhood-intersection control.
All candidates preserve the original graph equation's semantics. Version 0.4.0 extends the bounded, proof-checked e-graph to the original C,
I, O, +, *, and - operators, with contextual equality, boundary-preserving
lattice proposals, congruence rebuilding, additive cost extraction, and
plain/intersection/lattice modes. See [equality saturation](doc/equality-saturation.md)
for worked examples, invariants, and limits. Higher-order lattice search,
complete e-matching and performance comparisons remain future work.
This prototype does not claim a speedup.

## Lean formalization

See [lean/README.md](lean/README.md) for the upstream Set/product identity,
the graph-algebra model (including I/O dispatch and boundary repair), and
exact rank-two lattice arithmetic. Run `lake build` from the root.
The Lean proofs also connect a computed rank-two lattice certificate to a
contextually equivalent category expression with delta-boundary repair;
see [certified transformation](doc/certified-transformation.md). They are
mathematical models and do not certify the full Python implementation.

## References

- [Anthropic, Galactic quasi-polynomial quantum algorithms for integral and module lattices (2026), formalization and paper collection](https://github.com/anthropics/formal-math/tree/main/lattices).
- [Subspace Flatness Conjecture, canonical filtration discussion](https://epubs.siam.org/doi/full/10.1137/25M1795546).
- [python-category-equations upstream documentation](https://github.com/kummahiih/python-category-equations/blob/master/README.md).

No license has been selected for this new project; the upstream library retains its own MIT license.

## Category-equations-first research

[XIII: collective incidence relations and checked quotient derivations](doc/graph-relations.md)
starts from real category terms and compares geometry with direct column grouping.
Run `python -m lattice_filtration_equations.graph_relations` for the experiment.

[XIV: deduction of missing category equations](doc/graph-completion.md)
uses exact Gram kernel constraints and integer relations to reconstruct unknown
binary neighborhoods, distinguishing completion from equivalence rewriting.
Run `python -m lattice_filtration_equations.graph_completion`.

[XV: compositional deduction examples](doc/compositional-deduction.md)
constructs a full adder, balanced chains, cyclic and residual deductions
with replayable proofs and simultaneous controls. Run
`python -m lattice_filtration_equations.deduction_examples`.

[XVI: automatic premise discovery](doc/kernel-deduction.md)
uses a bounded sparse search in a supplied Gram kernel to discover
compositional category-equation deductions, with a redundant-pool
scheduling control. Run
`python -m lattice_filtration_equations.kernel_examples`.
