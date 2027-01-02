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

- **CertifiedTransformation.lean** connects a finite pair of actual graph
  neighborhoods to their computed Gram matrix, exact destabilizing gate,
  and a real C,+,* expression with delta-boundary repair using O and -.
  Its main theorem `guidedCandidate_sound` proves that every returned
  proposal has a valid arithmetic certificate and is contextually equal
  to the original ordinary term, given the original's edge decomposition.
  It proves the relation-to-expression bridge, delta repair equivalence
  and an example with terminated sources. A contrasting pair is rejected.

- **TransformationAlgebra.lean** proves function composition association,
  inverse cancellation under the inverse premise, contravariant dual
  composition, distributivity and dual sums under additivity premises,
  bilinear three-component metric expansion and coordinate quotient
  composition. It does not formalize integral matrices, Euclidean
  quotient metrics or the Python transformation e-graph.

- **ParametricFiltration.lean** proves the denominator-cleared mixed
  threshold, equality wall, positivity and three-component coordinate
  cancellation, the A2 rotation relation, swap splitting and the three-norm minimum
  bound and denominator-cleared binary-tail Schur cancellation over integers.
  These are arithmetic identities, not a
  formal proof of the Euclidean extension theorem or the symbolic
  checker or the real invariant-subspace exclusion in the equal-family proof.

## DSP I — Sampled filters

[SampledFilter.lean](LatticeFiltration/SampledFilter.lean) works in
integer coordinates. Lists run newest first. The denominator is
nonzero and coprimality is supplied by a Bézout identity.

- `image_iff` identifies the bidiagonal image with a prescribed last
  coordinate by one equation for the cleared numerator. `terminal_iff`
  cancels the input gain and proves equivalence to integral image
  coordinates of the entire record.
- `port_energy` proves the weighted identity from the two cleared
  section equations. `integral_ports_iff` parameterizes all four
  integer port values and exchanges the two basis coefficients.
  `port_gap` factors the binary determinant gap.

[DSP I](../doc/sampled-filter.md) uses positive reduced poles below
one for the physical model and positive metric. The ODE solution,
cyclic quotient, duality, triangular minimizers, shortest-vector
argument, sign test and varying-pole index law are written arguments.
The kernel replay checks the Lean statements independently of the
[Python tests](../tests/test_sampled_filter.py).

## DSP II — Filter equations

[DSP II](../doc/filter-equations.md) uses three new modules. The
upstream Set identity, the fixed-connector graph model and the
clocked rational interpretation have different scopes.

- [FilterWiring](LatticeFiltration/FilterWiring.lean) checks a shared
  destination factorization in GraphAlgebra, both exposed interfaces,
  the five actual edges and the sum of incoming signals. `eliminate`
  and `solve` characterize the output of this specific zero-initialized
  wiring, including existence of all internal signals.
- [FilterEquations](LatticeFiltration/FilterEquations.lean) proves
  existence, uniqueness and finite-prefix agreement for guarded maps
  on streams over any type with a supplied seed. Over the rationals
  it proves scaled delay nilpotence on a prefix, the two inverse laws,
  finite unfolding and shift commutation. `Commutes.word` transports
  outputs and final states for arbitrary deterministic machines.
  `observable_iff` compares the two post-update cascade orders on all
  words. `square_exists_iff`, `swap_iff` and `swap_unique` separate
  existence, the scalar test and uniqueness even among functions,
  with the latter requiring the second pole nonzero and the first
  different from one. `grid_domain` and `grid_range` use explicit
  Bézout data. `braid_guards` distinguishes two routes despite equal
  composites. `cascade_terminal_iff` reuses DSP I twice, reversing
  newest-first input to run the chronological machine. The pivot
  lemmas require supplied generators. Shift stability of images and
  admissible inputs uses the stated commutation hypotheses.
- [FilterSynthesis](LatticeFiltration/FilterSynthesis.lean) proves
  closure and recovery for shifted tests. `lift_generators` proves
  that generation modulo a nilpotent shift suffices under the
  displayed closure hypotheses.

The [inverse construction](../doc/delay-filtration.md), character
duality, index and Smith counts, canonical tail theorem, section-order
criteria, multistage reflection arguments and continuous sampling
remain written mathematics. These modules do not verify Python, the
search engine, general circuit compilation or numeric hardware.

```bash
lake build
lake env leanchecker -v LatticeFiltration.FilterEquations LatticeFiltration.FilterWiring LatticeFiltration.FilterSynthesis
```

## DSP III — One category equation for every record length

[StreamEquations](LatticeFiltration/StreamEquations.lean) pairs
chronological integer words with rational terminal rows. Two rows
represent the same character when their readings differ by an integer
on every such word. The input to `Tower` is a triangular description
of the family. The empty word passes. At length n+1 the first
coordinate must be a multiple of a supplied positive pivot. Subtract
that multiple of the supplied column and test the tail at length n.

- `adjoint` proves the pairing identity for the two shifts.
  `Tower.separate` proves the double annihilator test.
  `Tower.surjective` extends a character by cancelling its reading
  on the first column. `Tower.adj_image` identifies the shifted
  annihilator with the previous one padded by zero.
- `Tower.stable_iff_prefix` equates delay stability and prefix
  closure. `Tower.finite_iff` characterizes finite bank existence
  at a given length. `Tower.bank_iff` tests whether the terminal
  rows separate the words whose delays pass, modulo accepted words.
  `Tower.lift_generators` proves sufficiency of generators modulo
  the adjoint image. `Tower.generators_previous` transfers that
  hypothesis to the preceding length.
- `Tower.represent`, `Tower.reps_ann` and `Tower.reps_unique` give
  finite lists with one representative value per character.
  `Tower.uniform` proves that exact banks of a fixed finite width
  at every horizon exist precisely when one tuple of rational tap
  streams of that width works at all horizons. Its finite branching
  argument uses classical choice and gives no recurrence bound.

[StreamDenominator](LatticeFiltration/StreamDenominator.lean) works
on integer streams. Given translation invariance by multiples of a
supplied stream, prefix restriction, leading-zero equivalence, the
empty case and a first-coordinate divisibility bound at one length,
`Witness.recur` peels a coefficient, `determine` reduces all lengths
to one finite test, and `infinite_iff` removes the finite boundary
test. It does not construct the witness or prove polynomiality.

[DSP III](../doc/stream-equations.md) supplies the written bridges
from full lattices to triangular data, from separation to generator
counts via finite duality, and from recurrences to finite circuits.
These Lean results do not verify Python, Smith reduction, the index
formulas or the canonical filtration.

```bash
lake build
lake env leanchecker -v LatticeFiltration.StreamEquations LatticeFiltration.StreamDenominator
```

## DSP IV — Arithmetic rewrites

[ArithmeticRewrites.lean](LatticeFiltration/ArithmeticRewrites.lean)
formalizes predicates in a common state chart: `pull_assoc`,
`pull_id_left`, `pull_id_right`, `reverse_domain` and
`inverse_graph` give the compositional guard laws; `domain_append`,
`domain_mono` and `dominance` give conjunction and pruning.
`suffix_swap` checks the coefficientwise swap identity given the
ratio equation, and `local_swap` preserves an acceptance predicate
given ring closure. `Route.start`, `cut` and `obstruction` prove
soundness of a separating component for an induced graph.

The [DSP IV chapter](../doc/arithmetic-rewrites.md) proves the chart
invertibility, finite-index category laws, valuation sort, localization
and join theorem, shortest-distance certificate and antichain
termination by written arguments. The Lean model does not formalize
HNF, the full polynomial chart, prime-local valuation sorting or
Python. [Independent tests](../tests/test_arithmetic_rewrites.py)
check actual circuit histories, graph certificates and domain bases.

```bash
lake build
lake env leanchecker -v LatticeFiltration.ArithmeticRewrites
```

## DSP V — Multiple inputs

[The chapter](../doc/block-inverse.md) uses four standard-library
modules. All four are built and replayed in CI.

- [BlockEquations](LatticeFiltration/BlockEquations.lean) uses finite
  rational matrices. It proves additivity, unique trajectories,
  restart of state and output, and convolution formulas for arbitrary
  initial state.
- [BlockCharacters](LatticeFiltration/BlockCharacters.lean) checks block
  delay, nilpotence, the terminal polar test and an inclusion criterion
  at a stable first image. `correct_lifts` and `uniform_classes` build
  coherent character tuples given commuting surjections and the
  finite quotient lifting step.
- [BlockInverse](LatticeFiltration/BlockInverse.lean) proves persistence
  of equality of consecutive reachable sets. `queue_bound` proves
  stabilization given a bounded natural height that grows at every
  strict step. The finite queue model is derived in the chapter.
  `Relation.splice`
  constructs a return path with unchanged first input under a
  plateau and difference closure. `Tower.extend` and `Tower.lift`
  give coherent lifts under head stabilization. For an accepted
  action on constant blocks with injective constant map spanning
  the required heads, `Witness.recur`, `determine`, `Witness.range`
  and `Witness.unique` give peeling, finite determination and unique
  convolution coordinates. Interpreting this as a module basis also
  uses linearity of the action.
- [AdditiveRewrites](LatticeFiltration/AdditiveRewrites.lean) proves
  endpoint soundness, containment in closed tables, the span test
  given an annihilating product, lifting by integral recombination,
  binary superposition and the parity example including failure of
  a clock-compatible split.

Finite duality, the Noetherian and polynomial arguments, matrix
normal forms, realization costs, denominator and localization results,
canonical geometry and search termination remain written mathematics.
These proofs do not certify the graph compiler or Python algorithms.
See [runnable modules and independent tests](../doc/examples/sampled-systems.md).

```bash
lake build
lake env leanchecker -v LatticeFiltration.BlockEquations LatticeFiltration.BlockCharacters LatticeFiltration.BlockInverse LatticeFiltration.AdditiveRewrites
```

## Divisibility walk paper

The [minimization follow-up](../doc/divisibility-minimum.md) has its own
[DivisibilityMinimum.lean](LatticeFiltration/DivisibilityMinimum.lean).
It models positive expressions in the existing GraphAlgebra semantics.
The one-way lower bound and leaf characterization apply at general
cutoffs. For twelve labels it proves a lower bound of ten connections,
the explicit matching expression's ordinary arcs and both exposed port
sets. The weighted cost certificate is checked separately in Python.

[DivisibilityFinite.lean](LatticeFiltration/DivisibilityFinite.lean)
proves Theorem 1A for every finite cutoff of at least two. It derives
the degree and arc-pair formulas from adjacency, bounds the total
absolute discrepancy, then bounds every event after clearing the
normalizing denominators. It also recovers the selected weight by
degree blocks. See the [claim map](../paper/divisibility-walk/CLAIM_MAP.md)
for declarations, hypotheses, scope and kernel replay commands.

[LatticeFiltration/DivisibilityWalk.lean](LatticeFiltration/DivisibilityWalk.lean)
is imported by the lattice filtration target. It proves reversal of
divisibility by principal filters, the intersection rule, the two star
orientations, a power recurrence, the cleared degree-square expansion,
the covariance identity for a mixture of two products, the sign of a
local difference and the two parity identities at vertex 2. It also
checks the algebra that recovers a remainder by canceling the common
normalization term in two coordinates of the limiting profile.

The [paper](../paper/divisibility-walk/README.md) gives the analytic
estimates and the connection with Euclidean lattices. The file assumes
the degree relation in the expansion lemma. It does not formalize
asymptotics, the general canonical filtration theorem or Python execution.

## Scope

The predicate model generalizes finite sets, but does not formalize Python
runtime objects, arbitrary category-valued atoms, callback execution, or
the exact implementation of the e-graph. The literal kind models the
upstream dispatch and the term equality model retains it. Boundary repair now has both a full specification and a proved equivalent
delta-set version. The latter always includes the empty boundary terms;
Python skips empty ones and omits empty residual stars for compactness.
The bridge proves the two-row factorization plus unchanged connections
under an explicit edge-decomposition premise. It is not a theorem that
every lattice relation yields a graph rewrite.

The lattice arithmetic proves the stated certificate, not general
canonical filtration, shortest-vector optimality, or Gauss reduction.
The gate tests a destabilizing primitive difference line; it does not
prove it is the shortest line selected by Gauss reduction. A full proof
of the rank-two canonical filtration algorithm, correspondence with all
Python control-flow choices, and e-graph extraction remain future work.
There are no admitted theorems (sorry) in these files.

The XIII `balanced_four_signatures` lemma exhausts the Boolean incidence
patterns under the balanced-count premise. Existing `repair_recovers` supplies
boundary recovery once edge equivalence is proved; no Python correspondence
or general shortest-vector theorem is claimed.

`four_grouped_context` in CertifiedTransformation states the graph rewrite
with arbitrary residual edges and repaired interfaces under the explicit
balanced-column premise. It does not formalize the Python norm search.

XIV adds `missing_bit_necessary`, `missing_bit_sufficient`, `missing_bit_unique`,
`inferred_star_edges` and `inferred_completion_context`: the Boolean deduction
and category-algebra completion with an explicit edge premise and repaired ports.
The Python integer-pattern enumeration and Gram nullspace computation are not
formalized in Lean.

`carry_bits_necessary` and `carry_bits_sufficient` prove the finite
weighted binary relation a+b=d+2e exactly determines the exclusive bit
and intersection bit. The general known-span rank criterion is justified
in XIV and checked in Python, not formalized here.

XV adds `composed_adder`, `cycle_elimination`, `repaired_append_edges`
and `composed_repaired_append`: finite binary deduction, integer linear
combinations and composition of repaired category graph additions. The
Python scheduling, row reduction and metric block verification are not
formalized in Lean.

XVI adds `recover_carry_union`, `recover_total_relation` and
`divided_zero_relation`: the integer arithmetic behind replacing the
raw full-adder relation system with its sparse alternative. Matrix
kernel computation, rank selection and Python scheduling remain outside
this Lean slice.

XVII adds `weighted_pair_unique`: nonzero distinct signed weights that
are not negatives of one another yield injective two-bit sums. It does
not prove the greedy scheduler optimal or formalize Python costs.

XVIII adds signed binary difference necessity and sufficiency, its
frozen-edge and repaired contextual graph theorems under explicit premises,
and complement and residual-update bit lemmas. The bounded mask formula
search and cost selection are not formalized in Lean.

XIX adds observed split bit implications, two-bit cardinality saturation,
the two-column masked split reconstruction and a region-restricted
signed-difference frozen-edge identity. The previous repaired append
and contextual recovery lemmas remain separate. General finite row
cardinality reasoning and the Python scheduler are not formalized.

XX adds two-column overlap-bound saturation, Boolean product-one and
known-positive product-zero implications, a weighted carry implication
using a retained product fact, and frozen-edge equivalence for
re-rooted category intersection. General finite-sum saturation is
argued in the documentation, not formalized; neither the product
scheduler nor its Python implementation is a Lean theorem.

XXI adds two weighted product exclusions, a positive suffix implication
and frozen-edge equivalence for a projected-region difference.
The finite projection soundness argument is in the documentation;
no Lean correspondence theorem for the enumerator or scheduler is claimed.

XXII extends GraphAlgebra with balanced ordinary multiplication laws,
componentwise refinement and universal meet/join, boundary clique
identities and necessity, matched edge union and an unrestricted
associativity counterexample. These prove the key graph-model laws
used by the categorical interpretation. The category constructions
and relabeling Gram functor are proved mathematically in the docs and
checked in Python, not instantiated as Mathlib categories; full
Python correspondence remains outside Lean scope.

XXIII proves the ordinary graph idempotent criterion, idempotence of
squares, the nonpassing Karoubi hom characterization, and pointwise
union splitting and product-mediator laws. The categorical equivalence,
full isomorphism classification and cardinality obstruction are proved
in the documentation and exercised by Python, not complete Lean category
instances or a Python correspondence theorem.

XXIV defines typed KObj/KHom structures for balanced graph idempotents
and fixed-point morphisms, proving identity and associativity laws,
composition-ideal flag laws and full-boundary edge-union laws from
Graph.mul. These are intrinsic category laws in the existing model,
not Mathlib instances. The reflection/coreflection hom bijections and
factorization criterion are proved in the docs and checked in Python;
full Python correspondence remains open.

XXV adds typed hom joins and their two composition-distribution laws,
a pointwise implication closure lemma, and the typed Option extension
with separate zero, identity, associativity, zero absorption and binary
join-distribution laws. The full finite ideal representation, meet
closure and universal properties are mathematical proofs in the docs;
no full Sup category instance or Python correspondence is claimed.

XXVI formalizes the two raw graph cap equivalences directly from Graph.mul,
including the identity-port conditions, the typed inequality equivalences,
and the conditional typed residual exactness criterion via monotonicity.
The ordinary typed cap-closure proof, formal-zero residual extension,
exact cover clauses and principal calculus are argued in the documentation
and checked in Python; no full Lean quantaloid or Python correspondence
is claimed.

XXVII defines the lifted hom order, proves composition monotonicity and
join comparison, the typed two-variable interval projection criterion,
coordinate maximality and the four-generator-product conflict law.
The arbitrary finite-system increasing-sweep theorem and general cover
compiler are mathematical arguments in the documentation, not full Lean
formalizations or Python correspondence results.

XXVIII proves the graph square inequality equivalence, typed square
idempotence and the interval implication for typed square roots, plus
the repeated-variable four-product law in the lifted hom. The explicit
least-root formula and finite Boolean reduction are proved in the
chapter and checked in Python, not claimed as a Lean correspondence.

XXIX adds the four-rectangle square-join edge law and a pointwise
complement-rectangle nucleus criterion for balanced ordinary products.
The greatest-domain theorem and quotient construction are proved in the
chapter, not a fully mechanized quantale instance or Python correspondence.

XXX adds SlopeProof.lean: integer score closure, greatest optimizer, threshold rank-gap contradiction, split bound, cut uniqueness and the original graph rectangle/residual law. The real degree inequality, existence of extrema, quotient geometry and complete Anthropic theorem are not formalized here.

XXXI adds two conditional integer degree ledgers in SlopeProof.lean for Lemma 10.10(a,b). The quotient factorization, norm bound, real degree additivity, finite index and ideal norm are not Lean conclusions here. The exact Euclidean rank-two checks run in Python; the source's metric Lean proofs are referenced, not duplicated.

XXXII adds conditional integer Lean ledgers for the rank-two Schur determinant equation and for Images followed by Index. The pseudo-basis, positive-semidefinite norm certificate, ideal norm and real-log arguments are mathematical proofs in the chapter with exact Euclidean checks in Python, not locally formalized number-field geometry.

XXXIII adds pointwise antitonicity of annihilators and the sign reversal of attained integer extrema. The double annihilator identity, number-field metric duality and the canonical dual filtration are source-grounded arguments in the documentation, not full local Lean theorems. Exact Python tests compare the projected Gram matrices and dual typed paths.

XXXIV adds cleared integer identities for the exterior slope coefficient and composition of supplied rank-scaled losses. These arithmetic lemmas assume the multiplicity or place log data; local Lean does not prove Kronecker or compound determinants, number-field scaling, or correspondence to the exact Python checker.

XXXV adds an injective Fin encoding of integer coordinates in supplied bounded intervals. The metric coordinate bound, exterior sublattice reconstruction, Grayson's finite-fiber argument, and the original Lean reduced-basis proof are not reproduced in local Lean. The chapter distinguishes the two Euclidean finiteness arguments and runs an exact rank-four graph and Gram example.

XXXVI adds two conditional integer ledgers for a strict polygon corner and exclusion of a distinct same-rank candidate. The least concave majorant, rank modularity, degree bounds and existence of a canonical term remain mathematical hypotheses or upstream results, not local Lean facts.

XXXVII proves only integer error-transfer and doubled midpoint ledgers. The existence and leastness of the finite candidate polygon, geometric attainment by a saturated candidate, and recovery of actual canonical stages are proved in the written argument or upstream Lean, not in this local abstraction.

XXXVIII adds a weak-cutoff tightness ledger under supplied integer inequalities, complementing the existing strict vanishing contradiction. Neither proves the metric comparison for a map, existence of slopes, or a full Hermitian lattice vanishing theorem locally.

XXXIX checks the maximal-rank score tie rule and the signed quotient score identity after rank and degree additivity have been supplied. It does not formalize score attainment, projection norms, or existence and uniqueness of a saturated threshold cut.

XL proves uniqueness of descent across an assumed surjection and combines the earlier slope contradiction with surjectivity to conclude a target is trivial. The local proof also verifies the section-based factor equation from fibre constancy and transfers surjectivity to that factor. The existence of the lattice factor, norm and slope inputs, and the general chain inequalities are not formalized locally.

The polygon proof composes the strict vertical-error bound
with the supplied competitor ledger. It does not derive existence of
an attaining candidate or verify the lattice geometry.

XLI adds the integer closed/strict dual endpoint swap and a supporting-score increment lemma. These do not build a Hermitian canonical chain, identify actual saturated submodules, or prove the polygon isometries.

XLII proves invariance from two-sided preservation by inverse maps and bounds the length of any strictly increasing chain of supplied module ranks. The field action, the rank conversion and the canonical Euclidean/module bridge are not locally formalized.

XLIII checks cancellation in an integer top-line log ledger and order preservation under a common slope offset. It does not construct Hermitian lattices, Archimedean places, ideal norms, or the Euclidean covolume formula.

XLIV derives a short-support exclusion in integer units from supplied component bounds. It does not derive the Euclidean metric bound, build the filtration or represent the extended determinant conventions locally.

XLV checks a rank-threshold order squeeze from supplied cutoff implications. The infinite Gaussian mass, Poisson identity, Minkowski theorem and full geometric comparisons are not proved locally.

XLVI derives strict and equality comparisons from supplied weak order-reflection equivalences. The real power, bit-complexity, module-field and metric arguments remain written or upstream results.

XLVII checks the additive coset mass bounds in common integer units once
the nonconstant Fourier remainder has been bounded. No Gaussian sum,
Fourier identity or real monotonicity is asserted by local Lean.

XLVIII composes an ordered threshold change with an antitone tail
functional and an existing upper bound in integer units. No real
probability law or Gaussian concentration theorem is proved locally.

XLIX proves the linear mass self-bound in common integer units once
the origin budget and a remainder at most half the nonzero mass
have been separated. The analytic tail and geometric hypotheses
are not asserted by local Lean.

L composes paired, pointwise ordered integer weights into a finite
sum comparison. This models only the majorant step, not the
real Gaussian weights, the metric deformation or convergence.

LI checks only the integral rank equality under halving an even ring
degree and doubling the module rank. The cyclotomic field action,
saturation and metric quotient are not formalized by that equality.

LII reuses the finite paired majorant to bound a sum of supplied
integer-scaled eigenvalues by one uniform cap per entry; it does not
formalize the dual metric or find eigenvalues.

LIII makes the finite paired comparison strict when one supplied
weight is strictly larger. This is not a termwise comparison of
centered and shifted Gaussian laws or a convergence proof.

LIV combines minimality and a positive pairing contradiction
in integer-scaled units. Neither the discrete real lattice
ball nor the metric triangle inequality is formalized here.

LV proves abstract commutation from three square identities
using explicitly supplied associativity and unit laws. It
does not formalize projection membership, the lattice
isometry group, or the Boolean algebra construction.

LVI composes sign reversal with weak order reflection to
recover a strict comparison and equality in an integer
ledger. It does not construct the trace form or formalize
the degree expression and its exponential encoding.

LVII bounds a finite integer ledger with given weights one
or two by twice its unweighted total. It does not construct
the normalized trace basis or bound eigenvalues formally.

LVIII composes supplied symmetric intervals for signed
summands. The Cramer determinant estimates and the lattice
quotient are not formalized by this arithmetic lemma.

LIX composes the LVIII finite signed interval lemma with
a strict total budget. It does not construct cyclotomic
coordinates or derive trace or place norms.

LX proves that evaluation at two preserves the initial
pair of consecutive integer recurrence values. It does not
formalize the polynomial, the norm, or the prime ideal.

LXI checks that masking supplied zero contributions leaves
a finite integer sum unchanged. Real place measures,
covolume and logarithmic inequalities remain external.

LXII checks the mixed-pairing cancellation for distinct
supplied integer eigenvalues. The real eigenspaces,
field-valued metric and canonical filtration remain external.

LXIII combines the supplied Images, Index and Duality bounds in integer-scaled slope units. The relative spectrum and the lattice map to the dual are external.

LXIV checks a telescoping adjacent-difference sum for supplied row lengths. It does not formalize flag tensors or saturated Weyl submodules.

The foundation lemma composes the prior Images–Index theorem with source and target extrema in a common integer scale. Lattice metrics and logarithmic norm estimates are supplied hypotheses.

The Euclidean determinant bridge records the matched finite-index
cancellation when both genuine quotients have already been compared.
It does not prove that the nonsaturated intersection is primitive or
construct any quotient metric.

The threshold residual cone theorem uses only transitivity and a
common witness admitted to the high and low families. It does not
identify the two metric families with their order residuals. The
separate exact Euclidean controls exhibit both strict inclusions.

LXV composes the prior Images–Index integer ledger with supplied
degree Additivity. It does not derive the module rank correction,
the metric contraction, or the image index in Lean.

LXVI composes the prior integral-line image and dual degree comparison
with the supplied flag-line degree identity. It does not construct
metric flag lines or establish the uniform bound on real unit flags.

LXVII checks that a sum of supplied nonnegative column deficits can
vanish only when each deficit is zero. It does not prove the weight
space description, irreducibility, or metric transport.

LXVIII checks the symmetric/alternating energy identity in a
two-slot integer model and the integral symmetric coefficient on
the alternating kernel. It does not construct the general weak
Weyl filtration or prove the imported representation theory.

LXIX checks one triangular membership step for a shared principal
integer ideal. It does not prove the Weyl basis, Pieri norm or
general membership in a fractional ideal.

LXX checks cancellation of a scalar correction on the kernel of a
later row, not Gram–Schmidt or the representation-theory inputs.

LXXI checks the sign parity of a size-two determinant under exchange
of the chart points, not the invariant-theory classification.

LXXII checks one cross-multiplied hook-content inequality for integers,
not the chart isometry, singular values or general dimension formula.

LXXIII checks exchange and doubling of an integer retraction slice,
not the convex compact-group quadrature or a module splitting.

LXXIV checks cancellation of all later scalar detections in a four-row
control, not a general decomposition or equivariant isotypic selection.

LXXV checks equality from a nonpositive integer coordinate square,
not existence or global uniqueness of the optimum weighted flag.

LXXVI checks one opposite-exponent sign implication. It does not
produce invariants or prove isotypic occurrence.

LXXVII checks positivity of a weighted sum of supplied integer squares
in the hexagonal control; it does not prove the slope or transference theorem.

[FactoredLattice.lean](FactoredLattice.lean) checks dot-product vanishing
for disjoint features, the signed-cancellation control, and the cleared
local quotient correction. It does not formalize the
geometric quotient metric or a general lattice decomposition.

[OptimizedLattice.lean](OptimizedLattice.lean) checks cleared
correction signs, cancellation and bridge pivot positivity. No claim is made that it proves the geometric quotient argument.

[SymbolicGroupLattice.lean](SymbolicGroupLattice.lean) is the LXXXI
finite integer-list proof of Cartesian pair-feature bilinear aggregation.
It does not prove spectral determinants, real orthogonal projections,
integral saturation or the cut-minimum theorem; those are mathematical
arguments in the chapter, not Lean claims.

The complementary LXXXI Lean identities `constant_det`, `cut_chord` and
`cut_chord_nonnegative` establish the integer constant-value determinant
factorization and the denominator-cleared quadratic chord identity and
nonnegativity. The real spectral decomposition, primitive quotient,
level-set and endpoint reduction, rational specialization and Python
execution are still outside this formalization.

## LXXXII: signed levels and symbolic cuts

`SymbolicGroupLattice.lean` now proves `square_ge_self`,
`equal_sign_levels`, `opposite_sign_levels`, `signed_block_energy`,
`rowProducts_factor`, `crossProducts_factor`, `quotient_capacity` and
`projection_shift`. These are integer magnitude-level inequalities,
Cartesian block aggregation, the anchor sum specialization and
size-product identity, and denominator-cleared cut capacity and
kernel-line shift identities. The proofs use no admitted theorems.
The sign-case count interpretation, full finite-level theorem,
triangle rounding, global cut algorithm, multiple-component integral
projection geometry and Python execution are not Lean formalizations.
See [LXXXII](../doc/symbolic-cuts.md) for those mathematical arguments
and independent Python regression checks.

## CXXIX–CXXX: guarded transformation calculus

[GuardedTransformation.lean](GuardedTransformation.lean) extends the
typed function model with proof-carrying parallel maps and sufficient
agreement predicates. Kernel-chart coverage is a supplied hypothesis,
not a proof of rational matrix rank or integral saturation.

- `kernel_iff`, `ofKernel` and `factor_agreement` establish whole-kernel
  agreement from the explicit chart or neutral correction premises.
- `compose`, `pullback_guard` and `restricted_equality` establish the
  typed guard transport and explicitly restricted equality used in
  [CXXIX](../doc/ordered-kernel.md) and [CXXX](../doc/guarded-composition.md).
- `Chain.compile`, `compile_snoc_guard` and
  `chain_restricted_equality` extend the calculus to arbitrary finite
  chains with possibly different intermediate types. The recursive
  guard uses the replacement prefix.
- `restricted_image` and `further_restriction` isolate the integrality
  witness and further restriction steps under their explicit premises.
- The integer axis, shear and swap controls include a stale-guard
  counterexample and a chain with a different output type.

These are mathematical models, not proofs of the Python matrix checker,
canonical-filtration solver, graph contextual rewrite engine, or
arithmetic index calculations. During the paired implementation audit,
exact coefficient validation was tightened on directly constructed
ordered-kernel and composed certificates: floating-point, Boolean,
mutable and one-shot reference matrices cannot pass certificate replay
through permissive Python numerical equality. Public factories still
normalize valid exact matrix inputs. No Mathlib or toolchain change.

## CXXXI: guarded tensor and exterior transport

[GuardedTransport.lean](GuardedTransport.lean) extends the guarded
function model with product maps, all-detector transport, pure-generator
congruence, finite integer linear-combination evaluation, tuple
congruence and a concrete signed-area specialization. The supplied
lift-law theorem explicitly assumes the lifted composition identities:
it does not prove a general tensor quotient, Kronecker mixed-product
identity, compound-matrix functoriality or Cauchy–Binet.

The dependent finite-family theorem `later_pair_iff` proves that all
later lexicographic pairs detect every later outer block and all later
inner components in the selected block, given joint zero detection and
zero preservation. The two-coordinate omitted-row counterexample
shows why a single inner row cannot replace joint detection.

The paired Python audit hardens replay of stored rational reference
matrices, requires the normalized guarded-composition certificate,
and rejects empty initial outer matrices in the lexicographic
control before indexing. These tests are separate from the Lean
mathematical model. No canonicality, geometric isometry, representation
theorem or Python execution correspondence is asserted.

## CXXXIII: orthogonal component and ordered correction calculus

[OrthogonalComponents.lean](OrthogonalComponents.lean) models normalized
component sections (scaled adjoint inclusions) with explicit own-component
and cross-component equations. It proves injectivity of each section,
projector idempotence, cross-projector vanishing, and inclusion of the
selected section in its ordered kernel. The supplied-prefix theorem
identifies the image from landing and fixed-point premises; no general
projector-sum theorem is asserted.

Finite integer-cleared coordinate sums give triangular correction
cancellation on the full ordered kernel. Under a supplied nonnegative
normalized energy ledger, the scaled component bound and section
attainment follow; equality on the guard transfers that bound to the
replacement. The actual rational Gram adjoints, metric decomposition,
resolution of identity, real operator norms and Python checker are
not formalized by these statements.

The paired Python audit requires immutable exact component reference
and correction matrices and validates the stored adjoint, scale,
projector and prefix witnesses before replay equality. Regressions
exercise nonexact numeric values and nonreplayable inputs.

## CXXXIV–CXXXV: norm-volume and arithmetic restriction ledgers

[ArithmeticGuards.lean](ArithmeticGuards.lean) proves finite natural
product monotonicity, index-budget comparison and the cross-multiplied
polygon rejection implication in common nonnegative cleared units.
The actual relative metric eigenvalues, Smith-index determinant
identity, canonical polygon lower bound and rational clearing are
explicit external hypotheses.

The compatibility model proves pulled-back membership, whole
intersection equivalence from supplied landing/coverage premises,
injection of supplied quotient representatives under equality
reflection, index-product telescoping, squared index composition and
guarded equality after further restriction. It does not construct HNF,
prove finite quotient order divisibility, compute valuations or prove
the Python implementation correct.

The paired Python audit checks exact types on slope/polygon and
injection-volume witnesses and replays nested arithmetic stage
conditions, product-formula ledgers and local corrections. The
local correction verifier rejects nonexact or mutable stored
matrix witnesses; its public factory still normalizes valid inputs.

## CVIII and CXXXVI: certified shortest paths

[CertifiedShortestPath.lean](CertifiedShortestPath.lean) proves
heuristic consistency telescopes along arbitrary finite directed
walks with supplied ordered additive cost laws. Its settled-cut
theorem splits at each next vertex and uses the suffix bound on
an exit. A feasible goal witness then attains a lower bound for
every walk, including cyclic competitors. Forward closure proves
unreachability. These theorems do not depend on search or queue
order. A concrete integer cost instance and finite integer component
triangle ledger illustrate the heuristic implication.

The real Euclidean component triangle inequalities, canonical
stage decomposition, single-component edge length identity and
exact radical-sum order/comparator remain external. In particular
the integer example is not a common scaling of irrational lengths.
The Python certificates check the actual graph edges and exact
radical inequalities separately; no correspondence theorem or
A* execution proof is asserted. The paired Python audit rejects
mutable witness records and invalid comparison budgets even on
edgeless graphs.

## LXXV and CXXXII: fixed-basis convex least-norm certificates

[WeightedFlagCertificate.lean](WeightedFlagCertificate.lean) gives a
finite coordinate dot product, distributivity over sums and integer
scalar multiplication, weighted support combinations, and the
supporting-hyperplane inequality with an explicit positive convex
denominator. Actual coordinate membership of an arbitrary competitor
implies its norm dominates the candidate norm plus the squared
displacement. Nonnegative coordinate squares imply uniqueness on
the enumerated axes in the equality case. The candidate must itself
belong to the convex hull to conclude minimization. A zero-score
counterexample keeps the guard obligation separate.

The integer model permits a common rational clearing, whose
representation bridge is external. It does not construct an optimal
candidate or its membership witness, prove global optimality over
bases, tensor representation theory, real convex geometry, or
Python execution. The paired Python audit checks exact inputs to
the lower-level convex and common-basis APIs and immutable exact
stored guide/search data and nested ordered-kernel certificates.

## CXXIII–CXXVIII: finite concentration and stage-moment ledgers

[LatticeConcentration.lean](LatticeConcentration.lean) proves
dimension monotonicity of cleared central-box fractions, the
complement identity, positivity and both effective-rank bounds
for finite integer weight sequences. The upper bound follows from
an explicit pairwise squared-difference identity rather than an
assumed Cauchy–Schwarz inequality. Grouped sums preserve the first
and second weight moments, and a finite weighted event bound
isolates the arithmetic step of Chebyshev's inequality.

The positive rational scaling bridge, real cell volumes, integrals,
independence, Voronoi geometry, continuous probabilities, discrete
theta convolution completeness and AM–GM quantization optimality
are not proved by this module. The Python moment calculations
retain their independent integral and geometry tests. The stage
profile now has an explicit exact immutable replay method against
the supplied lattice, ready for later guided search. It does not
turn a moment share into a guard or equality certificate.

## CLXXXVII — Contact graphs and canonical filtrations

[ContactGraphs.lean](LatticeFiltration/ContactGraphs.lean) works over
integers with denominators cleared. Given the two-embedding bound for
each distinct pair, `interior_slack` and `graph_eq` preserve the entire
contact relation at any rational interior parameter. `same_contacts`
specializes to 0 and $4/3$.

The two inverse identities, `parity` and `metric_split` give the integral
coordinate splitting and scaled quadratic form on the special triple.
`line_obstruction`, `block_order` and `quotient_test` check the numerical
slope comparisons for the supplied determinants, ranks and invariant
candidates. [The chapter](../doc/contact-graphs.md) gives the symmetry
argument and applies the canonical filtration theorem. The Python
example checks the pair bounds, the difference lattices and the edge
counts separately. Lean does not enumerate the points or verify Python.

## CXXXVII: monotone canonical prefix selection

The added integer-cleared prefix lemma in [LatticeConcentration.lean](LatticeConcentration.lean) isolates strict growth of both moment numerators on adding a positive block. The finite first-feasible selection model establishes maximal score under supplied descending order and absence of feasible entries when the scan returns none. The geometric moment interpretation, sorting, certificate checks and Python correspondence are separate. No runtime bridge is introduced.

## CXXXVIII: nonnested coordinate-mask guard design

[LatticeConcentration.lean](LatticeConcentration.lean) models complementary integer coordinate masks, their kernel identity and additive splitting, and finite row agreement on a masked domain. An exact integer example reverses mean and variance numerator rankings at equal rank. The model does not construct canonical quotient blocks, certify the norm or index of a Python map, or formalize Python execution.

## CXXXIX: whole-block domains of composed guards

[LatticeConcentration.lean](LatticeConcentration.lean) adds `blockSafe`, `safe_blocks_sound` and `safe_blocks_maximal`: supplied integer-cleared detector rows annihilate every combination supported on safe blocks, and any whole-block selection passing all generator tests is contained in the safe set. This uses supplied block membership, not a proof of canonical filtration computation, unrestricted kernel maximality or Python correctness. Composition soundness uses the existing conditional model in GuardedTransformation.

## CXLII: full integral agreement kernels

[SaturatedAgreement.lean](SaturatedAgreement.lean) proves coverage and uniqueness for a supplied invertible coordinate chart with a complementary detector of trivial kernel. It also proves the torsion-free integer saturation implication and a concrete mixed-vector kernel. The matrix rank bridge, chart construction, metric pullback and Python execution remain external.

## CXLIII: intrinsic and inherited agreement flags

[SaturatedAgreement.lean](SaturatedAgreement.lean) adds `intersection_chart`, `nested_saturation` and `inherited_length_reversal`: intersection coverage in a supplied kernel chart, transitive saturation under supplied integer scaling and the concrete length comparison. Canonicality, quotient metrics, chart construction and Python execution remain external.

## CXLIV: exact short-span stages

[SaturatedAgreement.lean](SaturatedAgreement.lean) adds `annihilator_stage_agreement`, `destabilizing_excludes_tie` and `tilted_minima_not_degree_split`: equal supplied spans have identical annihilators; the rank-two strict destabilization threshold contradicts the supplied tied-minimum area bound; the concrete determinant comparison is exact. The greedy enumeration, double-annihilator linear algebra and Euclidean bridge remain outside the Lean model.

## CXLV: arithmetic intersections of agreement domains

[ArithmeticGuards.lean](ArithmeticGuards.lean) adds `congruence_lift_iff`, `congruence_slack_unique` and `parity_changes_split`: equivalence of integer divisibility and lifted homogeneous equations, unique slack for nonzero moduli, and the concrete squared-determinant inequality. Matrix kernel projection, HNF computation, finite quotient cardinality and Python execution remain external.

## CXLVI: inverse-design threshold

[ArithmeticGuards.lean](ArithmeticGuards.lean) adds `direction_index_lower_bound`, `strict_threshold_excludes_equality` and `square_diagonal_threshold`. These certify the integer-cleared necessary inequality for a primitive direction, strict equality boundary and concrete square example. The geometric slope characterization, HNF count, congruence construction and Python execution remain external.

## CXLVII: complete-flag greedy optimality

[ArithmeticGuards.lean](ArithmeticGuards.lean) adds `greedy_next_lower_bound` and `complete_flag_example`: the cleared integer comparison propagates the lower bound on a competing multiplier, given the next-step minimality premise. The general induction, HNF classification, geometric characterization and Python implementation are external.

## CXLVIII: partial-flag first multiplier

[ArithmeticGuards.lean](ArithmeticGuards.lean) adds `partial_flag_first_multiplier`, `partial_flag_index_improvement` and `partial_flag_volume_example`: the cleared strict slope threshold is preserved when the first multiplier is reduced to one, and any larger first multiplier strictly increases the index for a fixed positive plane index. The HNF geometry, semistability, counting and Python execution are external.

## CXLIX: mixed-block greedy optimality

[ArithmeticGuards.lean](ArithmeticGuards.lean) adds `block_greedy_lower_bound`, `block_residue_ledger` and `mixed_block_example`: a supplied admissible next index stays above the greedy minimum under the monotone integer-cleared slope comparison, and row residue powers multiply. The general induction, HNF geometry and counts, semistability, duality and Python execution remain external.

## CL: stability power comparisons

[ArithmeticGuards.lean](ArithmeticGuards.lean) adds `strict_stability_from_lower`, `exterior_threshold_exclusion` and `root_rank_four_margin`, checking cleared monotone powers, contradictions to a supplied necessary coordinate bound and the concrete A4 margin. The root-minor argument, compound metric and exterior kernel characterization, Gram bounds, complete enumeration and Python execution remain external.

## Global arithmetic flag optimization

The [revision 3 proof guide](../paper/arithmetic-control-v3/README.md) connects the earlier modules below to an executable search with one semistable seed per block. [FlagRealizations](FlagRealizations.lean) proves the minimum and multiplicity for the computed tuple. [AgreementLiftCount](AgreementLiftCount.lean) counts ambient subgroups by the actual intersection in adapted coordinates. The guide lists the geometric hypotheses, the closed cubic example and the kernel replay commands.

[ArithmeticFlagControl.lean](ArithmeticFlagControl.lean) adds bounded least-witness
existence, greedy continuation existence, componentwise domination, positive
product minimality and the equality characterization for arbitrary finite
lists of steps. The first-block and strict block-step constructors instantiate
the arithmetic model; admissibility need not be upward closed. The abstract
admissibility predicates, rational denominator clearing across block comparisons,
HNF classification, geometric realization and Python correspondence remain
external. The product equality theorem concerns index tuples, not unique
sublattices. A candidate-budget exception is not a mathematical infeasibility
certificate.

## Binary Gauss reduction arithmetic

[GaussReduction.lean](GaussReduction.lean) adds the shortest-vector bound in a
reduced binary Gram chart, the independent-line determinant exclusion, the
shear norm and determinant identities, the floor-remainder interval,
integral basis determinant preservation, strict score descent for swap and
shear steps and a length bound for nonnegative descending score runs.
The positive-definite chart invariant, Euclidean division correspondence,
full executable loop and its Python correspondence are not formalized by
these arithmetic lemmas. The general canonical filtration theorem is external.

## Planar Hermite classification and finite residue choices

[HermiteClassification.lean](HermiteClassification.lean) treats an additive
subgroup of the integral plane containing positive multiples of both coordinate
axes. It constructs its normalized upper triangular column Hermite chart by
least positive pivots and Euclidean remainder, proves uniqueness of the
normalized chart and existence and uniqueness of bounded coset labels.
For arbitrary finite diagonals, the independent bounded residue assignments
are enumerated without duplicates, with length equal to the product of
row-pivot powers. This gives the fixed-diagonal combinatorial multiplicity,
not yet a general-rank subgroup classification, determinant-index theorem,
Schur quotient metric proof, or correspondence with the SymPy implementation.

## General-rank recursive Hermite classification

[GeneralHermite.lean](GeneralHermite.lean) models integral vectors as nested
products, adjoining the last coordinate. For any additive subgroup with a
positive multiple of each vector in the subgroup, the classification constructs
its normalized triangular chart by induction and proves uniqueness of the
whole chart. Euclidean reduction yields bounded coset representatives;
the finite transversal is duplicate-free, covers every coset exactly once,
and has length equal to the product of the positive diagonal pivots.
The cross-block independent residue count is the leading block pivot product
raised to the number of later columns. The general matrix determinant bridge,
finite-index-to-positive-multiple implication, block Schur metric invariance,
and Python/SymPy execution are separate obligations.

## Hermite determinant and quotient metric bridge

[HermiteDeterminant.lean](HermiteDeterminant.lean) constructs the actual square
matrix of a recursive Hermite chart in reversed coordinate order and uses a
general Laplace expansion to prove that its determinant equals the pivot
product. The finite transversal then gives the determinant-index equality
for the represented chart. Determinant invariance under arbitrary integral
basis changes and the finite-index-to-positive-multiple implication remain
external.

[BlockQuotientMetric.lean](BlockQuotientMetric.lean) expands the integer Gram
pairing as finite double sums and proves uniqueness of a denominator-cleared
orthogonal residual under a supplied definite symmetric form. Prefix shifts
cancel; linear combinations and changes of clearing factor preserve residuals.
The resulting projected Gram entries are the diagonal-block congruence sums,
independently of cross-block lifts. Construction of rational residuals from
an inverse prefix Gram and the link to the Python projection implementation
are separate obligations.

## Block Hermite decomposition and finite multiplicities

[BlockHermiteCounting.lean](BlockHermiteCounting.lean) splits and joins actual
recursive Hermite charts across any cut. Normality separates into two normalized
diagonal charts and independent bounded prefix lifts of every subsequent column.
The maps are inverse and the pivot index is multiplicative. The fixed-block
fiber is enumerated without duplicates and has cardinality equal to the leading
pivot product to the power of the tail rank. Iterating over finite lists of
normalized diagonal charts with a fixed index for each block yields a complete,
duplicate-free enumeration of realizing charts, with the product of the block
candidate counts and cross-residue powers as its cardinality. The geometry
which selects the candidate lists, exhaustive traversal of admissible index
tuples, general matrix-to-chart correspondence and Python execution remain
separate obligations.

## Weighted ordered index enumeration

[WeightedIndexEnumeration.lean](WeightedIndexEnumeration.lean) enumerates all
positive ordered index tuples at an exact total product using a finite divisor
filter and supplied Boolean block guards and candidate counts. It proves
completeness, absence of duplicates, and equality of the weighted suffix
recurrence with the sum over actual enumerated tuples. A zero count is
equivalent to absence of feasible tuples in this model. Lower closure in the
preceding index gives the predicate correspondence to ArithmeticFlagControl,
and the count at the greedy minimum is precisely the multiplicity of the
unique minimum tuple. The first-block and integer-cleared strict adjacent
slope constructors satisfy lower closure. Runtime budgets, actual Python
divisor traversal, rational denominator clearing and semistability-derived
candidate counts are external to this reference recurrence.

## Stability coordinate bounds and root-minor support

[StabilityCoordinateBounds.lean](StabilityCoordinateBounds.lean) derives
Cauchy--Schwarz from positivity of an integer Gram pairing, then proves a
coordinate bound using a supplied cleared dual column and its diagonal
pairing identity. Raising powers gives the necessary exact coordinate
threshold, including ties. Certified floor-root endpoints bound every
candidate, and signed boxes are enumerated completely without duplicates
with the product of interval sizes as their cardinality. Filtering by a
supplied Boolean witness predicate is complete inside that box. Constructing
the dual columns from compound inverses, linking actual exterior witnesses
to the predicate, primitivity/decomposability, and Python execution remain
separate obligations.

[RootMinorSupport.lean](RootMinorSupport.lean) derives at least k+1 distinct
nonzero coordinates from a nonzero pivot minor and supplied signed
zero-sum row replacement identities, then bounds their sum of integral
squares. The determinant multilinearity/alternation derivation of the
replacement identities, existence of a nonzero pivot, Cauchy--Binet and
form-order determinant comparison remain external.

## Determinant linearity, alternation and grade-two exterior identities

[DeterminantLinearity.lean](DeterminantLinearity.lean) proves additivity,
scaling and finite row sums in an arbitrary row slot of the existing
Laplace determinant. The zero-sum embedded row replacement equation is
then derived conditional on the vanishing of the other pivot-row
replacement terms. [DeterminantAlternation.lean](DeterminantAlternation.lean)
proves signed adjacent row swaps and repeated-row vanishing using a
signed column-selection expansion, proves its equality to the actual
Laplace determinant on a concrete matrix of row functions, and proves
a uniform sign under row permutations. The complete root-minor argument
still needs the ambient-support and row-permutation correspondence and
a nonzero pivot existence theorem.

[BivectorIdentities.lean](BivectorIdentities.lean) proves Cauchy--Binet
for grade two in arbitrary finite ambient dimension, Lagrange's identity,
grade-two compound multiplicativity and the cleared compound inverse
identity under a supplied base inverse identity. It derives the Pluecker
relations for actual minors, denominator-cleared decomposition from the
Pluecker identities, and the grade-two exterior kernel/span equivalence.
A nonzero bivector has a nonzero exterior kernel exactly when it admits
a nonzero cleared decomposition. Primitive proportional coordinate
vectors agree up to sign under supplied Bezout witnesses in any grade.
The generic cleared inverse-column bound derives the dual evaluation and
diagonal equations directly from the column inverse identity. General-grade
Cauchy--Binet and compound inverses, construction of the inverse and
saturated exterior charts, conversion of gcd-one to Bezout certificates,
and the final stability classification and Python correspondence remain
separate obligations.

## CLIII — Theta shells on parity cosets

[ThetaCosets.lean](ThetaCosets.lean) proves coverage and uniqueness for the even/odd shell charts of the integer line. The box enumeration and arbitrary rational Gram matrices are verified separately in Python.

CLIV adds `ThetaCosets.binary_square` (the denominator-cleared binary Gram identity) and `ThetaCosets.fiber_shell_count` (finite summation with list multiplicity). The proof of the first obstructed coefficient is in [the mathematical chapter](../doc/theta-fibers.md).

## CLV — Weighted kernel scaling

[WeightedKernel.lean](WeightedKernel.lean) verifies extraction of two integer scales from a finite sum of paired products and cancellation of a common nonzero scale. Rational denominators, measured-set typing, and the Python kernel algorithms are separate from these two lemmas.

CLVI adds `ActionSpan.square_transport` and `ActionSpan.trivial_images` to WeightedKernel.lean. These Boolean identities verify the commuting square one group coordinate at a time. See [the chapter](../doc/action-spans.md) for the groupoid construction and counting proof.

## CLVII — Ternary Fourier arithmetic

[TernaryFourier.lean](TernaryFourier.lean) works in integer pairs for the basis $1,\omega$. It checks the three-term orthogonality identity, the norm multiplier 27, recovery after clearing nine, exact divisibility versus membership in the image, the opposite phase obstruction and the paired difference in Fourier inversion. [CLVII](../doc/ternary-fourier.md) derives the frame matching, trace sums and Smith factors separately. The Lean model covers neither these full arguments nor the Python implementation.

## CLVIII — Coordinate changes and simultaneous tests

[TernaryCharts.lean](TernaryCharts.lean) checks the recovery of three times a weight from signed sums, the four line tests modulo three, and the conversion from signed totals given the two counting identities. It also checks the final multiplicity arithmetic of the lower bound and the substitution of the two chain block sizes in the Fourier exponent. The [incidence proof, code identification, rank computation and integral lifts](../doc/ternary-charts.md) are separate. No upstream chain theorem is invoked in local Lean.

## CLIX — Matrix Gauss arithmetic

[MatrixGauss.lean](MatrixGauss.lean) checks matched products under two scaling hypotheses, a three-row trace identity, the number of strict upper entries, the raw norm exponent and an image criterion under explicit inverse-up-to-scale identities. The [finite character sums and square proof](../doc/matrix-gauss.md) are written mathematics. The local model has no finite character theory, Lean dependency on the upstream development or certification of the Python evaluator.

## CLX — Gauss normalization domains

[GaussDomains.lean](GaussDomains.lean) proves that a scalar threshold is necessary and sufficient for all intermediate valuations to be nonnegative. It treats concatenation, joint paths, endpoint relaxation, arithmetic of conjugate blocks, cleared congruences, cancellation depth and a rank-two norm identity. [CLX](../doc/gauss-domains.md) supplies the local field interpretation, derivation of the Smith factors, metric argument and exact examples. Those proofs, the Hermite computation and the Python implementation are outside the formal model.

## CLXI — A quadratic extension of the three-element field

[NineFourier.lean](NineFourier.lean) checks a finite coordinate model by kernel reduction. It verifies the generator orbit and trace list, Frobenius and norm, nondegeneracy of the trace pairing, the nine trace-norm counts, a congruence for descent, digit weights, and scalar probe arithmetic. The norm calculation for a quadratic factor uses integer algebra. [CLXI](../doc/nine-fourier.md) explains the finite-field model, the Hasse–Davenport lifting sign and the limits of fractional valuation labels. The local Lean file proves no general finite-field, Gauss sum or automorphic theorem.

## CLXII — Leading terms and cancellation in paths

[ChainGauge.lean](ChainGauge.lean) proves propagation of certified residues in application order for fixed endomorphisms, and a one-level improvement criterion for a sum, conditional on explicit filtration laws. A separate integer dot-product proof exhibits a carry and verifies the reduction criterion. [CLXII](../doc/chain-gauge.md) derives the concrete matrix interpretation and the local Smith calculation in prose. The file assumes no upstream model and does not formalize the construction of the valued field, rectangular maps, the Hermite bases or the Python implementation.

## CLXIII — Choosing intermediate lattices

[PathLattices.lean](PathLattices.lean) checks cancellation of a middle coordinate change, telescoping along typed walks and a two-path lower bound given the relevant step and cross inequalities. It checks a span bound given closure and generator conditions. It also proves that the points remaining in an ambient subset under all finite words form its greatest invariant subset. [CLXIII](../doc/path-lattices.md) proves the concrete matrix inequalities, cycle criterion, finite cutoff, full rank and greatest admissible sublattice in prose. Neither the local arithmetic nor the implementation has been formalized.

## CLXIV — A prescribed line at one prime

[OnePrimeFlags.lean](OnePrimeFlags.lean) checks that the cleared strict slope inequality forces multiplicity one at the first two geometric indices when the first is at least two. The file proves that a failed index is followed by a passing one under the coprime-index hypothesis, and combines this with an abstract lower bound and lifting hypotheses. [CLXIV](../doc/one-prime-flags.md) supplies the mathematical argument for these hypotheses. There is no formalization here of the local endomorphisms, slope theory or Python certificates.

## CLXV — Simultaneous local bounds

[SimultaneousFlags.lean](SimultaneousFlags.lean) proves gcd cancellation of the determinant obstruction, preservation of a strict slope inequality under the resulting division, strict decrease for a nontrivial line multiplier and conditional optimality. The generic determinant witness may include a unit clearing other primes. The file also proves coordinate separation for additive subsets stable under the matrix units. [CLXV](../doc/simultaneous-flags.md) supplies the lattice interpretation, local tests, residue counts, metric calculation and comparison with finite Gauss factors. These parts remain outside Lean.

## CLXVI — Divisor test at all primes

[AllPrimeFlags.lean](AllPrimeFlags.lean) imports the gcd descent of CLXV. Under a strict geometric threshold hypothesis it proves existence of arithmetic candidates exactly when the determinant gcd is zero or at least the threshold. It proves the lower bound and excludes multiplicity greater than one at the least eligible divisor. [CLXVI](../doc/all-prime-flags.md) supplies the matrix interpretation, rational content recurrence, lattice duality and Gauss example. The Lean file does not establish those reductions or verify the Python implementation.

## CLXVII — Sharpness for a nonzero minor

[ChainMinors.lean](ChainMinors.lean) checks that the signed local exponent splits as five nonnegative terms under the stated valuation inequalities and characterizes equality. It also proves divisibility of a two-by-two minor given divisibility of its entries. [CLXVII](../doc/chain-minors.md) derives the hypotheses, global realization and Smith comparison in prose. This model does not formalize the matrix algorithms or the upstream height argument.

## CLXVIII — Signed heights and auxiliary columns

[AuxiliaryHeights.lean](AuxiliaryHeights.lean) proves the local cost identity for integer orders, an equality test for any finite sum with positive integer weights, the common-minimizer criterion for two costs and two planar determinant identities over the integers. The weights in the finite-sum lemma are abstract integers. [CLXVIII](../doc/auxiliary-heights.md) applies the pointwise result using real logarithms in prose. Its use of the upstream height lemmas, higher-dimensional matrix argument, Smith computations and Python verifier remain outside this Lean file.

## CLXIX and CLXX — Volumes and determinant comparisons

[ChainVolumes.lean](ChainVolumes.lean) proves telescoping of a list of rational ratios with nonzero denominators, including a possible final zero, and the factorization of a change in squared volume given the content and primitive changes. It derives the two-by-two determinant from two traces. In arbitrary dimension it proves a cross-multiplied scalar identity given equality of each transported determinant and the chain factorization. [CLXIX](../doc/chain-volumes.md) and [CLXX](../doc/determinant-transfer.md) supply the matrix interpretation, saturation and general trace argument in prose. These proofs do not cover the Python algorithms, the upstream trace identities or the construction of the operators.

## CLXXI–CLXXIII — Joint labels, parity and reference measurements

[JointProjectors.lean](JointProjectors.lean) proves scalar selection and rejection for a list of separating coordinates, the two-point parity criterion, a divisibility intersection when a maximum is attained and an exponent-sum step for arbitrary lists. [CLXXI](../doc/joint-projectors.md) and [CLXXII](../doc/cube-filtration.md) give the additional matrix, tensor, combinatorial and semistability arguments in prose. [ReferencePhase.lean](ReferencePhase.lean) proves the swap gap and its zero set for a quarter-turn measurement, exact reconstruction identities and the midpoint and square extension criteria from [CLXXIII](../doc/reference-phase.md). No Lean claims about Python execution, optical propagation, a physical duality or an automorphic integral structure.

## CLXXIV–CLXXVI — Integral boundary data

[PortLaws.lean](PortLaws.lean) checks uniqueness of an integral lift
given a residual kernel and injectivity, associativity of relational
composition, and injectivity of a cross contribution after adding a
known term with cancellation. It proves the equal-conductance path
criterion, unit series arithmetic, determinant propagation given the
Schur relation and Euclidean induction given the two closure laws.
For the theta comparison it checks a cleared square identity, equal
squared forcing terms for the three branches, an energy-seven witness
and a lower bound of eight for every nonzero grounded integer state of
the second network. [CLXXIV](../doc/port-lattices.md),
[CLXXV](../doc/two-ports.md) and [CLXXVI](../doc/boundary-theta.md)
supply the matrix, pairing, realization, theta and canonical filtration
arguments separately. No formal verification of Python or physical
model is asserted.

## CLXXVII–CLXXX — Signed shell measurements

[QuarterShell.lean](QuarterShell.lean) checks a parity criterion for
attainable pairs of outputs and an injectivity equivalence for any
two channels respecting doubling. It checks column parity, scalar
erasure and extension identities, a parity involution, the dimension
bound given two injective projection bounds, and the even and odd
recurrence. It verifies polynomial identities on integers for the
rank-sixteen comparison and the final counting arithmetic under the
stated hypotheses.

The [Smith and image argument](../doc/quarter-shell.md), [erasure
constructions](../doc/shell-erasures.md), [isometry classification
and semistability](../doc/shell-images.md), [formal series substitution
and root counts](../doc/record-grams.md) are written mathematics.
The Lean checks do not certify Python execution, a full higher-degree
theta identity or an automorphic lift.

## CLXXXI–CLXXXIII — Correcting one reading

[ShellCorrection.lean](ShellCorrection.lean) proves that uniqueness
under one unknown substitution is equivalent to injectivity after
two erasures, allowing the two positions to coincide. This holds
for arbitrary functions with a whole symbol at each position. The
file also proves a rejection criterion for a supplied functional,
recovery with two signed unit pivots, scalar propagation and
determinant identities for the three infinite families.

The [decoder certificates](../doc/shell-correction.md), [seed checks
and matrix induction](../doc/shell-designs.md), [binary bound and
complementary signed lift](../doc/integral-samples.md) use additional
written mathematics and executable checks. The Lean proof does not
enumerate the four-axis census, construct the matrices or certify
Python execution.

## CLXXXIV — Return probabilities and integral boundaries

[WalkerZeta.lean](WalkerZeta.lean) checks the two-path divisibility
criterion, the two square congruences, isolation of a product in a minor,
a signed scalar moment inequality, a finite weighted lower bound, the
two-probe implication and an integer four-sector covering identity.

[The chapter](../doc/walker-zeta.md) supplies the matrix, spectral and
probability arguments, including the use of the sector identity over
the reals. Positive definiteness, graph data and the two finite searches
are checked separately in Python. No upstream analytic formalization
is imported and these arithmetic lemmas do not certify Python execution.

## CLXXXV — Recognizing the sieve

[HubEquation.lean](LatticeFiltration/HubEquation.lean) composes the two
residual bounds in GraphAlgebra. It classifies the possible middle
states for a loopless target with full ordinary boundaries. It proves
that restriction preserves union and connection when the identity
port is kept, and supplies the adjunction with inclusion. The budget
equivalence concerns arbitrary positive middle expressions with the
two outer hub factors fixed. A separate theorem recovers a balanced
ordinary state from the edges observed using one fresh label.

[Switches.lean](LatticeFiltration/Switches.lean) checks two specific
degree-preserving switches of the twelve-label sieve. It proves equality
of all positive degree powers, lower bounds of eight and eleven products,
and matching expressions including their boundaries. It reuses the
[rectangle argument](LatticeFiltration/DivisibilityMinimum.lean).

[Chapter CLXXXV](../doc/sieve-walk.md) derives the probability formulas.
The [independent verifier](../verify_sieve_walk.py) checks the finite
census and the separation results. The Lean files do not certify the
Python enumeration or an unrestricted minimum tree cost.

## CLXXXVI — Prime-preserving projections and stationary laws

[Stages.lean](LatticeFiltration/Sieve/Stages.lean) counts surviving
multiples at every stage and proves that the prime test is invariant.
[Equation.lean](LatticeFiltration/Sieve/Equation.lean) constructs the
framed term from principal filter ranks. Its lower bound assumes a prime
above the square root through the cutoff. The order by original degree
agrees on the divisor sets from 56 labels onward.

[Collision.lean](LatticeFiltration/Sieve/Collision.lean) proves integral
power bounds for sorted lists with dominated prefixes, and conditional
event bounds after clearing denominators. [Capacity.lean](LatticeFiltration/Sieve/Capacity.lean)
reduces the slot inequalities to row subsets. The [claim map](../paper/sieve-family/CLAIM_MAP.md)
details the assumptions and separates the formal results from the
probability, analysis, Hall matching argument and independent Python
checks for [the new family](../doc/sieve-family.md).

## CLXXXVIII — Quantum error correction on sieve supports

[QuantumSieve.lean](LatticeFiltration/QuantumSieve.lean) checks the two
first-divisor classes modulo 30, the single forward crossing by two,
the shift bounds and the available phase differences. Given a periodic
transform, a nonzero coefficient in one period and the five vanishing
measurements, `six_required` proves the lower bound. The integer
equations in `alternating_iff` give the primitive alternating vector.
`gram` checks its squared length after scaling. The theorem `separated`
proves that, for every period count of at least six, a shifted residue
and reindexed Fourier bin uniquely identify the input site within its
block, the logical label and the error.

[The chapter](../doc/quantum-sieve.md) derives the hypotheses by
Fourier inversion and the Knill–Laflamme criterion. It also derives the
coordinates after the quantum Fourier transform and explains coherent
recovery. These analytic steps and the [independent Python Gram
calculation](../src/lattice_filtration_equations/quantum_sieve.py)
are outside the Lean model.

## CLXXXIX — Sieve periods

[SievePeriods.lean](LatticeFiltration/SievePeriods.lean) checks both
directions of crossing for the classes of 3 and 7 over 210 sites.
It computes the two cubic coefficient lists using integer pairs
with the relation $\tau^2=1-\tau$. For three periods, it proves
that the supplied eight remainder equations and the zero-frequency
condition are equivalent to three identical zero-sum rows. It checks
the Gram form in the adjacent-difference basis. For any length,
`full_cost` bounds the squared length of a tripled row of nonzero
integers and `signs_attain` checks the cost of a sign row. The
zero-sum requirement is handled separately. The last three
theorems check frequency exclusions and nonvanishing congruences
modulo 5 and 7 for the one-period construction.

[Chapter CLXXXIX](../doc/sieve-periods.md) derives the equations and
the general minimum counts. The Fourier transforms, the squarefree
cyclotomic basis, the reduction from the quantum correction criterion
and the general root lattice argument are proved or cited there.
The [exact replay](../src/lattice_filtration_equations/sieve_periods.py)
is tested separately from Lean.

## CXC — Position radii

[SieveRadius.lean](LatticeFiltration/SieveRadius.lean) checks shift
differences, the occupied pairs, carries, integer autocorrelations,
the line lattice and the full integer row minimum of 11.
Over a field of characteristic zero with a root of the indicated
quadratic, `alternating_iff` solves five polynomial equations.
Given the two product rows satisfying them, a nonzero common factor
at every site, a nonzero entry and a nonzero pairing, `forced_overlap`
proves the other pairing is nonzero. The application uses complex
conjugation and positivity of a norm.

[SieveBands.lean](LatticeFiltration/SieveBands.lean) checks the general
first bound given periodicity, a nonzero transform and the tested
zeros. It proves separation of frequency slots, the interval stabilizer,
the quadratic phase congruence and the uniqueness and ranges of
several displacements. The [chapter](../doc/sieve-radius.md) and
[paper](../paper/quantum-sieve/README.md) supply the quantum criterion,
Fourier interpretation, orthogonal dimension count, equality
classification and decoder. Lean does not verify the Python implementation.

## CXCIII — Finite row reconstruction

[MeanSquare](LatticeFiltration/Sieve/MeanSquare.lean) selects the hub and reverse traversals, checks the first sieve step and counts ordered pairs of reports with replacement. For an odd arrival of at least three, `Sieve.MeanSquare.walker_reconstruction` proves that enough successive differences of integer roots recover the row length. The [paper](../paper/sieve-mean-square/README.md) supplies the stationary sampling argument and the analytic estimates. See the [standalone project and replay record](https://github.com/kummahiih/Probability-root-prime-sieve/tree/030d89896b246a3d94a23a2975e74e39d0cee950/lean), [claim map](../paper/sieve-mean-square/CLAIM_MAP.md) and [independent Python checks](../verify_sieve_mean_square.py).

## CXCIV — Marked axes in the probability-root example

[RootFlag](LatticeFiltration/Sieve/RootFlag.lean) counts distinct positive integer squared lengths up to a threshold. Given the upper length in the list, `entry_gap` proves that the difference in entry counts equals the gap for equal or consecutive lengths. `origin_bit` and `history_bit` specialize this to the two origin counts and ordered-pair counts, with a common offset. The [example](../doc/probability-root.md) constructs the diagonal metric in Python. Its graph interpretation, the canonical filtration algorithm and the jump-lattice argument are outside these declarations.

## CXCI — Recovery with overlapping errors

[Chapter CXCI](../doc/sieve-overlap.md) allows vacancies within the
least-prime-factor classes of 3 and 5. On a circle of $30L$ sites,
[SupportPrice.Tests](LatticeFiltration/SupportPrice.lean) encodes those
masks, periodicity and the part of the Knill–Laflamme comparisons used
in the proof. It requires unit norm for $U$, zero mixed overlaps from
$U$ to $V$ and equal diagonal overlaps throughout the difference
rectangle. Equality at the origin gives unit norm for $V$. The paper
imposes both directions of the mixed comparisons.

[SupportScope.lean](LatticeFiltration/SupportScope.lean) specializes
two bounds to $7\le A\le9$, $B\ge1$ and $L\ge1$.

- `SupportScope.compulsory_phase_overlap` proves that if $L\lt4B+2$,
  the two words have the same nonzero self overlap at some phase
  difference $0\lt |d|\le2B$ with zero position difference.
- `SupportScope.orthogonal_lower_bound` proves $L\ge4B+2$ if all
  those nonconstant phase moments of the second word vanish.

The radius matters. At $A=B=1$ and $L=3$,
`SupportScope.three_period_example` checks orthogonal images on
residues 21 and 5 modulo 30 given a circle on 90 sites and a common
amplitude $c$ satisfying $3c\overline{c}=1$.

The two bounds assume a field with a nonnegative ray, conjugation,
a primitive character and the angular inequalities in `Endpoint`.
[SupportQuadrature](LatticeFiltration/SupportQuadrature.lean) and
[SupportObstruction](LatticeFiltration/SupportObstruction.lean)
derive the gap bound and the forced moment from these inputs.
The [proof guide](https://github.com/kummahiih/quantum-sieve-verification/blob/1baefa89b7eceb79ac48fecfc4ed6476cc73d911/LEAN_SCOPE.md)
gives the exact types. The [paper](../paper/quantum-sieve/README.md)
justifies the complex specialization and explains quantum recovery.

## CXCII — Walker amplitudes

[Amplitude.lean](LatticeFiltration/Sieve/Amplitude.lean) treats the
integer part of [the zero proofs](../doc/sieve-zero-proofs.md).
`second_difference` characterizes the rows killing constants and a
linear ramp. `three_four_one` extracts the coefficient inequality
from one nonnegative Gram value. `incompatible` checks the resulting
order comparison with bounded errors in integer units. `disk_margin`
checks the boundary comparison in millionths given its three bounds.

For the [origin experiment](../doc/sieve-origin-spectrum.md),
`row_residual` and `minimum_imbalance` give the binary count and its
optimality. `unique_payoffs` solves the two coefficient constraints
for integer scores. The deduction of those constraints from boundedness
and the analysis across graph sizes are on paper.

These implications assume the indicated inputs. The Euler logarithm,
analytic continuation, derivative estimates, fixed-point argument and
reflection are written proofs. The [rational certificate](../src/lattice_filtration_equations/sieve_zero_certificate.py)
checks the finite inequalities separately. No Lean theorem certifies
the Python implementation or a zeta zero.

## CXCV — Dyadic probability-root jumps

[RootTower.lean](LatticeFiltration/Sieve/RootTower.lean) describes the
integral jump span by duplicating a final coordinate and adding an
arbitrary integral contrast. `jump_span_iff` proves equivalence to one
dyadic congruence at every depth. `dyadic_compress`, `diagonal_lift`
and `contrast_kernel` check the quotient coordinates.
`pair_lower_bound`, `pair_witnesses`, `pair_test_iff` and
`parity_test_iff` give the minimum and the comparison with the squared
area. `schur_identity` checks the cleared projection formula. The local
weights are integers after common scaling. The [paper](../paper/root-tower/README.md)
connects this model to actual sieve events and proves the global
filtration and asymptotic statements. These proofs, the finite window
enumeration and Python correctness are outside this module.

The same module proves the Mersenne reset, complete-period mean test,
order of the final indicator and exact refinement gain. The proof
uses the reciprocal recursion with positive rational weights.

[ShuklaVedula.lean](LatticeFiltration/Sieve/ShuklaVedula.lean) starts
from a single basis state. `Sieve.Circuit.prepare_uniform` checks
the gates of [Algorithm 1](https://arxiv.org/pdf/2306.11747v2#page=4)
on every increasing list of set bits. `arbitrary_length` covers every
positive target size. The model expands signed square roots of exact
rational numbers, suppressing the common normalization.
`from_gates`, `gate_density` and `gate_origins` compose the circuit
with the final bit flips and identify the state on the eligible origins.

[Complement.lean](LatticeFiltration/Sieve/Complement.lean) proves when
the full bit complement carries one interval onto the other.
[Preparation.lean](LatticeFiltration/Sieve/Preparation.lean) proves
the success probability, density and readout of the measured-flag route.
[Origins.lean](LatticeFiltration/Sieve/Origins.lean) and
[Walsh.lean](LatticeFiltration/Sieve/Walsh.lean) supply the binary
bijections and sign sums. The proofs concern ideal gates. Physical
implementation and the interpretation of the signed roots over the
reals are outside this model.

[Walker.lean](LatticeFiltration/Sieve/Walker.lean) starts with
the actual ordered report pairs in [MeanSquare.lean](LatticeFiltration/Sieve/MeanSquare.lean).
For a fixed odd arrival, `probability_run_iff` proves that one unmatched
survivor at every halving until the row disappears characterizes a
Mersenne length. `all_ones_iff` shows exactly what a shorter prefix
determines. `reconstruct` verifies the reverse recurrence and
`observed_gate_origins` connects the complete run to the circuit.
The model assumes independent choices and uses the positive degree
sum at each live size. It checks the degree cancellation and the
nonnegative roots of the rational probabilities.

### Polynomial row lengths in Sections 1b–1c

[Lines.lean](LatticeFiltration/Sieve/Lines.lean) connects the coefficient
parity test to the depth-one lattice. The first positive point of the
last axis characterizes a complete run. [Polynomial.lean](LatticeFiltration/Sieve/Polynomial.lean)
proves the lifting step for quadratic prefixes and the obstruction for
Euler’s quadratic. [Cubic.lean](LatticeFiltration/Sieve/Cubic.lean)
gives the three complete runs for the cubic with no square term.

[Descent.lean](LatticeFiltration/Sieve/Descent.lean) and
[Seven.lean](LatticeFiltration/Sieve/Seven.lean) supply the integer-pair
descent and lifting argument in [Nagell.lean](LatticeFiltration/Sieve/Nagell.lean).
[Repunit.lean](LatticeFiltration/Sieve/Repunit.lean) uses that theorem
to classify the quadratic runs and verify the four prime lengths.
[Claims.lean](LatticeFiltration/Claims.lean) states the article’s
formal claims with their hypotheses. It imports the proofs.

## CXCVI — Dyadic scale energy and cancellation controls

[CriticalScale.lean](LatticeFiltration/Sieve/CriticalScale.lean) proves
the finite multiple count (`eventCount_eq`), its complete-cycle halving
(`periodEnergy_halves`), the cleared butterfly identity, the two-factor
square defect and rational positive-amplitude uniqueness. Its exact
rational polynomial has two zeros at dilation moduli different from
the energy-matching value. The `four_cell_floor` and `four_cell_bit`
relations annihilate every dyadic floor/bit on four consecutive
unit-cell labels; `four_cell_target` rejects the step target.
The [chapter](../doc/critical-scale.md) lifts this finite relation to
a bounded continuous functional, and derives the analytic estimates
and Mellin identities on paper. This file does not use or prove
any zeta theorem, formalize complex Mellin analysis, or certify
the independent Python implementation.

## CXCVII — Shared positions in words

[WordOrigins.lean](LatticeFiltration/WordOrigins.lean) proves that the
mixed entry of two integer root columns counts scattered triples
(`mixed_eq_triples`). The outside letters may coincide. It proves
the factor of two for disagreement, the right diagonal correction
and the arithmetic inequality used for the balanced threshold.
[The chapter](../doc/word-origins.md) gives the probability model,
the shortest-direction proof, the dependent case and the four-letter
reconstruction. The file does not formalize these steps or verify the
category library or Python code.

## CXCVIII — Subtraction and selection roots

[DiscardRoots.lean](LatticeFiltration/DiscardRoots.lean) treats graph
triples with two ordinary boundaries and a directed edge relation.
It proves the raw product criteria, closing the ports, the two exact
roots on flat inputs and a tagged comparison of whole triples.
It checks the two arithmetic comparisons for a one-label change.
The argument that each label needs only one visit is in the chapter.

[LocalExpressions.lean](LatticeFiltration/LocalExpressions.lean)
uses a Boolean expression grammar with one flat variable, ordinary
graph constants, union, discard and connection. It proves that a
port depends on one input bit and an arrow on at most two. It derives
majority closure for edge roots and for fully empty graphs.

Neither model uses identity ports or literal dispatch. The
[chapter](../doc/discard-roots.md) gives written arguments for the
converse, covering array probes, determinant and word reconstruction.
These files do not certify the Python compiler.

## CXCIX — Directed arrows from a filtration

[FilterArrows.lean](LatticeFiltration/FilterArrows.lean) starts with
bounded positive entry indices. It proves that zero violations pick
out exactly the stage sets. It gives the rectangle between neighbouring
stages and identifies each lost arrow by a stage of the second order.
It proves the reverse comparison for a unit gap, the parity recurrence
for the difference, and separation of the two rounded half powers for
different positive totals from exponent two on.

The [chapter](../doc/filter-arrows.md) supplies the count arguments,
the link to the marked sieve experiments and the reading of numerical
roots. This model assumes the entries and counts. It does not construct
the canonical flag or verify the Python implementation.

## CC — A filtration as the solutions of one equation

[FiltrationWords.lean](LatticeFiltration/FiltrationWords.lean)
proves that the selections closed under predecessors determine
reflexive reachability. For adjacent edges of a word, the selected
positions form an initial interval exactly when the selection is
a root. A separate count shows that unit-offset absence counts
preserve the supplied entry order.

[Chapter CC](../doc/filtration-words.md) gives the word construction,
minimality argument, disjoint ticket model and weighted inverse.
These are written proofs. The Lean file does not verify the category
operators or the diagonal filtration solver.

## CCI — Can we recover the counts without the denominator?

[PopulationCounts.lean](LatticeFiltration/PopulationCounts.lean) takes
one reduced nonnegative fraction per label. `fits_iff` characterizes
integer counts by divisibility by the least common multiple of the
denominators. `count_iff` forces each scaled count. `population_iff`
checks the disjoint support bound at the smallest population and
classifies all positive populations, allowing unlabelled outcomes.
`exhaustive_iff` covers the case where every outcome carries a label.
`unlabelled_iff` classifies the population and the remaining count
together. `sieve_iff` and `sieve_counts` specialize this to $46s$
outcomes with counts $(0,s,s,s)$ and $43s$ unlabelled.
`reading_iff` solves $cs=n$ at positive scales, including the zero
case. `length_iff` applies the test to a squared axis length and
accounts for the unit offset.

`order_iff` gives invariance of the unit-offset comparisons.
`block_iff` characterizes when two scales give the same squared quotient
covolume under the equal orthogonal length formula. [Chapter CCI](../doc/population-counts.md)
justifies the probability and lattice interpretations. Lean does not
construct the supports or verify the Python implementation.

## CCII — What if the probability roots are rounded?

[RoundedRoots.lean](LatticeFiltration/RoundedRoots.lean) proves that
rounding halfway up is equivalent to a lower-inclusive, upper-exclusive
test (`round_iff`) and derives the inclusive integer count bounds
(`bounds_iff`). For ordered blocks with supplied count intervals and
widths, `greedy_iff` proves that choosing the smallest permitted count
at each step decides feasibility when unlabelled outcomes are allowed.

`pair_iff` classifies every population through 50 for two tied labels
reported as 0.04. `quotient_iff` adds the squared quotient covolume
nine under the unit-offset formula. [Chapter CCII](../doc/rounded-roots.md)
gives the lattice interpretation. The greedy proof allows unused
capacity and does not verify exact-fill enumeration or Python execution.

## CCIII — Can the possible counts be roots of a category equation?

In [CountEquations.lean](LatticeFiltration/CountEquations.lean),
`threshold_obstruction` applies majority closure from
[LocalExpressions](LatticeFiltration/LocalExpressions.lean). Any
expression in that model accepting all the exact-fill triples for the
eight-outcome example on direct threshold bits also accepts (1, 3, 5).

`prefix_iff` uses the ordinary graph operations and the word cut theorem
to characterize the step selections. For a supplied nonempty table,
`decoded_roots` proves that adding the selected signed differences to
the first vector yields exactly the table rows. Lean numbers steps
from zero. [Chapter CCIII](../doc/count-equations.md) describes the
encoding and handles empty families. These proofs do not verify the
Python compiler or the construction of the table.

## CCIV — Category equations and their roots

[SelectionFibers.lean](LatticeFiltration/SelectionFibers.lean) applies the
majority theorem for ordinary expressions. Relative to a base root, two
distinct minimal changes to other full roots cannot intersect. The model
does not identify the changes with graph cycles or prove the arithmetic
cutoffs in the [collection](../doc/category-equation-roots.md).

[ContextDeterminants.lean](LatticeFiltration/ContextDeterminants.lean)
models the optional product on ports and edges. The doubled flanks preserve
the selected edge and the diagonal port, and supply every other pair of
exposed labels. The determinant values and the word reconstruction
argument are written proofs. Neither model verifies Python execution.

## CCV — Compiling a sieve equation by strong components

[ComponentRoots.lean](LatticeFiltration/ComponentRoots.lean) proves that
the full and sparse failure relations are empty on the same inputs.
The mask must have both endpoints in the free set, and a nonempty frame
must have a marker. The [chapter](../doc/component-roots.md) gives the
graph proof separately. The model assumes changed coordinates and does
not verify the search, category backend or Python implementation.

## CCVI — Finite-list recovery from a tied sieve root

[TiedRoots.lean](LatticeFiltration/TiedRoots.lean) starts from the two
equal row counts of [Chapter CCVI](../doc/tied-roots.md). For positive
arrival, numerator and denominator, `domain_iff` identifies the integer
test with the even live row and its rational reading. The sieve
interpretation assumes an odd arrival of at least three. For reduced
fractions, `inversion` gives the block parameterization. Strict growth
gives `block_unique`. Theorems `separation` and `radius_unique` bound
numerical errors with the row and reading trusted. The witnesses
`sharp_example` and `one_bit` include the ambiguous midpoint 40 and the
seven-bit XOR of 64 and 80.

[Harmonic.lean](LatticeFiltration/TiedRoots/Harmonic.lean) counts two
strips of lattice points. Theorems `harmonic_cutoff`, `fac_H` and
`feasible` justify a finite upper bound after clearing the harmonic
denominators with a factorial. Theorem `mem_referenceList` proves both
directions of membership for a reference enumeration.
[Examples.lean](LatticeFiltration/TiedRoots/Examples.lean) proves five
complete fibers. In `fiber_7342`, the harmonic bound leaves eleven
blocks, of which six hit. The optimized Python search, the ten-cutoff
computation and the analytic estimates remain outside these proofs.

The modules print the axiom dependencies of the main declarations.
For a targeted build and kernel replay, run from the repository root.

```sh
lake build LatticeFiltration.TiedRoots.Examples
lake env leanchecker -v LatticeFiltration.TiedRoots LatticeFiltration.TiedRoots.Harmonic LatticeFiltration.TiedRoots.Examples
```

## CCIX — Quantum support lattices

[QuantumSupports.lean](LatticeFiltration/QuantumSupports.lean) adds
lemmas for [the new research chapter](../doc/quantum-supports.md).
It imports the existing Fourier and ordinary-expression models.
The archived quantum modules remain unchanged.

| Declaration | Scope |
| --- | --- |
| `tight_arcs`, `refinement` | Given the length budget and residue step costs, one gap has length 60 and only that gap can split. |
| `local_slots`, `six_after_twelve` | Evaluate the offset lists and bound adjacent pairs after distance-two conflicts are excluded in five consecutive slots. |
| `no_short_lag` | Given distinct nonzero nodes, nonzero products, the count bound and vanishing moments, the published Vandermonde lemma forces an empty lag. |
| `required_arc` | Three roots of one ordinary term cannot have disjoint traces in a required gap. |
| `propagate` | A unit vector and successive differences generate every vector on the given path by addition. |

The geometry of the cyclic runs, the complex specialization, the
integral basis and its slope proof, the face count and the optimal
equation cover still depend on written arguments. The Python compiler
is tested separately. For a targeted check run

```sh
lake build LatticeFiltration.QuantumSupports
lake env leanchecker -v LatticeFiltration.QuantumSupports
```

## CCX — Tensor filters

[TensorFilters.lean](LatticeFiltration/TensorFilters.lean) models the
pair prerequisites in [CCX](../doc/tensor-filters.md). `no_bad_iff`
reduces closure to two one-coordinate tests. `product_cut` proves
closure for thresholds of natural-number products. `row_lt`, `col_lt`
and `staircase_cut` prove the ordering and cutoff for the proposed
exponents given the row widths. `cycle_ties` and `no_cycle` handle
three comparisons of integer sums. The multiplicative argument for
arbitrary positive weights, the finite census, the Euclidean
interpretation and the Python implementation lie outside the model.

## CCXI — Tensor subgrids

[TensorSubgrids.lean](LatticeFiltration/TensorSubgrids.lean) models
[CCXI](../doc/tensor-subgrids.md) using integer row and column scores.
`restrict` pulls a representation back along arbitrary index maps.
`balanced_ties` and `strict_sum` relate weak comparisons, their totals
and the existence of a strict step. `t41`, `t42` and `four_by_four`
check the rectangle implications and the strict square contradiction.
The finite enumeration, its completeness check, the positive real
product interpretation and the Python implementation are separate.

## CCXII — Tensor cancellation

[TensorAlternative.lean](LatticeFiltration/TensorAlternative.lean)
proves both directions of the finite criterion. `feasible_iff` handles
any integer coefficient matrix on a finite list of distinct variables.
Either rational scores satisfy all rows, or a list of the original
rows, with repeats allowed, sums to zero coefficients and a positive
required margin. `solve` eliminates one variable per induction step.
[TensorBounds.lean](LatticeFiltration/TensorBounds.lean) proves
`extend` by induction on the rows, lifting a feasible point back
through one elimination step.

`tensor_iff` uses one indicator per factor label at each endpoint.
It equates rational feasibility with the absence of a strict request
in any balanced list drawn from the input. Supply a unit margin for
each strict comparison and both weak directions for a tie. The
passage between these scores and positive Gram diagonals, including
rescaling strict margins, is explained in the chapter.

[TensorCancellation.lean](LatticeFiltration/TensorCancellation.lean)
proves `equal_totals` by induction on the list of factors, using
permutation invariance for the contribution of each factor.
`cancellation` assumes that integer score sums represent the order.
It allows repeated comparisons and ties. Under totality, `errors_iff`
identifies absence of missing arrows with the two implications in
[CCXII](../doc/tensor-cancellation.md). `six_gaps` checks the explicit
integer shifts in the example. `must_read`, `Test.locality` and
`views_cover` give the coverage bound for a Boolean test at one
output edge, assuming each view reads one position and a repair
exists at every position.

[TensorGapSigns.lean](LatticeFiltration/TensorGapSigns.lean) proves
`signs_iff` for lists of arbitrary length. `error_free_iff` equates
absence of errors at all positions with the existence of integer
gaps summing to zero and having the requested signs. `refinement_iff` applies
it to any model whose attainable gaps are exactly the zero-sum lists
of that length. `count_word`, `accepts_iff` and `count_accepted` prove
that each word occurs once, the test is exact for zero-sum gaps and
the number of rejected words of length $k$ is $2(2^k-1)$.

The passage from graph operations to individual bits, preservation of
the other comparisons by scaling, the reduction from ties to strict
orders, the census and the Python programs are outside these proofs.

## CCXIII — Sieve tensors

[TensorReadout.lean](LatticeFiltration/Sieve/TensorReadout.lean)
starts with a list of retained and deleted counts. Each row has
equal counts or one more retained origin. `balance` proves by
induction that the parity excess is the product of the bits for
any common padding. `readout` applies the CXCIV entry rule when
the upper length occurs. `top_count` counts the largest padded
products with multiplicity.

[TensorMeans.lean](LatticeFiltration/Sieve/TensorMeans.lean) connects
`jump_iff` to CXCV's `JumpSpan`. The shears are inverse integer
coordinate changes. `product_iff` equates the divisibilities in
those coordinates with the row, column and joint period tests.
`corner_failure` gives a table for which both slice tests pass and
the joint test fails. For the tensor interpretation, list every
nonterminal class once on each axis.

[TensorDiagonal.lean](LatticeFiltration/Sieve/TensorDiagonal.lean)
defines integer spans of signals on valuation classes. `two` and
`stable` handle products of linear combinations. `diagonal_image`
proves that after the two largest depths, adding factors of at most
the second largest depth preserves the span. `normal` separates
the free single classes from a constant and the jumps on the suffix.

[CCXIII](../doc/sieve-tensors.md) explains the graph sampling,
the tensor basis under the shears, and the restriction to a window
with every class present. The Euclidean metrics, orthogonal merging
of canonical flags and Python implementation are outside these lemmas.

## CCXIV — Tensor grades

[TensorGrades.lean](LatticeFiltration/TensorGrades.lean) pairs two lists
of weights and natural-number ranks using a supplied rule for combining
weights. `pairs_length` counts the pairs and `total_pairs` sums their
rank products. `mem_groupGrades` and `nodup_groupGrades` show that each
resulting weight occurs exactly once after grouping.

`tally_groupGrades` preserves every weighted rank sum. Selecting one
weight gives `rankAt_groupGrades`, and selecting all weights up to a
cutoff gives the corresponding stage rank. `tensor_total` proves that
the merged ranks sum to the product of the two total ranks.

[CCXIV](../doc/tensor-grades.md) derives the exact comparison keys and
checks the metric examples in Python. Ordering the weights, interpreting
them as slopes and certifying semistability lie outside these lemmas.

## CCXV — Full sections

[FullSections.lean](LatticeFiltration/FullSections.lean) works in the
integral coordinates of a proposed join. `saturation_iff` characterizes
membership in the saturation of a sum by a decomposition with two
positive denominators. Assuming this rational spanning property at
every point, `section_index` obtains a normalized Hermite chart for the
sum, a duplicate-free transversal with coverage and uniqueness, and the
Gram determinant identity with the square of the transversal length.

`first_column` and `mixed_symm` prove the column expansion and
transposition rule for the signed expansion of
[DeterminantAlternation.lean](DeterminantAlternation.lean), which
`detRows_laplace` identifies with the Laplace determinant.
`frame_det` proves the triangular row change by linearity and vanishing
of repeated rows. `gram_index` applies it to both frames for a symmetric
integer pairing satisfying `LinearRows`. Positivity is unnecessary here.

`strengthened_bound` assumes the projection inequality for the generated
sum. `near_optimal` proves the strict factor-four cutoff for scaled integer
cost products with the supplied endpoint bound. [CCXV](../doc/full-sections.md)
gives the geometric interpretation, the equal-deficit family and the
extension to several sections. The real spanning and projection arguments,
logarithmic scores, filtration results and Python execution are outside
the Lean proofs.


## CCXVI — Finite glue extension

[GlueExtension.lean](LatticeFiltration/GlueExtension.lean) works in
finite-indexed integer coordinates with a numerator subgroup containing
every denominator multiple. Its setoid quotient retains the embedding.
The preimage theorem recovers the numerator from the quotient image.
A supplied bijective integer-linear map induces a bijection on quotients;
preservation, transport and onto-image equivalences follow by quotient
induction. Addition and integer scaling descend to the quotient, the
glue image is closed under them and the induced map preserves them.
The stage intersection lemma identifies the image intersection with the
image of the simultaneous membership predicate. Coordinate remainders
give unique bounded representatives for a positive denominator. Rescaling
injects quotient classes and maps the old glue onto the rescaled glue;
the finite-list criterion derives equality
from inclusion and equal cardinality without assuming equality.

[CCXVI](../doc/glue-extension.md) applies these results to lattices.
Rational extension and metric preservation are written proofs, as are
the orbit, prime and degree-shift laws. The Gram-index proof is CCXV
(in a different coordinate representation). No formal link between
these representations or to the Python implementation is asserted.
Cooke's actual field-unit generation and isometry counts stay external.

## CCXVII — Local degree ledgers

[LocalDegrees.lean](LatticeFiltration/LocalDegrees.lean) works on finite
prefixes of integer functions. It proves `prefix_sub`, `grade_step`, `grade_interval`,
`grade_telescope`, `change_compose`, `grade_compose`,
`reference_independent` and `grade_reference_independent` from their
recursive definitions; `meet_join` is coordinatewise max/min conservation.
`index_product` proves the product of coordinate powers is the power of
the total natural width, and `nested_width` identifies the width with
the signed length under an explicit coordinatewise inclusion assumption.
The homothety `shift_right` is the weighted finite sum identity for integer
weights and integer shifts, not Sernau's real filtration pairing.
`primary_intersection` recovers the joint numerator membership and
annihilator condition through CCXVI's actual quotient preimage;
`primary_stage` does the same for an arbitrary stage predicate.

[CCXVII](../doc/local-degrees.md) gives the written bridges to finite
index, prime-local degree and Euclidean projected covolume. It uses
CCXV's determinant correction in its separate Hermite coordinate model.
Prime factorization and cardinalities of general exact sequences,
logarithms, rational metric geometry, the two-flag adaptation criterion,
canonical filtration and upstream real pairing theory are not new
Lean theorems. Python checks are independent of Lean.

### Shifted sections

[CCXVII §9](../doc/shifted-sections.md) separates three arguments.

- [ShiftedProfiles.lean](LatticeFiltration/ShiftedProfiles.lean) uses
  the earlier finite integer prefix sum. `second_difference` counts
  multiplicities. `square_gap` sums clipped linear functions over a
  half-open integer interval for lists of equal rank and total, with
  both lists in the closed interval. `square_rigidity` uses pointwise
  dominance there to show equality of the quadratic sums is equivalent
  to equality of profiles at every integer cut.
- [ShiftedSections.lean](LatticeFiltration/ShiftedSections.lean) uses
  CCXVI's numerator subgroups in a common integer chart with the first
  coordinates forming the earlier stage. `split_iff_lift`,
  `same_class_iff` and `section_iff` construct corrections and compare
  images of intersections. `cut_balance`, `separating_cut` and
  `section_bound` derive a partial-sum bound and its equality condition
  from domination at one threshold separating the whole exponents.
- Smith reduction, the exact-sequence proof of dominance, the existence
  of simultaneous bases over the local ring and over the integers, and
  the Euclidean stability application are written proofs. The
  [Python construction](../src/lattice_filtration_equations/shifted_sections.py)
  is checked independently by residues, minors, two-way transport and
  the existing canonical solver.

Run `lake build` followed by
`lake env leanchecker -v LatticeFiltration.ShiftedProfiles LatticeFiltration.ShiftedSections`.

## CCXVIII — Planar Voronoi cells

[Chapter](../doc/planar-voronoi.md) · [Examples](../src/lattice_filtration_equations/planar_examples.py) · [Reference calculations](../tests/test_planar_reference.py)

The modules reuse [GaussReduction.norm](GaussReduction.lean) and
[GuardedTransport.signedArea](GuardedTransport.lean). They work over
integers with a common positive clearing for rational Gram entries
and a separate one for rational points.

- [PlanarBisectors](LatticeFiltration/PlanarBisectors.lean).
  With nonpositive mixed entry and both Gram row sums nonnegative,
  `split_iff` resolves the three bands into three bounded summands.
  `bound` controls every integer pair and restricts equality.
  `six_iff` and `nearest_iff` prove equivalence with all lattice
  inequalities and with the distance comparisons at a point of
  positive denominator. `faces` gives the three boundary intervals.
  With positive row sums, `radius` identifies equality in the
  adjugate quadratic bound and `corner_feasible` checks the listed
  endpoints. `projected_gaps`, `gap_rigidity` and `marked_iff` give
  the two factorizations, injectivity on the stated interval and
  recovery up to exchange with the marked length and determinant fixed.
- [PlanarMoments](LatticeFiltration/PlanarMoments.lean).
  `primitive_step` separates the linear increment from a quadratic
  remainder. The two formal derivative identities and endpoint
  evaluation give `triangle_formula` and `cone_formula` with factor 12.
  Signed area and moment weights satisfy the same boundary rule.
  It implies subdivision, diagonal exchange, reversal, arbitrary
  finite fans and `Boundary.triangulation` under a permutation
  matching the directed sides with the boundary and internal pairs.
  `transport` and `scaling` track signed determinants and both
  clearings. `contract` and `entry_transport` treat the tensor.
- [PlanarConorms](LatticeFiltration/PlanarConorms.lean).
  In the chapter's conorm coordinates the vertex denominator is twice
  the Gram determinant. With nonnegative conorms and positive determinant,
  `vertices_nearest` takes the explicit vertex numerators and proves all
  six points satisfy every lattice distance comparison by applying
  the first module. `corners`, `wedges`, `area` and `moment`
  evaluate the actual six-entry list, allowing adjacent repeats.
  `factor` constructs the recovery cubic. `recover` identifies ordered
  triples of positive determinant with the same determinant and both
  error numerators. `same_radius` checks the two distinct triples
  with equal determinant and covering numerator.

Clearing and interpreting over the reals, existence of a reduced
basis, convex faces, fundamental regions, integration, the splitting
and canonical filtration arguments and correspondence with Python
are outside these proofs. No external development is imported.

```bash
lake build
lake env leanchecker -v LatticeFiltration.PlanarBisectors LatticeFiltration.PlanarMoments LatticeFiltration.PlanarConorms
```

## CCXIX — Planar attachments

[Chapter](../doc/planar-attachment.md) · [Certificate](../src/lattice_filtration_equations/planar_attachment.py) · [Independent calculations](../tests/test_attachment_reference.py)

[LayerCrossing](LatticeFiltration/LayerCrossing.lean) clears the two
horizontal squared distances and squared spacing H together. In a
reduced semistable plane, `semistable_bound` bounds four times the
squared radius by the conorm sum and its square by four times the
determinant. Equality in the latter requires a square. Under the
strict slope inequality, `canonical_bound` gives twice the squared
radius strictly below H.

- A sequence gives the horizontal squared cost in each integer layer
  at one point. Normalized height s is represented by z = 2Hs.
  `cost_scale` permits further common clearing. `endpoints_iff`
  reduces all omitted comparisons on this integer grid to the two
  endpoints. `all_layers` telescopes the bound H on absolute successive
  differences. `binary_layers` also handles sequences taking only
  the two retained values, with no bound on their difference.
- `fiber_max` finds the maximum under the successive difference
  hypothesis by proving a bound against every layer at the crossing
  and exhibiting an upper witness at every height. `product_gap`
  quantifies the deficit. `product_limit` treats the adjacent minimum
  even without an interior crossing. Equality requires the midpoint
  and both horizontal maxima.
- `derivative`, `integrated`, `switch_excess`, `clipped_branches`
  and `clipped_excess` use the formal primitive from CCXVIII. Divide
  the integral by 24 times H squared for the vertical mean.
  `correction` and `correlation` sum the unrestricted formula over
  finite weighted lists. With positive weights and equal marginal
  first moments, `product_mean` characterizes equality by pointwise
  agreement on the list.

[AttachmentMoments](LatticeFiltration/AttachmentMoments.lean) uses
a separate point denominator in an integral planar Gram chart.

- `cell_iff` reuses all CCXVIII distance comparisons. `touch_iff`
  tests the midpoint at double denominator. `bounds` and `index_box`
  place all possible overlap indices between −2 and 1 in each
  coordinate after reduction modulo one in an obtuse chart with
  positive first two conorms.
- `difference`, `interpolate` and `inner_step` put the affine
  difference on a single value axis. The planar outer primitive gives
  `triangle_formula`. `rule` supplies the hypotheses of the finite
  boundary and triangulation theorems of CCXVIII. `transport` retains
  the determinant sign. `scaling` gives degree two in the Gram scaling
  and six in the coordinate clearing. `rigidity` detects a nonzero
  displacement on any oriented triangle of positive area for a
  nonsingular form. `chord` gives the exact gap to linear interpolation
  of the crossing cost. `segment_bound` uses nonnegative squared
  length of the difference and nonnegative spacing.
- `Triangular.centers`, `overlaps` and `covers` check the six
  translates, parallelogram inequalities, point contacts and coverage
  at arbitrary positive integral clearing. `evaluate` and `mean`
  evaluate three supplied cycles and the planar hexagon.
  `witness` compares the specified point with every integer triple
  and `attained` checks the two distances.

The passage to real coordinates and integration, identification of
polygon cycles, disjoint interiors, convex hulls, translation on the
torus, canonical filtration and equivalence to the Python algorithms
remain written arguments or independent computations. The primitive
identities alone make no claim about which layers minimize.

```bash
lake build
lake env leanchecker -v LatticeFiltration.LayerCrossing LatticeFiltration.AttachmentMoments
```

## CCXX — Period overlaps

[OrbitOverlap.lean](LatticeFiltration/OrbitOverlap.lean) treats a list
of natural numbers as the multiplicities of covered sites in a family
of translates. Compare [CCXX](../doc/orbit-overlap.md) and the existing
Cauchy–Schwarz bound `LatticeConcentration.effective_upper` in
[LatticeConcentration.lean](LatticeConcentration.lean).

- `integer_bound` proves the cleared lower bound on the list length
  for every natural $k$. The equality criterion `integer_bound_eq_iff`
  requires every count to be $k$ or $k+1$.
- `moment_identity` gives the correction for positive counts above
  two. `binary_recovery` gives the length, number of doubles and
  product when all entries are one or two. `five_period_counts`
  evaluates the supplied list of 20 ones and five twos.
- `equal_overlaps_different_ranks` checks the two lists of distinct
  sites modulo 330, all eleven intersection counts and the sizes
  55 and 66 of the actual unions of translates.

The coordinate interpretation, quantum feasibility, rational phase
bounds, Hilbert–Schmidt calculation, degree filtration and RH source
comparisons are outside these declarations. See the [independent
checks](../tests/test_orbit_overlap.py).

```bash
lake build
lake env leanchecker -v LatticeFiltration.OrbitOverlap
```

## Information from overlaps

The [research direction](../doc/overlap-information.md) uses two
namespaces in [OrbitOverlap.lean](LatticeFiltration/OrbitOverlap.lean).

- In `LatticeFiltration.Observations`, `determines_iff_decoder` uses
  classical choice on attained records. `Determines.pair` preserves
  recovery with another reading. `xor_pair` checks both individual
  failures and joint success. `restricted_preimage` identifies the
  intersection of two predicates. `restriction_share` proves the
  dimension inequality after clearing denominators, given three
  inequalities between natural numbers.
- In `LatticeFiltration.OrbitOverlap`, `three_counts` proves
  inclusion–exclusion for three predicates on a list, counting repeated
  entries with multiplicity. `triple_distinguishes` checks the actual
  triple intersections and union sizes 25 and 26 for two supports.

The Python equations, the 7,040-support census and the application
to linear maps are checked separately. Neither alternative derivation
in the shortened RH argument is formalized here.

## CCXXI — Cutoff recovery

[Chapter](../doc/cutoff-recovery.md) · [Proof applications](../doc/overlap-audit.md)

[ObservationRecovery.lean](LatticeFiltration/ObservationRecovery.lean)
extends the earlier definition of `Determines`.

- `unresolved_pair` identifies the pairs that survive one more test.
  `determines_iff_cover` allows a family of tests with different output
  types. `determines_iff_fibers` checks a second test chosen as a function
  of the first reading on each fiber.
- `determines_iff_at` reduces the test to one complete fiber on the whole
  integer coordinate lattice. Equality of each reading and of the target
  must be stable under translation. `stable_of_additive` verifies this
  premise for additive maps. At zero, `determines_iff_kernel` gives the
  joint kernel criterion. Application to the leaves of a decision tree
  requires showing that each leaf contains the entire fiber of its tests.
- `restricted_gain` transfers a supplied dimension inequality after clearing
  denominators. `incidence_dot` counts the common neighbors of two integer
  weighted rows on a list. `incidence_orthogonal` assumes the three required
  incidence counts. The finite field counts, operator bounds, selection
  argument and external RH development are outside these results.

[RootCollisions.lean](LatticeFiltration/RootCollisions.lean) starts with
the two rational count fractions and the edge sum from CCVI.

- `collision_iff` and `triple_row_iff` characterize agreement across
  distinct cutoffs above one, for one row and for rows $n$ and $3n$.
  The exact square-root split `hyperbola` in
  [Harmonic.lean](LatticeFiltration/TiedRoots/Harmonic.lean) gives
  `edge_counts` and `collision_3_9` at 174097 and 174151.
- `scale_bound` controls the edge ratio at a collision. For the lower
  cutoff at least 961, `aligned_remainders` proves that two colliding
  rows have the same remainder at each cutoff when the positive row
  indices are at most seven and nine respectively.
- `row_three_ratio` bounds the ratio of tied counts from cutoff nine.
  Below 121, a ten-term strip bound puts the other cutoff below 166
  before the kernel checks the integer products. `followup_count`
  and `row_three_tied_followup` prove that a supplied least candidate
  on a tied row-three fiber selects an odd second row with exactly
  two origins and that its reading separates every candidate.

The model assumes the sieve count formulas. The Python inverse, finite
censuses and filtration computations are checked separately.

```bash
lake build
lake env leanchecker -v LatticeFiltration.TiedRoots.Harmonic LatticeFiltration.ObservationRecovery LatticeFiltration.RootCollisions
```

## CCXXII — Short separators

[Chapter](../doc/short-separators.md) · [Decisions](../doc/observation-decisions.md) ·
[Proper records](../doc/record-torsion.md) · [Conditional estimates](../doc/overlap-audit.md)

- [ShortSeparators.lean](LatticeFiltration/ShortSeparators.lean) proves
  `grid_steps` for two given reduced-ratio hits, `collision_width` for
  actual root pairs and `separates_interval` for an enclosing interval.
  At integer square root at least 32, `short_diameter` bounds the row-3
  fiber above a supplied witness. `shortRow_count` gives a live odd
  query of index at most 18 times the integer square root, with one
  positive even count on that entire tail. Apply `separates_interval`
  for recovery. The sharper asymptotic result and grid enumeration
  depend on external divisor estimates and written arguments.
- [ObservationDecisions.lean](LatticeFiltration/ObservationDecisions.lean)
  gives the divisibility test for small second rows, `menu_iff` under
  the stated common multiple property and `finite_menu_iff`. The latter
  relates bounded fiber separation to omission of an odd common divisor
  among all row-3 collisions. Its two implications pass through the
  weaker pair test and a bound of $96M$ from an omitted modulus $M$.
  It does not prove such a modulus exists. `Decisions.common_answers`
  gives a decision-tree obstruction for uncertain responses. The finite
  cost optimization and rounding calculations are separate.
- [RecordTorsion.lean](LatticeFiltration/RecordTorsion.lean) proves the
  two-slice fitting criterion `binary_iff` and a signed divisibility
  criterion `signed_iff` given the unit relations, necessity and one
  attainable weight. The support constructions, topological interpretation,
  minimum sizes, Smith factors and canonical flags are outside Lean.
- [ConditionalOverlap.lean](LatticeFiltration/ConditionalOverlap.lean)
  uses rational expectations over nonempty finite successor lists,
  with multiplicities. `tower`, `conditional`, `geometric`,
  `tangent_of_gain`, `square_bound` and `exists_le_expect` handle
  averaging, iteration and existence from given inequalities. The
  operator estimates, real exponential budget, arithmetic inputs,
  finite field counts and the external RH project are separate.

```bash
lake build
lake env leanchecker -v LatticeFiltration.ShortSeparators LatticeFiltration.ObservationDecisions LatticeFiltration.RecordTorsion LatticeFiltration.ConditionalOverlap
```

## CCXXIII — Primitive slopes

[Chapter](../doc/primitive-slopes.md) · [Large fibers](../doc/large-fibers.md) ·
[Trace estimate](../doc/overlap-audit.md#6-a-finite-budget-for-random-subspaces)

- [PrimitiveSlopes.lean](LatticeFiltration/PrimitiveSlopes.lean) proves
  `primitive_scale` and `primitive_step` for proportional integer pairs.
  `primitive_alignment` and `all_live_iff` deduce the exact gcd criterion
  from the first collision and a quadratic bound on its index gap.
  The explicit divisor estimate and small prefix check supplying that
  bound are separate. `OneBlock.sum_iff` splits a jointly recoverable
  integer function for two readings, each with at most one ambiguous
  block. Iterate on their intersection for a nonempty finite menu.
- [ProjectionBudget.lean](LatticeFiltration/ProjectionBudget.lean)
  proves `rearrange` for paired rational terms and `horizon` for a
  supplied conditional comparison. `two_moments` bounds residual
  powers of a rational list in the unit interval. `budget` produces
  a reachable state. `link_bound`, `mass_bound` and `error_bound`
  check the final polynomial estimates under the indicated assumptions.
  The operator comparison, real spectral argument, finite field
  incidence, arithmetic hypotheses and external Lean development
  are outside this model.

The window bounds, large-value estimates, tied-row construction,
decision optimization and new support minima are written proofs or
computations as indicated in the chapters.

```bash
lake build
lake env leanchecker -v LatticeFiltration.PrimitiveSlopes LatticeFiltration.ProjectionBudget
```

## CCXXIV — Shared obstructions

[Chapter](../doc/shared-obstructions.md) · [Executable example](../src/lattice_filtration_equations/shared_obstructions.py)

[SharedObstructions.lean](LatticeFiltration/SharedObstructions.lean)
uses the finite rational averages of `ConditionalOverlap`. The theorem
`jump` pays for several new dimensions at the price for the initial
deficit. Theorem `select` reaches the target with a bound on cost plus
remaining budget. It assumes every listed move gains rank at active
states, and an average price inequality. Theorem `spread_price`
checks the sufficient ratio from a spread bound and a block allowance.
These proofs do not assume submodularity or compute any lattice index.

```bash
lake build
lake env leanchecker -v LatticeFiltration.SharedObstructions
```

### Separate check with the readable GRH declarations

[RelativeIndex.lean](../research/upstream/RelativeIndex.lean) targets
the readable edition at [`72fead1`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
It uses that project's Lean 4.35.0 and pinned Mathlib. It is outside
this package and adds no dependency to it.

- `PrimePadicIso.Carries.extend` and `TwistedLattice.IndexLe.extend`
  assemble lower triangular carriers with embedding-dependent correction
  rows. `IndexLe.relative` takes zero correction.
- `TwistedLattice.select` constructs an independent family with
  a property of each vector, an index certificate and a bound on
  the remaining budget. `select_of_spread` proves the explicit real
  logarithmic bound in §4, including `potential_step` across the
  stopping threshold. The one-step existence of enough independent
  vectors at the given relative allowance is an assumption of that
  general theorem.
- `TwistedLattice.select_images` discharges that assumption for
  linear maps satisfying the readable `New.IsSpread`. It restricts
  them to a subspace of the prescribed dimension, chooses independent
  extensions among the short images and pays the full source dimension
  times the given allowance per block. The short sets must span the
  restricted images and each independent list from one such set must
  satisfy the stated `IndexLe`. No hypothesis bounds the total number
  of blocks or their total restriction loss.

With a clean pinned checkout and its Mathlib dependencies available,
run from this repository's root, supplying the readable Lake directory.

```bash
research/upstream/check-relative.sh /path/to/grh-lean/grh
```

The [script](../research/upstream/check-relative.sh) checks the revision,
manifest, toolchain and source files. It extracts the actual declarations
of the places, valuation rings, `Carries`, `TwistedLattice`,
`integralVectors`, `IndexLe`, its reindexing lemma and `IsSpread`.
It builds two temporary modules with reduced Mathlib imports, compiles the separate
proof file unchanged, replays it with `leanchecker` and prints axiom
dependencies. This check passed with only `propext`,
`Classical.choice` and `Quot.sound`. The local full dependency build
on 28 December 2026 stalled while importing Mathlib. To retry that
check on this copy of the file, run from the readable project.

```bash
lake build New.Reduction.Lattices.TwistedLattice New.Spanning.SecondMoment.FewTranslates
lake env lean /path/to/python-lattice-filtration-equations/research/upstream/RelativeIndex.lean
```

Neither command above instantiates the spread hypothesis for Poincaré
maps. The [separate application](../research/upstream/selected-replay.md#full-checks-in-the-verification-project)
checked that step with full readable imports on 29 December.
The compact types differ. The modified prime estimates, fixer patch,
projection correction, rational quotient calculations and Python
implementation are outside these Lean proofs.

## CCXXV — Selected rank and sign kernels

[Chapter](../doc/gram-floor.md) · [Involutions](../doc/involution-cost.md) ·
[Frame separation](../doc/frame-separation.md)

**Local Lean 4.34.** [GramFloor](LatticeFiltration/GramFloor.lean)
proves `restrict_bound`, `cancel` and `completion` for rational
bounds, including the case of negative main height. The corrected
lower bound and the cost of completion are hypotheses.
`weighted_completion` proves the cleared inequality with the sharper
term $(D-M)K/D$ and signed $K$. Its conclusion does not divide by
the rank. `weighted_budget` assumes positive rank for the final test.

**Comparison in both editions.** See the [paper](../paper/selected-rank/README.md),
[matched proof steps](../research/upstream/editions.md) and
[replay instructions](../research/upstream/selected-replay.md).
[SelectedRank](../research/upstream/SelectedRank.lean) treats the
real scalar argument. The separate [compact replay](../research/upstream/check-compact.sh)
tests restriction to the span with two explicit height results as inputs.
The [full builds](../research/upstream/selected-replay.md#full-checks-in-the-verification-project)
in the verification project reached `Main` in both editions. The readable
patch removed seven sign lemmas. The compact patch removed
`Data.abs_mainHeight_add_remainder_le`. The [local experiments](../research/upstream/check-star.sh)
use different source edits.

`sum_of_kernels` and `twice_mem` prove the predicate calculations
with the displayed additive identities. Deriving these predicates
from an integral involution is a written argument. The
[Python calculations](../src/lattice_filtration_equations/involution_cost.py)
and [residue tests](../tests/test_involution_cost.py) are independent.

**Reduced Lean 4.35.** In [RelativeIndex](../research/upstream/RelativeIndex.lean)
`reserve_average` bounds cost by the rank chosen times the initial
average. The bounds of `select_of_spread` and `select_images` now
use the selected rank. `compare_at_rank` and `log_price` handle
the real inequalities. `compare_images` accepts full and restricted
maps, the range identity, short spanning, a one-block index bound
and two determinant bounds for the selected family. It deduces
the factor 16 without a sign assumption on the main term.
`round_loss` proves just the scalar inequality for the optional
rounding change. It assumes the stated support alternative.

The [reduced check](../research/upstream/check-relative.sh) also
tests the proof of [Untwisted](../research/upstream/Untwisted.lean)
as `conditional_floor`. It extracts the actual definitions of height,
form Gram matrix and covolume. It turns the statements of
`heightLe_pow_mul_det_gram`, `HeightLe.neg_le_of_norm_map_le`,
`CovolumeLe.norm_map_det_gram_le` and `CovolumeLe.sumElim` into
explicit function arguments, with the three method calls changed
to direct calls. These four proofs are **not** replayed.
The reduced check compiles the original `RelativeIndex.lean`
unchanged. Both reduced modules passed kernel replay with only
`propext`, `Classical.choice` and `Quot.sound` in the axiom reports.

**Full imports and actual maps.** The
[full check](../research/upstream/check-full.sh) builds the original
two modules, compiles `RelativeIndex` and `Untwisted` and replays
them. The optional second stage builds the imports of the readable
main inequality. It checks [Poincare](../research/upstream/Poincare.lean)
with the actual `goodPoincare` and `normalizedPoincare` maps.
The one-translate proof retains the existing normalization and
the full source dimension. The candidate uses the published C,
without the optional changes to rounding or completion. It does
not import the published main inequality. No compact adapter is
included.

From this repository, after preparing the pinned readable project
and its Mathlib cache, run the following. The last command includes
the preceding full check.

```bash
research/upstream/check-relative.sh /path/to/grh-lean/grh
research/upstream/check-full.sh /path/to/grh-lean/grh
research/upstream/check-full.sh /path/to/grh-lean/grh --application
```

The [local run on 28 December](../research/upstream/selected-replay.md#results-on-28-december-2026)
timed out before the application stage. The verification project later
[replayed the full application](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/results/full.txt#L58-L72),
including `New.Data.index_full_source` and `New.Data.selected_inequality`.
It used [`Matrix.fromBlocks`](https://github.com/kummahiih/grh-lean-selected-rank/blob/60678d248a979b33d2c01153b40fb407c83b4549/proofs/RelativeIndex.lean#L20)
in the selection proof. The local arithmetic estimates, stability and
common-vector argument remain written deductions.

<a name="neural-compression"></a>

## CCXXVIII — Neural network compression

[Chapter](../doc/neural-compression.md) · [Pruning algorithm](../doc/neural-compression.md#test-the-pruning-algorithm) · [Python checks](../tests/test_neural_pruning.py)

The Lean entry point imports the following modules. They use finite
lists, functions and ordered fields. The hypotheses mark the boundary
between a geometric construction in the chapter and the deductions
checked by Lean. In particular there is no formalization here of the
spectral theorem, Gaussian integration or the Python interpreter.

### Grouped pruning

[Journal article](https://certxiv.org/abs/certxiv:2701.00007v1) · [TCB-0 report](https://certxiv.org/objects/verifications/job-f9d866b177b5/RHQDIYPEEDHOICEASQ73BXN75O/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence) · [Reproduction guide](../paper/neural-pruning/README.md)

The [paper](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf) and [verified Lean project](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58/proof)
start from finite input columns, weights, a map to groups, scales and
a positive rank unit. The input column identifiers are distinct.

- [NeuralVolume](LatticeFiltration/NeuralVolume.lean) proves
  submodularity of the pivot sum for a nondecreasing logarithmic map on
  positives. Scaled leave-one-out squared residuals must be positive.
  The determinant interpretation and the choice of column norms as
  scales remain mathematical arguments in the paper.
- [NeuralGroupFlag](LatticeFiltration/NeuralGroupFlag.lean) proves
  exposed set selection and nesting, including conditional perturbation
  tests. [NeuralRefinement](LatticeFiltration/NeuralRefinement.lean)
  constructs the two orders. [NeuralBuckets](LatticeFiltration/NeuralBuckets.lean)
  enumerates all masks and checks the rank buckets.
- [NeuralRefit](LatticeFiltration/NeuralRefit.lean) constructs least-squares
  fits even with dependent columns. `guarded_orders` gives a nested
  path and compares its fit with every fit on the baseline retained set.
  [NeuralCertified.prune](LatticeFiltration/NeuralCertified.lean)
  combines this with the two computed orders at every deletion budget.
- [NeuralTransfer](LatticeFiltration/NeuralTransfer.lean) proves rigidity
  for a uniquely greedy path and a held-out bound conditional on a
  two-sided design comparison. [NeuralCost](LatticeFiltration/NeuralCost.lean)
  counts operations under the paper's stated models. These exclude
  library optimizations, floating-point agreement and prediction accuracy.
- [NeuralWitness](LatticeFiltration/NeuralWitness.lean) checks a four-column
  design, integer price comparisons, a lower bound for weighted minors
  and opposite decisions at the same scores. The Cauchy–Binet formula
  connecting that bound to all sublattices is the written step.
- [NeuralReach](LatticeFiltration/NeuralReach.lean) proves the forward
  and backward test is exact. One nested selector attains every feasible
  flag mask at once. The result requires pointwise safety and exactly the
  two offered orders. The last example evaluates a strict improvement
  over the segment guard. [NeuralCertified.pruneBest](LatticeFiltration/NeuralCertified.lean)
  connects this theorem to the orders and fits computed from sample data.
- [NeuralScan](LatticeFiltration/NeuralScan.lean) connects the rank
  buckets to the cost model. `full_bounds` and `reach_bounds` prove
  two-sided arithmetic and comparison bounds for both dense schedules
  including the requested exports. These are counts of prescribed loops.

### What the algorithm verifies

- [NeuralAlgorithm](LatticeFiltration/NeuralAlgorithm.lean).
  `rank_reduction` keeps the price lower bounds when we retain a minimum
  at every rank. `hull_iff` proves the stack algorithm selects exactly
  the strictly exposed vertices, including removal of collinear
  interiors. `merge_prices` treats ties in independent components.
  `merge_oracle` justifies one minimum-cost merge at fixed total rank.
  Inputs include the log costs and component additivity. The determinant
  recursion and the exact cross-power comparison are justified in prose.
- [NeuralHierarchy](LatticeFiltration/NeuralHierarchy.lean).
  `segment` identifies the acceptance test between common prefix sets.
  `splice_chain`, `splice_le` and `retain` prove nesting, pointwise
  comparison with the baseline and retention of a uniformly winning
  candidate. `score_guarantee` combines the result with individual
  scoring for every rival sublist. Sets are recorded in a common label
  order. Both paths use the same loss function, even for an approximate
  proposal. `splice_reject` and `splice_sharp` give the matching
  lower bound when the two orders disagree through rank eight and
  the stated rank-one and rank-eight loss formulas hold on a
  one-sided interval. The determinant comparison in the chapter
  supplies that interval.
- [NeuralSensitivity](LatticeFiltration/NeuralSensitivity.lean).
  `spectral_separation` proves the ordering, trace, reciprocal trace,
  determinant comparison and loss ratio identities for the two Walsh
  spectra. `transitive_greatest` gives the single-edge test.
  `Blocks.unique` and `selector_separation` use the two quadratic
  inequalities in the chapter, the two constant losses and the ability
  to relabel the worse block as any eight-set. The chapter constructs
  the orthonormal characters and the Gram matrices.

### Theorem hypotheses and results

- **Theorem 1.** [NeuralPruning](LatticeFiltration/NeuralPruning.lean)
  encodes the endpoint comparisons and one-step Schur bounds as
  `Endpoints`. `Layer` supplies coordinate spectral expansions of unit
  diagonal and block spectra in the common band, with total mass equal
  to the score sum. Loss is the inverse spectral moment.
  `price_bounds`, `kantorovich`, `prefix_min`, `Layer.all_budgets`,
  `Layer.score_order` and `Layer.penalized` prove the inequalities.
  [NeuralSharpness](LatticeFiltration/NeuralSharpness.lean) proves
  `Trial.sharp`, an equivalence for any family admitting the indicated
  two single-mode block spectra for each sufficiently small positive
  perturbation in `ThreeBlocks`. The Euclidean realization, full
  polygon equality and semistability argument remain in the chapter.
- **Theorem 2.** [NeuralGap](LatticeFiltration/NeuralGap.lean)
  proves `metric_iff` for the two-vector order bounds and `gap_optimal`
  for the extremum. `gap_formula` accepts nonnegative square roots
  satisfying their defining equations. `score_exchange` and `layer_gap`
  use the spectral model and supplied dual tests. `gap_sharp` needs a
  family realizing arbitrarily close tests. Constructing the dual
  vectors from the layer and realizing the asymptotic family are written
  steps. [NeuralOrthogonal](LatticeFiltration/NeuralOrthogonal.lean)
  proves `all_budgets` with the orthogonal spectral moment identity,
  `threshold_iff_cubic` for the exact maximum and `spectral_exact`
  from trace and increment data. `pair_sharp` and `threshold_necessary`
  use the pair losses and a family approaching the extremal increment.
- **Theorem 3.** [NeuralSigns](LatticeFiltration/NeuralSigns.lean).
  `diagonal_signs` uses diagonal entries, pair minors and products on
  chordless cycles. Deriving these products by determinant expansion
  is external. Given inverse identities and the signed quadratic form,
  `Inverses.support_iff`, `form_iff`, `Inverses.recover_iff` and
  `Inverses.identifiable_iff` give the graph and recovery tests.
  `Inverses.answer_bound` counts binary answers given visible edges
  and a chosen set of free signs anchored in each component.
- **Theorem 4.** [NeuralCalibration](LatticeFiltration/NeuralCalibration.lean).
  `sandwich` and `entry_bounds` use greatest winners and nested
  increment errors. `stable` and `persistence_iff` prove the price
  test, assuming for necessity one allowed perturbation attaining
  both opposite shifts. `refit`, `measured_order` and `measured_fit`
  compare losses given the multiplicative comparisons. `sample_budget`
  checks the last inequality after the fourth-moment calculation and
  Markov bound.
- **Theorem 5.** [NeuralPrecision](LatticeFiltration/NeuralPrecision.lean).
  `threshold_exists` and `optimal_polygon` prove the allocation and
  polygon comparison at all integer ranks from sorted labels, subset
  bounds and equality at the original vertices. `full_polygon` uses
  projected ranks, the semistability bounds and scaling data.
  `precision_lower` and `precision_upper` take the appropriate log
  pivot sums, convex support, deviation and endpoint data. The
  exponential identities and nearest-plane cell calculation are
  separate analytic arguments.

Build and replay these modules from the project root.

```bash
lake build
for module in Algorithm Hierarchy Sensitivity Pruning Sharpness Gap Orthogonal Signs Calibration Precision Cost GroupFlag Refit Transfer Refinement Volume Buckets Reach Scan Witness Certified
do
  lake env leanchecker -v "LatticeFiltration.Neural$module" || exit 1
done
```

Run the [independent Python checks](../doc/neural-compression.md#verification)
separately. No runtime bridge is required.

## CCXXIX — Arithmetic persistence

See the [current verification matrix](../doc/arithmetic-verification.md#current-results),
[Euclidean project](../geometry/README.md) and [chain law](../doc/prime-flags.md).
[MarkedLaw](../geometry/Persistence/MarkedLaw.lean) derives the exact word law for
arbitrary marked stages of a Euclidean lattice. [Factorization](../geometry/Persistence/Factorization.lean)
proves independence for events on local group walks and the survival product.
The original reductions below remain available without Mathlib.

[ArithmeticPersistence](LatticeFiltration/ArithmeticPersistence.lean)
uses the ordered-field model of nested cost increments from
[NeuralCalibration](LatticeFiltration/NeuralCalibration.lean).
The domain, rank laws, original endpoint support, submodularity of
the changed costs and bounds on their increments are supplied.

- `compose` adds two pairs of increment bounds. This gives bounds
  for a composite without assuming that either bound stays sharp.
- `support` includes the endpoints for weak minimization.
  `common_prices` identifies both the closed interval for weak
  minimization and the open interval for unique exposure. The two
  tight increments may come from different members of the family.
- `one_price` uses `NeuralCalibration.persistence_iff` when one
  member attains both bounds. Existence of an exposing price for
  each member then implies existence of one price for all members.
- `determinant_test` normalizes the integer comparison for two
  rational squared covolumes given an exact powered ratio.
  `strict_floor` excludes equality before taking an integer root.
  `maximum_modulus` verifies the cutoff from two bracketing powers.
  `verify_cutoff` proves that comparing the original determinant
  data at two consecutive integers suffices to check the entire
  threshold for that powered ratio.

[CCXXIX](../doc/arithmetic-persistence.md) supplies the geometric
arguments for these hypotheses, including the extreme lattice.
The logarithmic interpretation of the powers, canonical filtration
theory, chain counts, reconstruction and Python implementation remain
outside this model.

```bash
lake build LatticeFiltration.ArithmeticPersistence
lake env leanchecker -v LatticeFiltration.ArithmeticPersistence
```

## CCXXX — Extremal persistence

See the [verification matrix](../doc/extremal-verification.md#changes-since-the-baseline)
and [adaptive comparison](../doc/adaptive-flags.md) for the matrix bijections,
uniform pushforward, geometric inputs and remaining gaps.

[ExtremalPersistence](LatticeFiltration/ExtremalPersistence.lean)
formalizes three implications in the
[flag comparison](../doc/extremal-persistence.md#6-a-uniform-comparison-by-changing-the-random-flag).

- `longest` turns pairwise agreement of eligible prescriptions into
  simultaneous agreement on the required prefixes.
- `rectangle` deduces absence of simultaneous hits from avoidance of
  a forbidden rectangle along the same history.
- `comparison` compares weighted list sums under a supplied
  weight-preserving change and event inclusion.

[AdaptiveFlags.JointEndpoints](LatticeFiltration/AdaptiveFlags.lean)
proves [joint endpoint compression](../doc/extremal-verification.md#joint-endpoint-compression)
for each positive-rank grade. It preserves any weighted sum based on
both coordinate-hit histories and derives the mixed prerequisite rows.
The Gaussian calculation of cumulative incidences remains separate.

The separate [Euclidean project](../geometry/README.md) derives the
four-space bounds, geometric incidence and actual cubic endpoint
comparison. It uses the invertible adaptive changes and uniform history
counts of the root project. Equality for the normalized endpoint law is in
[Maxima](../geometry/Persistence/Maxima.lean). [AmbientMinimum](../geometry/Persistence/AmbientMinimum.lean)
constructs the ambient competitor and compares the survival probabilities
of all old vertices with their equality criterion. Sharp radii and Python
correctness remain open.

```bash
lake build LatticeFiltration.ExtremalPersistence
lake env leanchecker -v LatticeFiltration.ExtremalPersistence
```
