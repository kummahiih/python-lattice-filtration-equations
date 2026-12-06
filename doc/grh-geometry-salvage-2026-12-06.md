# GRH arithmetic geometry salvage — easy cases first (2026-12-06)

[Research neighbors](../neighbors.md) · [Earlier four-paper salvage](four-paper-geometry-salvage-2026-12-05.md)

## Source and scope

Pin: [72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The upstream [README](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md) reports machine verification, not a
completed human review. The readable [guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md)
identifies index/covolume and heights as ingredients in the GRH argument.
We inspected selected Lean definitions and theorem statements, including the
body of `covolume_add_index_nonneg`; we have not independently built the
proof or audited its axioms, theorem dependency closure, or original PDF.
These are candidate classical reconstructions, not claims about RH itself.

Use the existing exact rational matrix and metric machinery; keep arithmetic
certificates, graph expressions and formal proof claims separate. No new
dependency or Mathlib import is planned. The order below is pedagogical, not
the upstream proof order. Proposed chapters are not numbered until accepted.

## Phase 0 — inventory before implementation

- [ ] Compare [degree laws](degree-laws-translation.md), [degree products](degree-products-translation.md),
  [normalized covolume](normalized-covolume-translation.md), [exterior geometry](exterior-geometry.md),
  [module intersections](module-intersection-determinant.md), [slope source audit](slope-source-audit.md),
  and the existing prime/trace and place-concordance modules. Mark every item
  as already implemented, reuse with example, or genuinely missing.
- [ ] Record exact source declaration, assumptions, sign convention,
  scope and license for each accepted translation. Prefer independent small
  derivations and fixtures; do not copy source proof code by default.

Targeted inventory for CX: the existing degree laws expose full-rank index
identities, degree products/exterior geometry cover Gram determinants, and
the prime-two, trace-degree, normalized-covolume and place-concordance
examples are fixed number-field/weighted-place fixtures. None of those
inspected modules implements the nonzero rational prime ledger used here.
The remaining inventory for later phases is still open.

## Phase 1 — why primes balance real size

- [x] Explain the rational product formula with $q=12/35$.
  Implemented in [CX](rational-product-formula.md) with an exact bounded
  factorization certificate, tests and executable documentation; PR #170 CI passed.
  The nonzero valuations are $v_2=2$, $v_3=1$, $v_5=-1$, $v_7=-1$.
  The finite-place factors are $1/4$, $1/3$, $5$, $7$;
  their product is $35/12$. Multiplying by the real absolute value gives 1.
  Verify using fractions, not floating logs. Include negative rational,
  unit, reciprocal, multiplication, and rejection of zero in the
  nonzero valuation/product-formula API. Bounded toy factorization is
  sufficient; no performance claim.
  Source: [`log_product_formula`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L52-L75).
- [x] Ordinary rational height of a reduced fraction
  $a/b$ with positive $b$, namely $\log\max(\lvert a\rvert,b)$.
  Implemented in [CXI](rational-height.md), reusing the CX prime ledger.
  The scalar formula includes zero; its optional nonzero place certificate
  inherits CX's factorization bound. PR #171 CI passed.
  Store the multiplicative height exactly; for $12/35$ it is 35.
  Test inversion for nonzero rationals and submultiplicativity (for example
  $2/3$ times $3/2$ gives height 1). This is a textbook scalar analogue,
  **not** a definition of upstream `HeightLe`, which concerns families
  indexed by primes and embeddings with a common multiplier and budgets.
  Source context: [`HeightLe`, `HeightLe.mul`, `HeightLe.pow`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean).

## Phase 2 — index is a denominator count

- [x] Start with the inclusion $6\mathbb Z\subseteq\mathbb Z$.
  Implemented in [CXII](relative-lattice-height.md), with an independent
  coprimality proof of the diagonal intersection, two typed inclusion maps,
  exact prime-index ledgers and coset-count controls. PR #172 CI passed.
  Index 6, prime exponents 1 at 2 and 3, squared covolume 36.
  Extend to $A=\mathrm{diag}(2,3)$ in $\mathbb Z^2$: index 6,
  Gram determinant 36 and primitive saturation of the image equal to
  the ambient lattice. Reuse existing degree/index code.
- [x] Distinguish inclusion index from clearing a rational family:
  Implemented in [CXIII](denominator-clearing.md): exact rational local
  witnesses, diagonal minimum proof and separate prime budgets, reusing
  CXII's right-hand index. PR #173 CI passed.
  for columns $y=(e_1/2,e_2)$, the correction matrix
  $U=\mathrm{diag}(2,1)$ makes the columns integral.
  The minimal 2-adic determinant loss is 1 (the first coordinate requires
  an even coefficient at 2). A unimodular correction cannot work.
  For $e_1/2$ and $e_2/3$ compare separate primes and direct-sum budgets.
  Test that changing the order of columns does not change the minimal loss;
  test a nonminimal valid witness, a singular matrix, and an invalid witness.
  Source: [`Carries`, `IndexLe`, `IndexLe.sumElim`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L73-L217).
  A supplied rational witness gives an upper bound; do not label it minimal
  unless proved, e.g. by a one-coordinate condition or exact normal form.

## Phase 3 — squared areas and Gram determinant bounds

- [x] Unit square, rectangle, and a tilted pair: columns $(1,0)$ and
  $(1,2)$ have squared lengths 1 and 5, Gram determinant 4, and
  Hadamard bound 5. Show equality for orthogonal columns, strict inequality
  for the tilted pair, and determinant zero for a dependent pair.
  Implemented in [CXIV](gram-bounds.md), reusing exterior geometry for
  independent signed-minor norm checks. PR #174 CI passed.
  Source: [`covolumeLe_of_normSqAt_le`, `CovolumeLe.sumElim`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L316-L348).
- [x] Check the determinant transformation for a rational square correction:
  Implemented in CXIV, including a CXIII denominator witness and a
  rectangular example in a nonorthogonal metric.
  if $Y$ has independent columns and $G$ is positive definite, then
  $\det((YU)^T G(YU))=\det(U)^2\det(Y^TGY)$.
  Use exact squared volumes and distinguish them from actual covolume.
  Include a non-diagonal $U$, a rectangular full-column-rank $Y$, and
  unimodular basis changes. The upstream family convention combines its
  vectors by rows; transpose the coefficient matrix when adapting it.

## Phase 4 — a tiny twisted lattice without automorphic forms

- [x] Use rational coordinates, the identity twist and $T=\mathrm{diag}(1/2,1)$,
  with standard metrics. Implemented in [CXV](rational-twists.md), including
  exact membership, common corrections and diagonal integer intersections;
  PR #175 CI passed. At prime 2 require both $x$ and $Tx$ to have
  2-integral coordinates; at 3 the same condition adds no restriction.
  In integer coordinates the 2-condition means the first coordinate is even.
  The common admissible integer sublattice is generated by $(2,0),(0,1)$,
  index 2. Test a point accepted by identity alone but rejected by the
  intersection, and the difference between allowing and disallowing the
  nontrivial twist at a prime. Clearly separate local $\mathbb Z_{(p)}$
  integrality (rational denominators prime to $p$) from global integrality.
- [x] Add a finite, explicitly supplied family of rational maps where
  existing typed-map and intersection APIs cannot express it. Needed in CXV:
  existing typed lattice maps require integral matrices; the new finite
  rational layer reuses their exact matrix and metric checks. Require
  invertible twists in the first version, verify positive metrics and
  use exact rational valuations. Compare the squared volume factor of
  $T$ ($1/4$) with that of the identity (1); inverse ratio is 4.
  Source: [`TwistedLattice`, `integralVectors`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L105-L152)
  and [`volume_eq_det_adjoint_comp`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L352-L364).
  This is a finite rational model, not the general complex/valuation-ring
  structure. No claim that every rational family satisfies the full
  upstream compatibility hypotheses.

## Phase 5 — the index–covolume inequality in its simplest form

- [x] For independent rational columns $Y=(e_1/2,e_2)$ in standard
  Euclidean space, take $U=\mathrm{diag}(2,1)$ so $YU$ is integral.
  Squared covolume is $1/4$, correction determinant is 2. The exact
  product $\det(Y^TY)\det(U)^2=1$ gives equality in the toy inequality
  $c+2\delta\ge0$, with $c=\log(1/4)$ and $\delta=\log 2$.
  Use $Y=(3e_1/2,e_2)$ for strict inequality (product 9) and the
  identity correction as a rejected certificate. This elementary
  rational statement follows because a nonsingular integer Gram
  determinant is a positive integer; it is not the full upstream theorem.
  Implemented in [CXVI](index-covolume.md), with strict and rejected controls; PR #176 CI passed.
- [x] Derive the prime-by-prime variant from integrality of corrected
  Gram matrices and the rational product formula. Test two independent
  denominators; check that a missing prime invalidates the certificate.
  Implemented in CXVI, with a selected twist and explicit ratio budget.
  Compare with [`norm_det_mul_det_gram_le_one`, `heightLe_pow_mul_det_gram`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L365-L465).
- [x] Only after the preceding examples, read
  [`covolume_add_index_nonneg`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L466-L511).
  Its conclusion is $0\le c+2\delta+n'(b_{\mathrm{short}}+b_{\mathrm{denom}})+b_{\mathrm{volume}}$.
  Record the required injectivity, full independent basis, allowed twist
  per place, auxiliary forms' integrality and norm bounds, and height
  bounds on the auxiliary rescalings and twist-volume ratios. Do not
  erase these premises when proposing a rational specialization.
  Start with no auxiliary vectors and the identity twist; extend only
  when a genuinely verified example satisfies the added premises.
  CXVI records the premises and verifies the no-auxiliary finite rational
  model. General heights and auxiliary-column extensions remain open.

## Geometric integration — before auxiliary-column generalization

- [x] [CXVII](arithmetic-rotation.md): connect LXXXIII geometric turns and XCIII
  finite level structures to CXV twists and CXVI index–covolume budgets.
  Start with the three-four-five rotation, prove the exact coincidence kernel
  for reduced rational planar rotations, and distinguish source and image
  intersections. Tests and executable documentation added; PR #177 CI passed.
- [x] [CXVIII](arithmetic-deformation.md): finite rational linear deformations
  with common congruence kernels via dual HNF, exact local witnesses and
  actual geometric coordinate columns; PR #178 CI passed. Independent shear
  constraints differ from repeated constraints at one prime.
- [x] [CXIX](moire-lattices.md): illustrated rational moiré overlay using the
  arithmetic rotation and common-kernel certificates, exact shared sites and
  a reproducible SVG. PR #179 CI passed on its development base; the
  combined moiré and Markdown compatibility PR #180 passed CI and merged.
- [x] [CXXI](arithmetic-filtration.md): ordered arithmetic compatibility
  filtrations with exact relative indices, quotient labels, typed inclusion
  chains and stagewise canonical slope profiles. The final kernel is order
  independent; intermediate stages need not be. PR #182 passed CI and merged.
- [x] [CXXII](quasicrystal-arithmetic.md): rank-four octagonal parent
  congruence filtrations, fixed-window density ratios and exact symmetry/slope
  profiles with a reproducible figure. PR #183 passed CI and merged. General rank-four twisted
  lattice and canonical solvers remain out of scope.
- [ ] Deferred: checked arithmetic/geometric rewrite examples preserving
  the coordinate maps and relevant quotient labels, not just Gram metrics.
  Defer general symbolic rewrites and auxiliary-vector estimates until
  the equivalence obligations are clear.

## Deferred research

Read [LongForms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L213-L217)
for the lower bound on integral forms and [MainInequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L86-L90)
for its comparison with short independent forms. Do not implement theta
lifts, automorphic forms, Dirichlet L-functions, or a GRH proof pipeline.
Investigate Harder–Narasimhan/slopes only after finding specific pinned
source declarations and mapping their normalizations; the local
positive log-covolume slope convention must not be silently reversed.

## Acceptance gates for each increment

- [ ] One small understandable worked example, an independent exact reference
  calculation and a negative/degenerate control.
- [ ] Unit tests, runnable example and executable documentation if code is
  added. Reuse existing API and add to the library application example index;
  keep the cryptographic paper index separate and preserve numbering.
- [ ] Record which source statements were actually read, which identities
  are independently derived, and which local Lean theorems (if any) were
  built. Lean arithmetic over integers is not a proof of Python execution.
- [ ] Run repository CI (Python 3.10/3.12, docs, example modules, dependency
  checks and Lean) and inspect GitHub math rendering before merge. Report
  unavailable verification. No algorithmic novelty or RH/GRH result claimed.
