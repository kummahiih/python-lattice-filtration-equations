# Research continuation prompt

## Third quality review

**2 January 2027.** Start with the [review handoff](quality-control-third.md#handoff)
and refresh the [open PRs](https://github.com/kummahiih/python-lattice-filtration-equations/pulls).
The [parallel verification proposal](https://github.com/kummahiih/python-lattice-filtration-equations/pull/421)
and [joint endpoint proof](https://github.com/kummahiih/python-lattice-filtration-equations/pull/422)
can be checked separately. For probability replay, distinguish equality
of the endpoints from soundness of any extra attainment certificate.
Keep the same flag at both tests on each interior grade.

## Neural network compression

**1 January 2027.** [CCXXVIII](neural-compression.md) compares
refitted linear layers at equal deletion budgets. The exact supremum
for the coordinate flag, including the [gap dependence](neural-compression.md#how-much-does-a-slope-gap-buy),
already holds when both polygons agree. Keep the second moment,
marked channels, normalization and freedom to refit explicit.

Start with the [runnable benchmark](neural-compression.md#test-the-pruning-algorithm)
and [Lean proof map](../lean/README.md#neural-compression).
The guarded hierarchy preserves the score bound at all budgets.
Changing the proposal to a block approximation preserves that comparison
only because the guard still evaluates the full supplied moment.
The small-instance optimum is a separate benchmark.

The [published paper](https://certxiv.org/abs/certxiv:2701.00007v1) received TCB-0.
The [replay report](https://certxiv.org/objects/verifications/job-f9d866b177b5/RHQDIYPEEDHOICEASQ73BXN75O/report.json) identifies the [verified commit](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58).
See the [claim evidence](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence) and [publication files](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58/publication).
The [pretrained CNN tests](../paper/neural-pruning/README.md)
find no guard improvement on the last convolution of MNIST-8. All nine
segments were rejected. The [two-pass theorem](neural-compression.md#which-improvements-can-coexist)
also rules out every distinct flag prefix in the five stored grouped fits
and the earlier-layer fit, conditional on their recorded comparisons.
A natural next question is how to choose among three or more proposals
when the best reachable masks at different ranks are incompatible. The [rigidity theorem](../lean/LatticeFiltration/NeuralTransfer.lean)
rules out any change to a strictly greedy comparator under a pointwise
guarantee. One-shot scores need not be strictly greedy after the first step.

For a new theorem, fix $K\ge1$ and bound the worst over layers with
$\kappa(Q)\le K$ of the best single ordering's maximum loss ratio
over all positive budgets. [The known bounds](neural-compression.md#a-single-hierarchy-for-every-budget)
are linear in $K$ as it grows. Can one beat the leading constant
from sorting individual scores? Allow the ordering to inspect both
the signed Gram and the outputs. Then restrict the observations using
[the sign test](neural-compression.md#which-observations-suffice).

Alternatively, start from [the polygon allocation](neural-compression.md#spending-precision-on-lattice-directions)
and specify a finite code, a source or bounded target set, and what
the decoder knows. Charge for overload and side information before
comparing with a rate-distortion curve. Check subsequent work and
[primary sources](../neighbors.md#neural-network-compression) first.

## Lattice stages under successive index changes

**1 January 2027.** [CCXXX](extremal-persistence.md) starts at
[PR 410](https://github.com/kummahiih/python-lattice-filtration-equations/pull/410).
Check main and subsequent PRs before choosing another chapter.
The [chain observation](openai-math-neighbors.md#389-which-stages-survive-every-chain),
[CCXXIX](arithmetic-persistence.md) and the [new comparison](extremal-persistence.md#6-a-uniform-comparison-by-changing-the-random-flag)
have different scopes.

For each fixed prime determine $R_p(n)$ up to asymptotic equivalence.
The all-prime lower bound is $6c_2/(5n-4)$, the simplex upper bound
is asymptotic to $(\log_2 n)/(2n)$. The proposed simplex radius is
false, even at rank seven. The [large-prime answer](extremal-persistence.md#9-solving-the-large-prime-optimization)
comes from a sum-zero hyperplane. Its extra one-drop failure is hidden
when $nh_n\ge\log_2 p$. Look for witnesses surviving that masking,
or compare the losses of missing short lines and the gains of higher
sections. Preserve dependence of both tests of an interior grade.
Check the [exact examples](../research/extremal_persistence.py),
[probability certificates](extremal-persistence.md#10-exact-probability-certificates)
and [references](../neighbors.md#extremal-geometry-of-arithmetic-persistence).

For arbitrary semistable shapes keep both endpoint histories on the
same flag. [The recurrence](arithmetic-persistence.md#two-exact-recurrences)
and [direct check](../research/arithmetic_persistence.py) count actual
chains with extra stages allowed. Repeated primes need compatible lift
data. For implementation work, keep [arithmetic replay](arithmetic-persistence.md#10-exact-certificates),
[geometric reconstruction](arithmetic-persistence.md#11-incremental-computation)
and the [Lean hypotheses](../lean/README.md#ccxxix--arithmetic-persistence)
separate. No timing improvement has been established.

## Which observations determine a canonical filtration?

**31 December 2026.** The [four papers and their verification records](research-directions.md#papers-and-verification)
now cover the polygon comparison, the test for a forced stage, compatibility
over a prime field and the [shortest price lists](structural-recovery.md#prices-for-a-forced-stage).
Keep the distinction between describing all compatible pairs and exposing
a stage in each realization. The [same example](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=22)
requires 81 rectangles and only two prices.

For further work, choose one of the following general questions.

- **Compatibility.** Fix a prime $p$. Among all finite matroids
  representable over $\mathbb F_p$ and cuts of connectivity three,
  determine the largest possible minimum rectangle cover of the
  compatibility relation. Does restricting to rank three on both
  the restriction and the dual of the contraction preserve that
  maximum? Start with [§16](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=23)
  and the [sharp result at connectivity two](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=9).
- **Prices.** Fix the boundary order $h$. For all dimensions, realizable
  labeled tables and forced proper coordinate stages with that boundary
  order in the standard metric, how large can the shortest list be?
  Compare the [general upper bound](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=3)
  with what the geometry can actually realize. Separate strict exposure
  from [optimal clearance](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=19).

Begin with a quantified theorem and a proof strategy. Check subsequent
work on main. Use examples to decide specific implications, then return
to a proof or a replacement theorem for an infinite class.

### Earlier checkpoint on common stages

**30 December 2026.** [Overarching question and proofs](structural-recovery.md)
· [Primary literature](../neighbors.md#recovering-a-filtration-from-observations)
· [Forcing criterion](structural-recovery.md#6-which-stages-do-all-compatible-lattices-share)

Begin with a quantified theorem candidate and a proof strategy.
Check subsequent work on main. Keep the distinction between reproducing
the polygon of one cost and identifying the stages common to every
cost consistent with the readings. The former has an exact criterion
in §2. Section 3 shows why no fixed collection missing even one
domain can identify the chain for every submodular cost.

Seek a criterion for the common stages of all finite-index lattices
in the standard coordinate frame consistent with the given section
costs. Start in arbitrary dimension. Can the readings alone bound
the difference between the coordinate and full polygons tightly
enough to apply the certificate in §2? Treat exact readings first,
then bounded error. Separate necessary conditions, sufficient
certificates and equivalences. State which hypotheses the proofs use.

If a claim fails, identify the mechanism and prove the strongest
replacement for an entire class. Use an example only to settle a
specific implication, then return to the general proof. Leave searches
for small supports, implementation and formalization for separate work.

### Excess entropy and observation lattices

**30 December 2026.** [Observation model](research-directions.md#excess-entropy-and-canonical-filtrations-of-observation-lattices)
· [Thesis and related sources](../neighbors.md#excess-entropy-and-observation-lattices)
· [Integer score lattices](record-torsion.md)

Start with [published v2](https://certxiv.org/abs/certxiv:2612.00225v2), [Chapter CCXXVI](coordinate-excess-entropy.md)
and the [Lean proof scope](../paper/README.md#coordinate-excess-entropy-and-the-canonical-filtration-of-a-euclidean-lattice).
The quotient defects bound the gap for a given lattice. Two lattices
can have identical labeled readings and different gaps. For the next
step, specify which inputs a proposed certificate actually uses.

Use the [hidden-coset comparison](structural-recovery.md#5-when-predictive-information-measures-a-lattice-section)
as the information-theoretic specialization. Separate the raw
fixed-size optima from the concave majorant, and arbitrary views
from windows in a specified order. Say whether a reading supplies
a scalar entropy or a full law. State what assumptions on the source
could overcome the impossibility result for scalar readings.

## Checking the two final comparisons

**29 December 2026.** Start with [published v2](https://certxiv.org/abs/certxiv:2612.00210v2),
the [updated manuscript](../paper/selected-rank/README.md) and the
[proof comparison](../research/upstream/editions.md). The
[full checks](../research/upstream/selected-replay.md#full-checks-in-the-verification-project)
resolve the build questions in the 28 December checkpoints below.
Both replacements reached `Main`, including the readable proof without
the seven sign lemmas. A separate job checked the stronger selection
argument on the original readable Poincaré maps. These results concern
the verification project's sources at the revisions listed there.

Recheck subsequent research before continuing.
For earlier stopping, extract the unrounded lower bounds with an arbitrary
independent family as input before changing the rank threshold.
The [weighted completion bound](gram-floor.md#paying-directly-for-missing-directions)
handles the scalar step.

The earlier checkpoints record the questions as they stood at
[main after PR #388](https://github.com/kummahiih/python-lattice-filtration-equations/commit/5752632c115ebc28d56f852f726788a3ed7acf9b)
and at previous revisions.

## The selected rank and common obstruction classes

**28 December 2026.** [CCXXV](gram-floor.md) starts at
[`38bbea0`](https://github.com/kummahiih/python-lattice-filtration-equations/commit/38bbea0c71691f1eaafcea88691078a188e2c9d2)
after [PR #387](https://github.com/kummahiih/python-lattice-filtration-equations/pull/387).
Check later main and PRs, both [Lean editions](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
and the [primary references](../neighbors.md#the-selected-rank-and-common-classes)
before continuing. Preserve the distinction between the local build,
the reduced replay and the [full imports](../lean/README.md#ccxxv--selected-rank-and-sign-kernels).

1. Run `research/upstream/check-full.sh /path/to/grh-lean/grh --application`
   with the pinned Mathlib cache and adequate memory. Check the
   actual normalized maps in `Poincare.lean`, including all instances
   and the trivial lift. Replay the kernel and check axioms. Then try
   deleting the [seven sign lemmas](gram-floor.md#which-estimates-disappear)
   in an isolated checkout. Does the complete endgame still build?
   Port just the span-restricted determinant comparison to compact first.
2. Can [the completion test](gram-floor.md#paying-directly-for-missing-directions)
   replace both stopping and rounding in a single selection lemma?
   Keep the cost before rounding in each edition. Check what happens
   when a block jumps across the stopping boundary.
3. At a charged prime, test three translates in **different** parabolic
   cosets. Does a nonzero relation in the quotient force a new flag
   coincidence? Inside the [exceptional subgroup](frame-separation.md),
   separate scalar actions and the middle block. Look for an actual
   shared class with positive rank gain and a positive minimal cost
   at an embedding governing the uniform allowance. Pairwise zero
   intersections alone do not control the cost of a long list.
4. Formalize [the sign kernels](involution-cost.md) for a valuation
   ring, including the defect at two. Can a canonical stage detect
   movement more cheaply than computing the whole coefficient kernel?
   A preserved rank profile alone is insufficient.
5. In readable A try the [explicit loss](gram-floor.md#rounding-and-the-determinant-are-different-charges)
   before trying sharper prime sums. Keep the original witnesses
   on each branch. Compact already uses the opposite rounding.

## Rank and relative index

**28 December 2026.** [CCXXIV](shared-obstructions.md) starts at
`6500e8a` after [PR #386](https://github.com/kummahiih/python-lattice-filtration-equations/pull/386).
The two editions at [`72fead1`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
and Rubinstein v1.5.15 are the comparison points. Check for newer
work before continuing.

1. Replay [the external Lean proof](../lean/README.md#ccxxiv--shared-obstructions)
   with the full import. Supply the one-step premise by taking a
   basis of short images in the quotient. Compare the resulting
   proof with both versions of `star_inequality`.
2. Compute the local images modulo previously paid vectors at a
   marked prime. Uniformity over embeddings can destroy submodularity.
   Can the [degree and Hecke estimates](index-allowance.md) be ported
   independently of any shared denominators?
3. Try to bound mean intersection dimension for the
   [projector correction](projection-defect.md). For
   [simultaneous fixers](fixer-audit.md), separate the exact
   one-place identity from the conditional arithmetic constants.
   Check the proposed extraction inside the readable development.

## Primitive slopes and what a row can miss

**28 December 2026.** [CCXXIII](primitive-slopes.md) starts at
`16a34e9` after [PR #385](https://github.com/kummahiih/python-lattice-filtration-equations/pull/385).
Check subsequent main and PRs before reusing this checkpoint.

1. For period 90 and width five the unrestricted scan still stops
   at 20 billion. The exact windows now exclude denominators through
   14 up to one trillion, hence through two at period 630. Can the
   signed short divisor sum rule out a second hit given the first?
   Relate the [large-fiber tail](large-fibers.md) to the full second
   moment. The $3/2$ moment alone leaves room for a single large list.
2. On row 3, every live failure divides three times the gcd of the
   two indices. Omitting an odd $M$ gives a menu through $3M$.
   Test whether failures are cofinal under odd divisibility, especially
   at 15 and 105. Distinguish the [individual tie test](tied-endpoints.md)
   from simultaneous ties. Find a useful effective row bound without
   enumerating the inverse. Account for the cost of inversion.
3. [Three readings](record-torsion.md) now give direct minima of 16 for
   torsion, 24 for odd torsion and 28 for two nonunit factors. Can the
   overlap count handle three independent parity relations? Determine
   the minimum for a cyclic group of order four and improve the
   $12k+5$ bound for $k$ additions.
   Can the contracted graph calculation avoid all block subsets?
   The 21-record minimum for equal histograms concerns finite quotients.
4. [Audit §§6–8](overlap-audit.md#6-a-finite-budget-for-random-subspaces)
   use a trace potential and simultaneous stabilizers at distinct places.
   Check the two unrounded factors and the sharper frame mass comparison
   in upstream Lean before relying on the conditional arithmetic bound.
   Seek simultaneous estimates for several vectors at the same place.

## Short separators and integer targets

**28 December 2026.** [CCXXII](short-separators.md) follows the merge of
[PR #384](https://github.com/kummahiih/python-lattice-filtration-equations/pull/384)
at `55aa713`. Check later main and PRs before using the bounds below.

1. The aligned period-90 search covers all slopes through 20 billion
   and reduced denominators through seven up to one trillion. A
   period-630 hit gives a period-90 hit with slope divided by seven.
   Can short sums of divisor counts and the square parity test bound
   repeated slopes **without** an endpoint limit? The earlier paper
   bounds ambiguous states. Can a short-interval estimate improve the
   new bound for unresolved pairs within large fibers?
2. [Finite menus](observation-decisions.md#when-does-a-finite-menu-exist)
   are equivalent to an odd modulus missing from all common divisors
   of colliding row-3 indices. Try 105. Requiring a tied follow-up
   is stronger. Can one give an effective sub-square-root bound with
   small constants? Separate the cost of inversion from the row price.
   Keep the four-point fiber at $1/310$ as a control.
3. [Integer sums](record-torsion.md) give 16 and 24 as the
   computer-assisted minima for any torsion and odd torsion respectively.
   Can one prove them without enumeration? What is the least support
   for two nonunit factors? Compare actual canonical stages as well
   as groups, including cases with identical subrecord histograms.
4. [Audit §4](overlap-audit.md#4-what-the-arithmetic-adds) gives a
   conditional translate bound. Verify the stronger parameters through
   the two upstream estimates in their original Lean types. The local
   finite rational averaging proofs do not check them. Test the
   simultaneous stabilizers in §5 for the actual arithmetic frames.

## Cutoff recovery

**28 December 2026.** [CCXXI](cutoff-recovery.md) proves a two-query
rule on the entire range from 9. If the second row has to come from
a fixed menu, the answer can change.

1. For rows 3, 5, 7 and 9 together, search for repeated values of
   $E(630k+r)/k$ with $r=0,1,2$. Can one rule them out? First try
   rows 5 and 9 with 90 in place of 630 and remainders 0 through 4.
   The [larger examples](cutoff-recovery.md#further-witnesses-beyond-one-million)
   rule out the other five fixed pairs. Use the denominator bound there
   and check that a search recovers the known collisions.
2. Bound the smallest sufficient second row after a row-3 tie. Does
   some finite menu always contain a separator? Compare the guarantee
   of a tie with unrestricted exact pairs. Try rounded data separately.
3. For [observation lattices](observation-lattices.md), characterize
   which joint integer targets are sums of functions of proper
   subrecords for three readings. The sixteen-state example has index
   two. Can a small example have odd torsion or more than one
   nontrivial invariant factor?
   Distinguish the metric of the fiber indicators from the arrival axes.
4. For the [translate argument](overlap-audit.md), formalize the
   conditional expectation step. Test which arithmetic hypotheses
   can exclude the scaled inclusion example before seeking a smaller
   leading constant.

## Information from overlaps

**28 December 2026.** [The general direction](overlap-information.md)
follows [CCXX](orbit-overlap.md). For the 7,040 minimal supports at
radii (7, 3), one triple count at shifts 0, 3 and 6 resolves the only
pair record with two ranks. At (7, 4), group by pair record before
enumerating ambiguous pairs. Compare a fixed list of triples with a
list chosen after seeing the record. Save a witness for each failed
choice. Test rank and residue multiplicities separately.

For the [two proof applications](../neighbors.md#information-from-overlaps),
the next check is to formalize restriction of the spread estimate on
subspaces and the weighted incidence identity over finite fields.
Keep the external hypotheses explicit.

## Period overlaps and RH

**27 December 2026.** [CCXX](orbit-overlap.md) follows the sieve and
RH chapters from main at [PR #381](https://github.com/kummahiih/python-lattice-filtration-equations/pull/381).
Its two minimal supports at phase radius three have identical period
overlaps and distinct ranks. Determine which triple intersections
separate the possible residue multiplicities at higher radii. Compare
against the full [CCIX census](quantum-supports.md) before assuming a
bound remains sharp. Keep the [external RH arguments](../neighbors.md#sieve-overlap-and-two-rh-arguments)
separate from the finite checks.

## Extremal attachments

**24 December 2026.** [CCXIX](planar-attachment.md) starts at main
`77b71e835c0d583491f7694215c7b8158d918127` after
[PR #374](https://github.com/kummahiih/python-lattice-filtration-equations/pull/374)
and [DSP III, PR #375](https://github.com/kummahiih/python-lattice-filtration-equations/pull/375).
[PR #376](https://github.com/kummahiih/python-lattice-filtration-equations/pull/376)
developed DSP IV in parallel. Keep the independent
[DSP V and VI handoff](#dsp-vi-priorities) separate from planar geometry. Check subsequent main, PRs and CI before assigning numbers.

**Proposed geometry chapter — when does one attachment minimize both errors?**

1. Hold the canonical planar grade semistable, first with equal
   diagonal entries 2, mixed entry between −1 and 0, and squared
   spacing 4. At the square the simultaneous half shift minimizes
   both. At the triangular endpoint the three half periods minimize
   covering and the two hole classes minimize mean. Determine the
   transition parameters, including ties. Test whether the mean
   minimizer moves before the half period loses local optimality.
2. Start from the [continuous chamber proof](planar-attachment.md#7-extremal-translations).
   Derive all feasibility walls from labeled line pairs. Compare
   stationary points, boundaries and intersections of competing
   covering values. Distinguish real optima from the rational torsion
   classes that the API represents. The minimizing sets for the mean
   are independent of spacing throughout the crossing regime. Test
   whether covering shares that property.
3. Prove reusable cleared polynomial sign and subdivision lemmas in
   Lean before finalizing a certificate. Recheck [the proof limits](../lean/README.md#ccxix--planar-attachments).
   Use independent bisectors and tetrahedra, typed transport of the
   optimum sets, and equal graphs with different actions. Preserve
   all CI jobs, rendering checks, dependency pins and DSP numbering.
4. Only after resolving the planar optimization consider the reversed
   grades or three lines. In higher rank the crossing criterion still
   applies. Supply a covering hypothesis explicitly. Semistability
   alone does not give the planar radius estimate in general.

## Planar cells and the next layer

**24 December 2026.** [CCXVIII](planar-voronoi.md) starts at main
`545e87a18648b6bc2dfea320c6bdbbc6a33c0715` after
[PR #373](https://github.com/kummahiih/python-lattice-filtration-equations/pull/373)
on the parallel [DSP II](filter-equations.md) track. Inspect later
commits, PRs and CI before assigning a number. Preserve DSP numbering.

The index-eight half shift preserves adapted bases and projected metrics
but lowers both squared covering radius and mean error. In rank two
either equality with the projected product forces orthogonal integral
splitting. The [rank-three counterexample](planar-voronoi.md#7-a-sharp-limitation-in-rank-three)
separates the two equality tests. The
[Lean scope](../lean/README.md#ccxviii--planar-voronoi-cells) records the
finite results. The geometric comparison is a written proof.

**Completed in [CCXIX](planar-attachment.md).** Original proposal for a planar canonical grade followed by a line.

1. Start with the triangular plane, squared layer spacing 4 and offset
   one third of the first generator plus two thirds of the second.
   Reproduce the proper canonical plane, nonintegral orthogonal lift
   and squared radius 5/3. Check the predicted mean 131/216 independently
   before relying on it. Contrast the product mean 11/18.
2. Prove a two-layer reduction first. Let H be squared spacing. Bound the
   squared radius of a semistable planar grade strictly below H by its
   reduced Gram and slope inequality. For normalized height s between
   0 and 1 and planar squared distances A and B to the two translated
   layers, compare A + Hs² with B + H(1−s)². Prove other layers cannot
   win. Derive the crossing and integrate in height. Test the proposed
   correction to product mean, the torus average of (A−B)² divided by 4H.
   Characterize radius equality by differences of deep-hole classes.
3. Prove cleared polynomial and subdivision identities in Lean. On the
   overlap of two translated polygons A−B is affine. Use the existing
   planar edge moments and prove completeness of the finite translate
   list. Check against independent exact three-dimensional examples,
   direct closest points, rational translations, basis changes and
   degenerate overlaps. Compare typed maps on the section and quotient.
4. Only then consider the reversed grade order and three successive
   lines. Keep analytic deformation estimates and record searches
   separate. Follow AGENTS.md, run the full workflow and inspect
   GitHub rendering on the exact branch. Do not merge without approval.

## Local degrees and adapted filtrations · 24 December 2026

[CCXVII](local-degrees.md) starts at main `aead4c9a65bc072244c22520748d9971ff150277`
(after [PR #369](https://github.com/kummahiih/python-lattice-filtration-equations/pull/369)).
It proves finite signed exponent ledgers and weighted homothety in Lean,
with exact HNF, finite primary glue and projected-volume checks in Python.
Equal inherited degree and determinant profiles do not certify canonical
flags. The upstream real filtration pairing and its comparison theorem
remain external. Recheck main and later PRs before assigning the next
chapter number.

[Section 9](shifted-sections.md) extends the merged
[PR #370](https://github.com/kummahiih/python-lattice-filtration-equations/pull/370)
from main `b442fdde0d34ba5f039bfb5517dbf1becf7214b7` after the parallel
[DSP I](sampled-filter.md) chapter. Adjacent shifted sums detect
simultaneous Smith adaptation. The arithmetic certificate survives
changes of metric. Canonical flags need their own geometric check.

**Completed in [CCXVIII](planar-voronoi.md).** Original handoff for nonorthogonal covering and quantization

1. Read the primary sources and proof limits in the [coverage map](lean-lattice-coverage.md).
   Start with the existing [packing/covering](packing-covering.md),
   [quantization](quantization.md), [cell concentration](cell-concentration.md)
   and [Gauss reduction](matrix-gauss.md) models. Reproduce the 24
   scaled D4 contacts as an independent shell reference; do not infer
   covering or second moments from contacts alone.
2. First prove reusable Lean identities for oriented polygon areas and
   quadratic moments of rational triangles (or cone triangles), with
   exact assumptions about triangulation and positive metric. Separate
   finite summation from the written integration theorem. Do not import
   Mathlib or update the toolchain.
3. In a Gauss-reduced rational planar Gram chart, derive a finite
   halfspace certificate for the actual Voronoi polygon, including a
   proof that omitted lattice inequalities are redundant. Compute
   vertices, area, covering radius squared, and the integral of the
   squared norm by independent triangulations and exact determinants.
   Check the area against the fundamental covolume (coordinate area
   times the metric volume factor). Test the square and triangular
   cases, a near-rectangular skew family, scaling, and unimodular
   chart changes; reject insufficient facet sets.
4. Keep packing radius, covering radius, and normalized second moment
   separate. Compare canonical flags and quotient geometry, including
   equal rank/degree profiles with distinct cells. A typed chart isometry
   must transport actual vertices and facets; a graph or face-count
   equality does not prove a metric isometry.
   Prioritize the [index-eight planes](shifted-sections.md#96-identical-arithmetic-different-canonical-flags)
   with shear 0 and 2 in the metric with diagonal 2 and 7. Both have
   the same shifted defect lengths and inherited projected determinants.
   Use the rectangular cell as a reference. Decide how the shear changes
   the active bisectors, farthest vertices and mean squared error.
   Compare the full cell with the product of inherited quotient cells
   and check whether the canonical line disappears at a change of facets.
5. Document exact scope, negative controls and limits. Defer
   high-dimensional Voronoi records, global density bounds and analytic
   energy estimates. Work on a new branch, run all CI and inspect
   rendered mathematics; do not merge without authorization.

## Finite glue extension · 24 December 2026

[CCXVI](glue-extension.md) starts at main after
[PR #366](https://github.com/kummahiih/python-lattice-filtration-equations/pull/366).
It proves the denominator-cleared quotient preimage, transport and
rescaling lemmas in Lean. Exact Python tests compare finite groups
with direct basis transport in both directions. Equal index and
canonical rank profiles can coexist with different stabilizers.
At denominator six the two local transporter sets can both be
nonempty with empty intersection. Cooke's field-specific proofs and
exact-count archives remain external.

**Completed priority — local degree changes and adapted filtrations at one prime.** See [CCXVII](local-degrees.md). Original handoff:

1. Read the original [Alpöge release](https://math.mit.edu/~drew/alpoge-anon-claude/release/)
   and the pinned [Sernau filtration pairing](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean)
   and quotient-volume results. Record the actual hypotheses (valued
   order lattice and real filtrations) separately from our finite
   Euclidean example, including which statements the source checks.
2. In one adapted integral basis use two lists of integer jumps at
   one prime. Derive the cumulative and graded local index laws,
   including equal jumps, unequal jumps, negative *relative* shifts,
   and our degree sign and squared-volume factor. Formalize the
   telescoping law and composition invariance before implementing.
3. Reuse [one-prime flags](one-prime-flags.md), [relative heights](relative-lattice-height.md)
   and CCXVI's stage glue intersections. Compare indices of
   intersection/sum and actual projected grade determinants; include
   two flags whose ranks agree but attachment differs and a
   non-simultaneously-adapted control. Check when semistability and
   strict slope ordering survive rather than assume the flag is canonical.
4. Use typed path equality to check the composition of local changes;
   distinguish local degree or index equality from equality of the
   filtered maps, and from extension of an isometry at all primes.
   Document exact limitations and independent reference checks.
5. Only then proceed to nonorthogonal planar Voronoi covering and
   quantization. No global density or number-field claim here.

## Parallel direction — sampled systems and digital filters

[DSP I](sampled-filter.md) starts from a zero-state RC filter with
piecewise constant input and exact rational pole. Read the
[sources](../neighbors.md#sampled-systems-and-digital-filters),
[Lean scope](../lean/README.md#dsp-i--sampled-filters) and
[experiment list](examples/sampled-systems.md#next-experiments).
Keep the time grid, state coordinates and port metric distinct.

[DSP II](filter-equations.md) follows [PR #371](https://github.com/kummahiih/python-lattice-filtration-equations/pull/371).
In this parallel sequence make category equations the mathematical
object. A proposed construction should answer a question about their
solutions, factorization, semantics, invariants or expressive power.
Compare [the pinned operators with other theories](filter-equation-neighbors.md)
and read the [Lean scope](../lean/README.md#dsp-ii--filter-equations).
Keep connection equality, contextual substitution, typed signal maps,
observation, grid transport and canonical flags separate. DSP II
solves the two-section endpoint question for post-update timing.

[DSP III](stream-equations.md) follows [PR #373](https://github.com/kummahiih/python-lattice-filtration-equations/pull/373)
at `545e87a`. In the scalar-input rational linear model the eventual
first pivot must occur as the constant term of an accepted polynomial.
A finite boundary ideal then recovers every arithmetic test. See the
[proof scope](../lean/README.md#dsp-iii--one-category-equation-for-every-record-length)
and [literature](stream-equation-neighbors.md). A bounded number of
registers fitting each finite window is insufficient.

[DSP IV](arithmetic-rewrites.md) starts at main `77b71e8` following
[PR #375](https://github.com/kummahiih/python-lattice-filtration-equations/pull/375)
and independent CCXVIII [PR #374](https://github.com/kummahiih/python-lattice-filtration-equations/pull/374).
The principal results are the prime-local sort and endpoint-domain
join theorems, disconnected integral endpoints (three labels), a
necessary detour (four labels), cut/shortest path certificates and
incomparable path lattices of equal index. Lean proves the guarded
composition and cut lemmas; the localization and search optimality
arguments are written, with independent exact circuit checks.
Inspect main, PRs and CI before further work.

### DSP VI priorities

[DSP V](block-inverse.md) starts at `f1b0873` after
[DSP IV, PR #376](https://github.com/kummahiih/python-lattice-filtration-equations/pull/376)
and independent [CCXIX, PR #377](https://github.com/kummahiih/python-lattice-filtration-equations/pull/377).
Both main runs [51614931475](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/51614931475)
and [51614851890](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/51614851890)
passed. Recheck current branches and exact commits before continuing.
Keep the upstream pin. See the [Lean scope](../lean/README.md#dsp-v--multiple-inputs)
and [hypothesis ledger](block-inverse.md#6-which-questions-have-been-settled).

1. Determine the minimum arithmetic state for a polynomial basis
   and boundary. [Output mixing](block-characters.md) already gives
   simultaneous minimum width for any register minimizer. It leaves
   the value of the register minimum unknown. Test the
   [essential pole and boundary lower bounds](block-equations.md)
   on coupled examples with overlapping primes. Find a matching
   construction or a certified gap.
2. Compare lifted clocks under held inputs, subsampling and hidden
   internal connections. Compute how first projections, residual
   groups, poles and restart certificates transform. Keep the
   changing-pole DSP I problem and quantization for separate work
   if needed.
3. For later chapters minimize the cost of [nested additive
   rewrites](additive-rewrites.md). A maximum domain need not
   have a cheapest derivation. Track independent input splitting,
   synchrony, metric and canonical flags. Investigate extraction
   across several observable charts and hidden-state families.
4. Strengthen the Lean bridge from polynomial relations to the
   residual transition and from finite duality to generator lifting.
   Keep external results, local Lean, written proofs and exact Python
   oracles separate. Use the existing dependency policy.

**DSP V starting questions retained for comparison.**

1. Start with fixed-clock rational observable state-space
   realizations in common coordinates. Determine when a forced state
   map exists, and what replaces the swap valuation sort for integral
   basis changes. Keep nonobservable states and integral reachable
   modules separate. Seek a counterexample to a general join theorem.
2. Build small two-input rational matrix transfers using actual
   upstream terms with ordered interfaces. Derive a finite
   polynomial-matrix presentation of the accepted input module, not
   just a numerical transfer denominator. Compare joint ideals,
   saturation, boundary corrections and chronological pivots against
   exact finite congruence kernels. Check the scalar principal-generator
   assumptions before generalizing DSP III.
3. Investigate minimum number of observation channels versus registers
   and nonprincipal module obstructions. Formalize the reusable
   finite pairing and composition lemmas before finalizing Python.
4. Extend guarded extraction only with a precise context and
   observation type. Test e-class merging against the DSP IV cut
   and unequal domains; compare cost of one route, sum decomposition
   and parallel execution. Preserve metrics and canonical flags only
   where explicitly certified. Defer clock refinements to DSP VI.

**Completed DSP III priority — original questions.**

1. Start with one rational input, zero prehistory, unit delay and
   integral tests on every output tick. Reproduce the [fixed-length
   synthesis](delay-filtration.md) and its isometric counterexample.
   Write down the exact compatibility condition under adding a leading
   zero. Determine what stronger hypotheses guarantee one finite
   realization at every horizon.
2. First prove in Lean the finite dual pairing or a denominator-cleared
   substitute and the adjoint shift law. The current generator lifting
   proof assumes the quotient generators are supplied. Then compare
   Smith lifts with independently enumerated characters and lower
   bounds on channel count. Keep the existing dependency policy.
3. For transfers with a common polynomial denominator, track the
   index correction as the horizon grows. Test eventual stabilization
   for coprime data against a common-factor control. Compare the
   fixed-horizon order search with the uniform precedence criterion
   and characterize the first failing length.
4. Ask how much state a minimum-channel design requires. Compare
   ordinary reachable groups, integral reachable states and admissible
   inputs. Include a repeated pole, changing clock and one observation
   hiding a carry. See [later experiments](examples/sampled-systems.md#next-experiments).

The primary research sequence continues independently.

## Full sections and index · 24 December 2026

[CCXV](full-sections.md) continues [CCXIV](tensor-grades.md) from
[PR #365](https://github.com/kummahiih/python-lattice-filtration-equations/pull/365).
The sum of two full sections can have finite index in the join.
The [Lean proof](../lean/README.md#ccxv--full-sections) counts cosets
and derives the squared-index factor. The executable chapter separates
projection from index, gives a sharp bound on score deficits and shows
that changing the integral lattice can reverse the canonical order.

**Completed priority — extension of block isometries through glue.** See [CCXVI](glue-extension.md). Original handoff: Start
with [joint projectors](joint-projectors.md), the [coverage map](lean-lattice-coverage.md#what-to-process-next)
and Cooke's [claim map](https://github.com/kmcooke22/Paper-B-Lean/blob/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/CLAIMS.md).
Keep the log-unit counting theorem external.

1. For a supplied isometry of two block sums, choose a common positive
   denominator clearing both enlargements. In Lean, model each enlargement
   as the inverse image of a subgroup of the block sum modulo that
   denominator, after scaling. Prove that the rational extension carries
   one enlargement **onto** the other exactly when the induced map takes
   the source subgroup onto the target. State the integrality, inverse
   and metric hypotheses separately.
2. Compare the finite test with direct integral basis transport in both
   directions. In the square enlarged by half the first axis, accept a
   sign flip and reject a swap. Accept the swap with the other enlargement
   as target. Check the index against the subgroup order, then vary the
   common denominator. A matching order alone cannot identify the subgroup.
3. Only then proceed to [adapted degrees at one prime](one-prime-flags.md),
   followed by the triangular Voronoi cell in the [research order recorded on 24 December](https://github.com/kummahiih/python-lattice-filtration-equations/blob/b8ab0d6854221730b5214570f8f7f81ec9a939ea/README.md#research-directions).

## Tensor filtrations · 24 December 2026

[CCXIV](tensor-grades.md) computes the jumps from supplied quotient
ranks and squared covolumes. A rank-six block and a rank-one block
enter together. Two nonorthogonal tensor examples then separate the
determinant calculation from the semistability check.

[CCXV](full-sections.md) takes up the two plane comparisons and
adds a shared axis.

## Tensor products of sieve probability roots · 23 December 2026

[CCXIII](sieve-tensors.md) recovers the bits of independent marked
rows from the one-letter neighbors of the last word. On independent
event coordinates, the two-factor jump lattice requires an integral
joint period mean in addition to its row and column tests. Restricting
every factor to the same event gives free early classes followed by
a shorter CXCV tower determined by the two largest depths.

Next try observations at the same cutoff in different rows. Odd
arrivals give equal valuation classes at a shared jump time, but the
weights now count tuples of simultaneous events. Test whether those
weights still dominate their tails before applying the flag recurrence.
Keep the jump of a product separate from the product of jumps.

## Tensor cancellation · 23 December 2026

[CCXII](tensor-cancellation.md) proves by induction that a marked
diagonal tensor order is possible exactly when every balanced list
of weakly forward comparisons consists of ties. The Lean theorem
`tensor_iff` allows arbitrary finite label sets, repeated comparisons
and shared endpoints. The general marker equation handles them all.
On 4×5, 276 equations suffice. Exactly 28 strict orders require six
comparisons, or 2,016 when ties are allowed.

With d independent factor steps, linear algebra bounds the number
of distinct comparisons by d + 1 and their multiplicities by d factorial.
Try to formalize this bound in Lean and sharpen it using the special
form of the comparison vectors.

On 5×5, compare [Ng's patterns](../neighbors.md#tensor-products-of-lattices-and-their-filtrations)
with the disjoint masks used here. Look for an order that requires
repeated comparisons or shared endpoints. Count distinct comparisons
separately from multiplicities and compare the number of relabeled
views needed for the two graph constructions.

## Tensor subgrids · 23 December 2026

[CCXI](tensor-subgrids.md) answers the fourth-column question. All
3×3 restrictions can pass while four arrows give a contradiction.
On 4×4 even all eight single deletions can pass. The census includes
ties and supplies an integer construction or balanced comparisons
for every table. For a next experiment, investigate which larger
tables require more than four comparisons. Keep the number of
comparisons separate from the number of rows and columns they use.

## Tensor stages · 23 December 2026

[CCX](tensor-filters.md) characterizes the possible individual stages
of two marked diagonal factors by one category equation. With three
strict levels per factor, 139 of the 197 candidate flags occur, including
ties. Each rejection has a three-comparison witness. For a next experiment,
try a fourth column and check whether testing every three-column
restriction suffices. Keep candidate flags separate from the individual
stage sets and require exact metric witnesses or explicit contradictions.

## Rounded counts as category roots · 21 December 2026

[CCII](rounded-roots.md) lists all bounded populations and counts
consistent with marked stages and rounded probability roots.
[CCIII](count-equations.md) turns the distinct vectors into category
roots. Direct threshold bits work for up to two blocks. Three blocks
can force an impossible median. Signed changes along a word handle
every finite list. [Next question](../research/questions.md#can-we-build-the-equation-before-listing-the-counts)

## Recovering counts · 21 December 2026

[CCI](population-counts.md) recovers the smallest compatible population
from exact roots and checks one marked block to determine the scale.
At cutoff 12 and arrival 3, the least population is 23 and the squared
quotient covolume selects 46. The [next question](../research/questions.md#what-if-the-probability-roots-are-rounded)
asks which possibilities survive rounding under a known population bound.

## A filtration in one word · 21 December 2026

[CC](filtration-words.md) starts with two five-letter words. Find
their legal cuts. Treat each missing label in a solution as a separate
outcome. This gives a diagonal probability lattice with exactly the
marked stages we started with. Use the complete comparison graph for
subtraction between filters. Keep the support sizes and the population
to recover the original probabilities. [Next question](../research/questions.md#can-we-read-the-counts-without-the-denominator)

## Directed arrows · 21 December 2026

[CXCIX](filter-arrows.md) compares marked stages on a shared frame.
Try [the four-axis question](../research/questions.md#which-two-arrows-disappear)
before reading the proof. A change in the comparison graph identifies
the old requirements a new stage violates. For numerical probability
roots keep the quotient volumes and the normalization. Next test how
much metric information a marked word filter needs.

## Category equations · 21 December 2026

[CXCVIII](discard-roots.md) uses subtraction to test selections.
Try [the three-root puzzle](../research/questions.md#can-you-choose-the-roots)
before reading the answer. Full observations determine the action on
the fixed frame. The next experiment asks how much survives when
we retain only the number of arrows. In the word example, distinguish
a choice of indexed positions from the pooled observations of CXCVII.

## Word experiments · 21 December 2026

[CXCVII](word-origins.md) connects [CXLI](simon-congruence.md) and
[CXCIV](probability-root.md). Start with a [small question](../research/questions.md).
Predict what a measurement will miss. Look for an example that can be
checked by hand and test it independently. Record the [observation](../research/observations.md),
the [connection](../research/connections.md) or the [failed idea](../research/failures.md).
The next question asks what survives when we keep ranks as a word grows.
Keep the exact tables separate from their coarser filtration ranks.

## Earlier checkpoint

Updated 2026-12-07. This is the active research handoff, not a proof
record. Completed derivations and executable examples live in their
chapter pages; performance data live in the [benchmark subpage](benchmarks.md).
Earlier handoffs remain in Git history.

## 1. Verified checkpoint and workflow

- Main at the time of this update: [1f567b5](https://github.com/kummahiih/python-lattice-filtration-equations/commit/1f567b517825a9ba6228ad5cdff876db7b329010),
  136 completed chapters through CXXXVI.
- [PR #201](https://github.com/kummahiih/python-lattice-filtration-equations/pull/201):
  certified shortest-path benchmark, merged; all three CI jobs passed.
- [PR #202](https://github.com/kummahiih/python-lattice-filtration-equations/pull/202):
  mobile-readable routing equations, merged; all three jobs passed.
- [PR #203](https://github.com/kummahiih/python-lattice-filtration-equations/pull/203):
  routing results consolidated in the benchmark subpage, merged;
  [exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47642057821)
  passed Python 3.10, Python 3.12 and Lean.
- [PR #222](https://github.com/kummahiih/python-lattice-filtration-equations/pull/222): CXXXVII merged at `75c091665bb270fde4463a7935437f80188ffc9e`; [exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47703493049) passed Lean and both Python versions. 137 accepted chapters.
- [PR #223](https://github.com/kummahiih/python-lattice-filtration-equations/pull/223): CXXXVIII merged at `945b684f15ccdcc7a502b57b54f15466ebeb0428`; [exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47732254194) passed Lean and both Python versions. 138 accepted chapters.
- CXXXIX: proposed maximal whole-block domain of a guarded composition; accept only after exact-head CI passes.

At every continuation, inspect current main, open PRs and exact-head
CI before assigning chapter numbers. Finish pending scoped PRs first:
diagnose failures, preserve assertions, and merge only after all
required checks pass. Follow [AGENTS.md](../AGENTS.md), read the
[research neighbors](../neighbors.md),
[dependency assessment](vulnerability-assessment.md),
[parametric families](parametric-families.md) and
[Lean scope](../lean/README.md). Work on a branch; keep one scoped
research increment per PR. Documentation-only maintenance does not
increment the chapter count. Do not publish packages without a request.

## 2. Research objective and mathematical boundaries

Primary priority: combine selected structural mathematics from the
AI-assisted lattice papers with canonical lattice filtrations and
symbolic category-equation transformations. Favor reusable exact rules,
certificates and meaningful applications over additional isolated
translations. High-dimensional concentration is a supporting research
track; this is a lattice library, not a general geometry engine.

Maintain separate notions of contextual graph equality, ambient typed-map
equality, equality on a certified restricted domain, isometry, canonical
filtration and formal Lean proof. Never merge ambient e-classes based
only on stage equality. An explicit restricted integral map may use the
existing unconditional equality engine; graph rewrites also require
their own interface and commutativity checks.

Do not confuse an increasing-rank saturated slope flag with a
finite-index arithmetic compatibility chain or an ordered weak Weyl
kernel flag. Distinguish uniform-cell volume and distance moments,
discrete shell counts, Gaussian mass and projected-window measures.
Boundary concentration is not a topological hole in a convex cell.

## 3. Completed primary foundations

| Chapter | Reusable result and scope |
| --- | --- |
| [CXXIX](ordered-kernel.md) | Rational reference R and integral replacement E agree on an actual saturated canonical stage J; check BJ = 0, (R − E)J = 0, rank and integral saturation of ker B. |
| [CXXX](guarded-composition.md) | Pull each detector back through the preceding replacement product; intersection of kernels is a sufficient domain, not necessarily the maximal agreement domain. |
| [CXXXI](guarded-transport.md) | Tensor and exterior transport after explicit restriction; exact compound metrics, matrix budgets, joint inner injectivity and all later lexicographic component rows. |
| [CXXXII](weight-guided-transformations.md) | Signed tensor support and supplied fixed-basis least-norm convex witness guide candidate ranking. Independent guard checks, zero-score failure and worse-order controls; no global flag optimum. |
| [CXXXIII](orthogonal-components.md) | Supplied rational components, Gram adjoints, positive scalar norm identities, projector resolution and triangular corrections on ordered kernels. Rectangular factors are not the source's same-shape scalar theorem. |
| [CXXXIV](slope-admissibility.md) | Necessary rank-specific canonical polygon filter; rational powers, exact norm cap, injectivity, Smith index and covolume ledger. Hexagonal counterexample to sufficiency. |
| [CXXXV](arithmetic-guards.md) | Pull congruences into a canonical guard via an explicit unimodular coefficient chart, dual HNF, local integrality and index ledgers. Current finite-twist scope: rank-two ambient, rank-one proper guard. |
| [CXXXVI](shortest-path-benchmark.md) | Certified canonical-stage A* for single-component edges; exact goal-directed baselines and settled-cut optimality certificates. |

Read the relevant chapter and implementation before extending it.
Core APIs are the [typed transformation calculus](transformation-calculus.md),
[symbolic transformations](symbolic-transformations.md), rational
canonical filtration, integral basis change and quotient maps.
A rational auxiliary factor witnessing R − E = HB is not automatically
an integral LatticeMap. Coordinate transport must preserve all guards
and actual typed source/target charts.

## 4. Lean design foundations and ongoing integration

User-approved 2026-12-06. Keep the 136 research chapter count and
pinned Lean 4.34.0 toolchain. Extend reusable mathematical models
rather than mechanically adding one arithmetic lemma per chapter.
The earlier Lean coverage reached LXXXII; subsequent Python chapters
are not thereby Lean-verified. Maintain the [Lean scope ledger](../lean/README.md).
At each step audit the matching Python implementation against the
formal premises, and fix any discovered concrete bugs with regression
tests. Never equate a mathematical model with verified Python execution.

| Order | Formalization target | Scope |
| --- | --- | --- |
| 1 | CXXIX–CXXX | [GuardedTransformation.lean](../lean/GuardedTransformation.lean): kernel coverage premise, factor agreement, transported guards, finite typed chains and explicit restriction; implemented in PR #205, merged after all CI checks. |
| 2 | CXXXI | [GuardedTransport.lean](../lean/GuardedTransport.lean): product, generator and finite-combination congruence, supplied lift law, signed area and all-later finite-family criterion; implemented in PR #206, merged after all CI checks. |
| 3 | CXXXIII | [OrthogonalComponents.lean](../lean/OrthogonalComponents.lean): normalized component sections, projector identities, ordered triangular correction cancellation and scaled energy ledger under explicit metric premises; implemented in PR #207, merged after all CI checks. |
| 4 | CXXXIV–CXXXV | [ArithmeticGuards.lean](../lean/ArithmeticGuards.lean): finite product bounds, cleared polygon rejection, pulled-back compatibility, quotient representative injection and index ledgers; implemented in PR #208, merged after all CI checks. |
| 5 | CVIII, CXXXVI | [CertifiedShortestPath.lean](../lean/CertifiedShortestPath.lean): finite walks, abstract ordered additive costs, consistency, settled-cut optimality, unreachable closure and integer component ledger; implemented in PR #209, merged after all CI checks. |
| 6 | LXXV, CXXXII | [WeightedFlagCertificate.lean](../lean/WeightedFlagCertificate.lean): finite dot-product calculus, positive-denominator supporting inequality and coordinate uniqueness; implemented in PR #210, merged after all CI checks. |
| 7 | CXXIII–CXXVIII | [LatticeConcentration.lean](../lean/LatticeConcentration.lean): finite box-fraction monotonicity, effective-rank bounds via pairwise squares, grouped moment ledgers and finite event inequality; submitted in this increment, subject to CI. |

Do not add Mathlib or upgrade the toolchain without a separate
review. Record each theorem's exact assumptions and any unproved
geometric bridge. Require lake build, no admitted theorems, full
Python CI and source checks. Keep chapter numbering unchanged for
formalization and bug-fix increments.

Once the last formalization PR is merged and all checks pass, resume
CXXXVII. The initial Lean phase proves selected mathematical models,
not full Python correspondence. Keep auditing Python and formalizing
new reusable rules; do not claim that all six concentration chapters
are completely formalized.

### CXXXVII — concentration-guided canonical guards

**Concentration-guided selection of certified canonical guards.**

Use [CXXVIII](filtration-concentration.md) to score supplied canonical
prefix candidates by exact retained mean squared-distance share or
variance share. For a positive rational orthogonal Gram with diagonal
entries g_i and prefix axis set I, these shares are respectively
sum(g_i for i in I) / sum(g_i) and
sum(g_i^2 for i in I) / sum(g_i^2).
These are contributions to the original uniform-cell moment ledger,
not probabilities of lying in the stage, discrete Gaussian mass,
or moments of a different finite-index lattice.

Original design and acceptance checklist:

1. Inspect filtration_concentration.py, ordered_kernel.py,
   guarded_composition.py and slope_admissibility.py and their tests.
   Supply parallel candidate maps, actual canonical prefix indices
   and detectors; define the exact objective and rank, norm and
   saturation-index budgets. Reject unsupported charts and fictitious
   prefixes splitting tied slopes.
2. Score independently of validity. Check the real ordered-kernel
   certificate for every attempted candidate. Apply the norm-volume
   filter only for injective restricted maps, then verify actual
   norm and index. No score or necessary inequality is an equality
   or existence oracle. Do not infer the output saturation index
   from the input index.
3. Compare the same finite candidate set, deterministic tie rules
   and acceptance obligations. A descending-score first feasible
   candidate is best only among that supplied set and for that
   objective. Compare against exhaustive exact selection to verify
   objective optimality, and separately against input-order first
   success for attempt counts and achieved score. Do not compare
   different objectives as if they were the same search task.
4. Include favorable and unfavorable ordering, tied slopes, invalid
   high-score candidates, budget failures, no feasible candidate,
   and independent moment and matrix checks. Count guide construction,
   scoring, preflight, certificate construction and replay separately.
   If measuring performance, use matched inputs and report actual
   timings and allocations with the same verification obligation.

Keep the first implementation small and exact, using existing
dependencies. Do not claim a new global optimizer, general
concentration theorem or performance advantage. The integration
question is whether geometric information guides useful *certified*
transformations more effectively than unguided search.

The [implementation chapter](concentration-guided-guards.md) identifies
an important simplification: both moment shares strictly increase with
canonical prefix rank in a fixed orthogonal chart. They induce the same
order; neither can distinguish maps at a tied stage. The proposed Lean
model proves the cleared prefix growth and finite first-feasible scan
properties, with independent Python certificate checks. Do not claim a
performance advantage from the small matched example. CXXXVIII extends this to [nonnested unions of whole slope blocks](block-union-guards.md), using complementary coordinate masks to certify saturated domains. Equal-rank candidates can reverse the mean and variance orders. Do not equate these unions with canonical stages; the source chart is explicitly orthogonal and tied blocks remain intact. CXXXIX [composes both guard kinds](composed-block-guards.md) and retains all whole source blocks annihilated by the pulled-back detectors. This is the unique greatest whole-block union, not the whole mixed-vector kernel. A tied-block counterexample separates the two ranks. Follow-up work can investigate exact saturated kernels and their induced metrics without calling them canonical stages of the ambient lattice.

## 5. Benchmark evidence and follow-up opportunities

The [benchmark subpage](benchmarks.md#shortest-path-routing) is the
single location for routing fixtures, work counts, recorded runtime,
memory, verification cost and reproduction commands. Keep the
[CVIII tutorial](symbolic-shortest-path.md) and
[CXXXVI mathematical derivation](shortest-path-benchmark.md) focused
on reasoning, not duplicate performance tables. Shortest-vector
benchmarks remain a different objective.

CXXXVI uses actual orthogonal canonical stage projections. The sum
of projected distances is consistent when each edge moves in just
one component; reject mixed-stage edges for that heuristic. The
original full-source CVIII implementation independently checks the
goal-directed comparisons. The exact comparator and certificate
must not be replaced by approximate floating-point equality.

The initial five-case CI experiment confirmed all optimal routes.
On the 125-vertex three-dimensional fixture, stage A* settled 13
vertices versus 125 for goal-directed Dijkstra and 114 for Euclidean
A*. The observed search times were roughly four times and 6.7 times
faster, respectively, on both Python versions. The wall and tied-slope
cases were slower. These are one timed repetition per case after
warm-up on shared runners, not a general speed guarantee; the
search-only ratios exclude additional certificate replay.

If the user requests further benchmark research, a useful next
comparison is an ordinary weighted Manhattan heuristic on axis-only
grids, with a matching priority queue and cached exact length
representations for all methods. The singleton-stage heuristic
coincides with weighted Manhattan distance on these fixtures;
therefore the existing result is not evidence that the canonical
filtration beats that classical baseline. Include larger matched
fixtures, obstacles, tied stages, mixed moves (with proved admissible
fallbacks), at least several repetitions, setup and replay costs,
and any negative results. Keep actual measurements centralized.
This is a follow-up opportunity, not a replacement for CXXXVII.

## 6. Source audit and novelty discipline

Start with Anthropic Paper 1, pinned at
[6bb031d7ecd6f25331359cd20e5d4333f389da9b](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices),
especially Sections 20–25. The [source-proof index](source-proof-index.md)
and [flags and tensor powers index](examples/flags-and-tensor-powers.md)
locate earlier LXIV–LXXVII translations.

| Source locator | Relevant local material |
| --- | --- |
| Definition 20.5, Proposition 20.6, Theorem 20.16 | [Weak Weyl criterion](weak-weyl-criterion-translation.md), [assembly](weak-weyl-assembly-translation.md), [pinned Decomp.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Weyl/Decomp.lean) |
| Lemma 25.5, Corollary 25.6 | [Tensor-power filtration](tensor-power-filtration-translation.md), [pinned Power.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/MaxSlope/Power.lean) |
| Lemmas 25.9 and 25.11 | [Weighted flags](weighted-flags-translation.md); distinguish fixed-basis from global optimality |
| Sections 21 and 25, especially 25.15 and 25.1 | [Filtered forms](filtered-forms-translation.md), [maximal Weyl slopes](maximal-slopes-translation.md); retain all representation hypotheses |

The source index, departures ledger, selected declarations and local
translations have been inspected. A full upstream proof rebuild,
fresh PDF audit and theorem-by-theorem priority review remain open.
Before claiming another translation, record its exact declaration,
hypotheses, classical ingredients, local specialization and genuinely
proposed contribution. A new combination, implementation, proof and
theorem are distinct claims. The current finite integrations do not
establish general weak Weyl decomposition or maximal-slope theorems.

## 7. Secondary concentration track

Completed exact foundations:

| Chapter | Result |
| --- | --- |
| [CXXIII](cell-concentration.md) | Orthogonal cell central and boundary volume fractions; common fractional inset t gives (1 − 2t)^n. |
| [CXXIV](distance-moments.md) | Uniform-cell squared-distance mean sum(g_i)/12, variance sum(g_i^2)/180 and shell-probability bounds. |
| [CXXV](shell-counts.md) | Exact discrete shell and closed-ball counts via truncated theta convolution; denominator, degree and update budgets. |
| [CXXVI](packing-covering.md) | Exact orthogonal squared packing and covering radii, shortest-vector and covering-corner witnesses. |
| [CXXVII](quantization.md) | Exact rational-root normalized second moments; cubic lattice optimal within orthogonal class only. |
| [CXXVIII](filtration-concentration.md) | Canonical stage moment shares and effective rank (sum(g_i))^2/sum(g_i^2), with actual axis labels and ties. |

When resuming this secondary track, start with centered orthogonal
discrete Gaussian concentration: reuse certified rank-one Gaussian
intervals and CXXV finite shell counts, clear rational squared norms
to an integer grid, certify omitted mass before bounding normalized
tail probabilities, and compare independent small-rank controls.
Do not equate this with uniform-cell moments. Subsequent directions:
arithmetic compatibility concentration, projected acceptance windows,
nonorthogonal Voronoi quantization, high-dimensional lattice covering
efficiency and general inequalities only with audited hypotheses.
Absolute cell insets require an explicit exact representation of
the product of max(0, 1 − 2h/sqrt(g_i)).

Additional reading leads (not proof audits): Keith Ball,
[An Elementary Introduction to Modern Convex Geometry](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Ball/ball.pdf);
Zhigljavsky and Noonan,
[Covering of High-Dimensional Cubes and Quantization](https://arxiv.org/abs/2002.06118);
Conway and Sloane,
[Voronoi Regions of Lattices, Second Moments of Polytopes, and Quantization](https://doi.org/10.1109/TIT.1982.1056483).
Verify bibliographic details and hypotheses before use.

## 8. Acceptance and deferred work

- Reuse typed lattice APIs; verify with independent exact arithmetic,
  negative and degenerate cases and explicit complexity/size limits.
  Never weaken assertions to pass CI.
- Preserve executable documentation, runnable modules, historical
  chapter numbers and topical indices. Update the README mind map
  and active handoff for each new chapter; keep benchmark results on
  the benchmark subpage. Prefer mobile-readable Unicode for key
  routing equations and retain optional GitHub-compatible LaTeX.
  Source checks do not prove Android or browser rendering; report
  unavailable visual checks honestly.
- Run the full required Python 3.10/3.12, doctest, example, dependency
  audit and Lean checks. No new dependencies without upstream
  integrity and advisory review. No formal-proof coverage claims
  beyond the actual Lean models.
- Preserve the [four-paper salvage plan](four-paper-geometry-salvage-2026-12-05.md)
  and [GRH salvage plan](grh-geometry-salvage-2026-12-06.md) as separate
  records. Arithmetic-preserving rewrites remain an integration
  direction; general auxiliary-vector height bounds, a general
  higher-rank canonical solver, general geometry engine and RH/GRH
  proof are not active deliverables.

[Application examples](../README.md#library-application-examples) ·
[Research neighbors](../neighbors.md) · [Benchmark subpage](benchmarks.md) ·
[Lean scope](../lean/README.md)

## CXLII — full saturated agreement kernels

The proposed increment [CXLII](saturated-agreement.md) extends CXXXIX by constructing an integral unimodular chart for the complete common detector kernel. The certificate checks determinant, annihilation and complementary rank separately, then checks the induced metric and actual restricted equality. It is not necessarily the full equalizer of the final matrices. No new source theorem or normal-form algorithm is claimed. Accepted in PR #240 after exact-head CI run 48188703562 passed all three jobs; merged at `0cb1fdc52e830b768b3964a5043e55b18e1af05d`.

## CXLIII — intrinsic canonical flags

Proposed [CXLIII](agreement-filtration.md) recomputes the canonical flag in the induced kernel Gram using the existing rational solver, checks saturated stage restrictions and compares the actual integral intersections with the ambient canonical flag. In the diag(1,4,9) example with detector (1,3,0), the inherited first line has squared length 13 while the intrinsic first line has squared length 9. Equal ranks do not imply equal stages. Accepted in PR #241, exact-head CI run 48192609805 passed all three jobs; merged at `c058751f5c6d78ffd9c5c3eb67da583082cfbc12`.

## CXLIV — minima filtrations of agreement domains

Proposed [CXLIV](agreement-minima.md) reuses the CII exact bounded minima certificate and CXLII integral kernels to saturate the selected short-vector spans by double annihilation. It checks actual intrinsic canonical matches, nested integral sublattices and exact restricted symbolic maps. The pinned Paper 2 definition was read; this is the exact span condition, not an approximation algorithm. The tilted agreement plane of diag(3,3,4) and detector (1,1,1) has minima squared 6,7 but is semistable; the CXLIII reversal example has matching intrinsic degree and minima flags. Accepted in PR #242, exact-head CI run 48229102041 passed all three jobs; merged at `68c111fa693dca9c7d7352d928dd73494cebd9a1`.

## CXLV — arithmetic compatibility of agreement domains

Proposed [CXLV](arithmetic-agreement.md) intersects the complete agreement kernel and a supplied saturated stage with finite ambient congruences. It reuses dual HNF and independently certifies completeness by projecting a lifted homogeneous integral kernel. It checks quotient label injections via exact pullbacks, index divisibility, squared-covolume ledgers and actual restricted maps. The parity example changes squared minima (6,7) to (7,19), determinant 33 to 132, and creates a proper canonical stage different from the old shortest line. A second example has ambient/kernel/stage indices 12,4,2. The pinned GRH integrality definition was read; no general twisted-lattice or RH claim. Accepted in PR #243 after exact-head CI run 48232614312 passed all three jobs; merged at `c4bdb0062149216cb6237d7ab1f5546fedfb64f2`.

## CXLVI — inverse arithmetic control of canonical directions

Open the [arithmetic inverse-design research track](arithmetic-flag-control-roadmap.md). [CXLVI](arithmetic-flag-control.md) derives the exact global minimum index over all planar finite-index sublattices with prescribed rational canonical first line, and the directional divisor sum counting all such sublattices at a fixed index. The minimum-index construction uses one primitive congruence and extends through the verified agreement-kernel chart. Independent tests compare against all column HNFs at small index. Accepted in PR #244 after corrected exact-head CI run 48235853999 passed all three jobs; merged at `ac72f8572cce6e0aebb985dfd37b4bb2793d5b71`. No publication or novelty claim yet; the classical literature audit and higher-rank/quantitative directions are in the roadmap.

### Active inverse-design paper track

The [papers index](../paper/README.md#active-research-track--arithmetic-control-of-canonical-filtrations) now links the [dedicated research roadmap](arithmetic-flag-control-roadmap.md). CXLVI Section 3 proves the divisor-sum asymptotic for normalized shortest squared length thresholds in (0,1], with limiting unstable fraction 3/pi and explicit error order. This is a classical comparison, not a priority claim. PR #244's initial Markdown failure was repaired and exact-head CI passed. General normalized threshold counts with complete HNF controls remain a follow-up. Keep publication gates and source audit in the dedicated roadmap. No submission yet.

## CXLVII — complete canonical flag inverse design

Proposed [CXLVII](complete-flag-control.md) proves the global minimum over all sublattices realizing a supplied complete saturated flag: adapted HNF diagonals scale rank-one projected lengths, and the least feasible diagonal is computed greedily. All minimizers have the same diagonal; their exact count is the product of its entries raised to the respective numbers of off-diagonal row entries. A cubic coordinate flag costs n!, and the oblique rank-three example costs 12 with three distinct minimizers. The CXLV congruence certificate realizes the minimum inside an agreement kernel and at the same ambient index. Classical slope characterization checked in Coulangeon–Nebe, Theorem 1.5, page 6; priority not established. Accepted in PR #245 after exact-head CI run 48254630600; merged at `66c251c685d55d15a20b8bf44f8924f2f2cb0ad9`. Continue the literature audit; no preprint submission until the roadmap publication gates are met.

## CXLVIII — partial canonical flag inverse design

Proposed [CXLVIII](partial-flag-control.md) solves rank-three (1,2) prescribed flag optimization by block HNF: first-line multiplier k, projected plane index q, upper-row multiplicity k squared. Semistability is an independent condition; reducing k to one preserves it and weakens the strict slope requirement, so every global minimizer has k=1. The minimum is the first q above the strict volume threshold for which the planar semistable count is positive; existence follows from CXLVI's limiting semistable fraction. Fixed-index counts sum k squared times the planar semistable count over admissible divisors. Oblique example gives lower bound 3 but minimum 4, unique non-diagonal minimizer; diagonal-only scaling costs 8. Bounded exact search proves global optimality whenever successful and rejects exhausted budgets. Independent full HNF/vector enumeration and CXLVI count controls, with exact restricted agreement. Accepted in PR #246 after exact-head CI run 48302684233; merged at `c79e51c0475ec0db5928b19a1f75fdabf12de258`. No publication or novelty claim.

## CXLIX — mixed canonical block inverse design

Proposed [CXLIX](block-flag-control.md) unifies complete and partial flag optimization by block HNF. For block width r_i, projected Gram Q_i and index q_i, squared quotient covolume is q_i squared times det Q_i; admissibility is semistability inside that block. The least feasible indices chosen successively are componentwise minimal, by monotonicity of the strict slope comparison. All minimizers have the same indices. Fixed-index count sums the product of semistable block counts and cross-block powers q_i^(n-s_i) over feasible index tuples; the minimum count uses the greedy tuple. For widths one/two existence follows from CXLVI, higher widths conditional. Mixed rank-four (1,2,1) example costs 12 with four minimizers; (2,2) costs 8 with eight. Dualization exchanges sublattice and superlattice optimization, not two sublattice optima (example 4 versus 6). Independent full HNF and direct vector enumeration, earlier API controls, dual and guarded map checks; no new dependencies. Accepted in PR #247 after corrected exact-head CI run 48311944595; merged at `a2b386d1ec610c7be079918a436737c628490bb5`. General normalized threshold counts and literature audit remain open. No publication or novelty claim.

## CL — higher-rank stability certificates

[Strictly stable finite-index sublattices](stable-sublattice-existence.md) proves the A_n rank-k squared-covolume lower bound k+1 by integer minors and Cauchy–Binet, uses the strict stability margin to round a real change of basis to an integer matrix, gives an explicit index upper bound, and derives a sufficient exact rational Gram certificate. Arbitrarily large admissible block indices follow by integer scaling, so the abstract CXLIX greedy theorem and counts now apply in arbitrary rank. The rank-one/two code is unchanged. PR #247's erroneous tampered-HNF fixture was corrected and CI passed. [CL](stability-certificates.md) proposes an exact sufficient root-metric certificate, rational LDL dyadic witness construction and complete budgeted stability decision for ranks up to eight: dual compound diagonal bounds, primitive exterior coordinates, decomposability by the kernel of v wedge w, saturated basis recovery and direct Gram determinants. Strict/equal/no violation distinguish unstable/semistable/strictly stable. Independent rank-two and rank-four controls include middle-rank-only instability. Lean models cleared power inequalities only. Accepted in PR #248 after exact-head CI run 48344618014; merged at `47cacd1a425795570b54894f40cee11e3188a25c`. No priority claim or published manuscript yet.

## CLI — general canonical-flag optimizer and paper consolidation

Proposed [CLI](general-flag-control.md) integrates the complete stability decision with block-HNF optimization for arbitrary prescribed widths within the rank-eight and explicit resource budgets. Preserve earlier rank-one/two APIs; reuse shared greedy and counting recurrences. Stream higher-rank HNFs, propagate stability budget exhaustion, certify the actual projected quotient geometry and dual flag, and realize the minimum in a saturated agreement domain. Independent full-HNF controls use primal and dual line tests for width three. Example diag(1,1,2) has semistable counts 0,2,0,1 at indices 1–4 (nonmonotone admissibility); diag(1,1,2,1) and widths (3,1) has minimum 4 and four minimizers. The user explicitly separates missing Lean formalization into another thread; no Lean sources changed. Accepted in PR #249 after exact-head CI run 48371241862 passed all three jobs; merged at `16983acbfbc89c3258d483b1f8c1a55a165c54db`. The [manuscript plan](../paper/arithmetic-flag-control-outline.md) organizes the paper theorem sequence and evidence. The targeted [literature audit](../paper/arithmetic-flag-control-literature.md) now compares classical canonicality, quotient decomposition, extension theory, subgroup counts, stability and Hecke results. It includes a basis-independent proof of the cross-block multiplicity by a torsor of subgroup lifts. No equivalent of the combined fixed-metric prescribed-flag problem was located in the inspected sources; the search is not exhaustive and the Goldstein–Mayer full text remains unavailable. Next prepare the self-contained manuscript and independent standalone verifier, with further source checks as required. Keep the separate Lean PRs in their own workstream. No publication or novelty claim yet.

### Paper-only manuscript checkpoint

PR #252 (literature audit and intrinsic counting proof) passed exact-head CI run 48379246949 and merged at `261c81b83afbe8386b71897632bc3dc0b0470db4`. The proposed [working manuscript](../paper/arithmetic-flag-control-draft.md) consolidates the exact prescribed-flag problem, classical canonical criterion with checked Grayson p. 613 and Coulangeon–Nebe preprint p. 6, HNF and intrinsic lift counts, strictly stable A_n and constructive existence bound, global greedy theorem, bounded primitive exterior decision, and saturated agreement realization. New paper corollary Theorem 7.1 counts ambient index-m restrictions by summing N_K(u) a_(N-k)(m/u) u^(N-k) over divisors u, hence minimum ambient count N_K(m_*) m_*^(N-k). A local independent SymPy full-HNF and primal/dual short-vector enumeration of the explicit coordinate-kernel example reproduced rank-three semistable counts 0,2,0,1 and four kernel versus sixteen ambient minima at index four (155 and 651 total HNFs). This is finite evidence, not a full standalone verifier. No Lean source changes; separate Lean PRs remain outside this thread's scope. Next: check exact-head CI for the draft, audit proofs and references, implement a standard-library-only standalone verifier with independent finite controls, then prepare LaTeX/PDF and immutable artifacts only after review. Goldstein–Mayer full text still not relied on; no priority or publication claim. Keep 151 numbered chapters.

### Paper-only standalone verifier checkpoint

PR #254 (working manuscript) passed exact-head CI run 48383286801, then merged at `147e5a41af524932cfc9ef64bb9b8cf723ad5aef`. The separate Lean workstream has advanced; preserve its changes. The proposed standalone `verify_arithmetic_flag_control.py` uses only Python's standard library, independently enumerates full HNFs, computes rational minors and projected Grams, uses primal/dual line tests and rank-four Plucker decomposability, checks literal HNFs, stability and explicit congruence witnesses, and rejects incorrect counts. Local independent calculations confirmed the index-eight convolution (1395 kernel and 11811 ambient HNFs, eight and eighty realizations), the twelve individual lift families (four of size four and eight of size eight), 36 planar direction counts, complete cubic flag index six with two minimizers, and the index-189 root witness. The exact final script subsequently passed local Python 3.13.5 replay, with Git blob `c160b60893334a4a6b00235d1e0ee6517ba396c1` and SHA-256 `c2219b1e730d4ad8f68b7e17eeda7c3e745e7367467ec6193a15d1ca421cbb9b`; see [verification record](../paper/arithmetic-flag-control-verification.md). Both Python CI jobs now run the standalone script before installing dependencies. Manuscript and literature math are added to source-level Markdown checks; rendered browser mathematics has not been checked. Next: exact-head CI, fix if necessary, merge, detailed proof and reference audit including current accepted Lean scope, then LaTeX/PDF and immutable artifacts. No Lean sources changed, no new dependencies or numbered chapter, no publication or priority claim.

### Paper-only proof and reference audit checkpoint

PR #258 passed exact-head CI run 48664795741 (both Python versions and Lean), merged at `26c741f51cb68f7a8c47b8dbef584e930edfe3e3`. The proposed [proof audit](../paper/arithmetic-flag-control-proof-audit.md) reviews the mathematical dependencies, rechecks Grayson Corollary 1.30 and Coulangeon–Nebe author preprint p. 6, completes selected reference metadata, clarifies saturation and the dual complementary-grade determinant test, and gives the ordinary HNF subgroup-count formula in the ambient convolution. It updates the manuscript's accepted Lean scope from the snapshot above: global greedy optimality, recursive Hermite classification under fullness, finite transversals, chart determinant-index equality and cleared quotient Gram identities. Do not equate this with the entire geometric proof or Python verification. The separate Lean PR #257 was not merged by this thread. No verifier code, Lean code, dependency or numbered-chapter changes. Next check this audit PR's exact-head CI, then prepare LaTeX/PDF and immutable artifacts, visually inspect every page, review references and proof scope before publication. Goldstein–Mayer full text still unavailable and not relied on. No external publication or priority claim.
