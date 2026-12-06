# Research continuation prompt

Updated 2026-12-06. This is the active research plan, not a proof record.
Check main and open PRs before assigning chapter numbers. Historical
checkpoints remain in Git history.

## Scope

This is a lattice library, not a general geometry library.
Use high-dimensional geometry only to define, calculate, explain or
certify lattice properties. Start from the existing typed lattice and
Gram-matrix APIs. Do not introduce standalone solid modeling, arbitrary
convex-body operations or general-purpose visualization frameworks.

Distinguish continuous volume in a lattice cell, discrete lattice point
counts, weighted Gaussian mass, finite-index arithmetic compatibility
and canonical slope filtrations. A high-dimensional cube remains convex;
boundary and radial concentration are not topological holes.

## Current checkpoint

The chapter sequence now includes CXXIII, [fundamental-cell concentration](cell-concentration.md),
CXXIV, [squared-distance moments and shell bounds](distance-moments.md),
CXXV, [exact discrete lattice shell counts](shell-counts.md),
CXXVI, [packing and covering radii](packing-covering.md),
CXXVII, [quantization and normalized second moments](quantization.md),
CXXVIII, [canonical slope-stage concentration](filtration-concentration.md),
CXXIX, [ordered-kernel transformation certificates](ordered-kernel.md),
CXXX, [compositional guarded transformations](guarded-composition.md),
CXXXI, [guarded tensor and exterior transport](guarded-transport.md),
CXXXII, [weighted-flag-guided transformations](weight-guided-transformations.md),
CXXXIII, [orthogonal component certificates](orthogonal-components.md),
CXXXIV, [quantitative slope admissibility](slope-admissibility.md),
CXXXV, [arithmetic compatibility inside ordered guards](arithmetic-guards.md),
and CXXXVI, [certified shortest-path benchmark](shortest-path-benchmark.md).
Check the current main and exact-head CI before assigning the next chapter.
Relevant foundations:

- [Euclidean minima and closest points](euclidean-minima-certificates.md)
  and [successive-length bounds](successive-determinants-translation.md).
- [Canonical filtrations](worked-lattice-examples.md),
  [geometric terms](geometric-terms.md) and
  [Gaussian estimates](examples/gaussian-estimates.md).
- [Arithmetic compatibility filtrations](arithmetic-filtration.md)
  and [quasicrystal parent filtrations](quasicrystal-arithmetic.md).

## Primary research direction — filtration-certified category equations

User-directed priority, 2026-12-06: integrate selected potentially novel
structural mathematics from the AI-assisted lattice papers with the
library's own interaction between lattice geometry, canonical filtrations,
and symbolic category-equation transformations. Favor reusable mathematical
rules and certificates over isolated source-paper examples. This priority
supersedes the order of the remaining concentration tasks below, which
remain available as a secondary track.

### Source and novelty discipline

Start with Anthropic Paper 1, pinned at
[6bb031d7ecd6f25331359cd20e5d4333f389da9b](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices),
especially structural Sections 20–25. The
[source-proof index](source-proof-index.md) and
[flags and tensor powers index](examples/flags-and-tensor-powers.md)
record the earlier translations LXIV–LXXVII. These are not a claim that
every result in these sections was new in 2026. Classical lattice theory,
representation theory, invariant theory and elementary linear algebra
must be credited separately. A new combination, new implementation,
new proof, and a new theorem are different claims.

Priority source locators (printed numbers refer to the pinned source):

- Definition 20.5, Proposition 20.6, Theorem 20.16:
  ordered weak Weyl filtrations, integral agreement on later kernels,
  orthogonal metric blocks and norm bounds.
  [Local criterion](weak-weyl-criterion-translation.md),
  [assembly](weak-weyl-assembly-translation.md),
  [pinned Decomp.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Weyl/Decomp.lean).
- Lemma 25.5 and Corollary 25.6: lexicographic composition of ordered
  filtrations, minimal isotypic components and tensor-power norm
  control. [Local translation](tensor-power-filtration-translation.md),
  [pinned Power.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/MaxSlope/Power.lean).
- Lemma 25.9 and Lemma 25.11: weight support, optimal weighted flags
  and common-basis pairings. [Local translation](weighted-flags-translation.md).
- Sections 21 and 25, especially 25.15 and structural 25.1:
  [filtered forms](filtered-forms-translation.md),
  [maximal Weyl slopes](maximal-slopes-translation.md), and their
  hypotheses, not a blanket bound on arbitrary lattice maps.

The pinned source index and departures ledger were consulted for this
roadmap; selected source text and existing local translations were
inspected. Full upstream proof rebuilding, a fresh PDF audit of each
candidate and a priority/novelty literature review are outstanding.
Before each implementation, record the exact declaration, source
hypotheses, local specialization, prior mathematical ingredients,
and what is proposed as the repository-specific contribution.

### Primary plan — easiest first

One scoped chapter per PR. Chapter numbers are provisional until the
previous PR is merged. Start with small exact integral maps between
typed lattices and certified saturated flags.

| Order | Provisional chapter | Integration target |
| --- | --- | --- |
| 1 | CXXIX (implemented) | [Ordered-kernel agreement](ordered-kernel.md) as a stage-local typed transformation certificate |
| 2 | CXXX (implemented) | [Compositional guarded transformations](guarded-composition.md); pulled-back detectors and explicit restricted typed equality |
| 3 | CXXXI (implemented) | [Guarded tensor and exterior transport](guarded-transport.md); all later inner components and joint injectivity controls |
| 4 | CXXXII (implemented) | [Weighted-flag-guided transformations](weight-guided-transformations.md); signed support, fixed-basis certificate and matched candidate search |
| 5 | CXXXIII (implemented) | [Orthogonal component certificates](orthogonal-components.md); metric adjoints, triangular factors, ordered restrictions and exact norm scales |
| 6 | CXXXIV (implemented) | [Quantitative slope admissibility](slope-admissibility.md); exact canonical polygon, norm and saturation index ledger |
| 7 | CXXXV (implemented) | [Arithmetic compatibility inside ordered guards](arithmetic-guards.md); complete pulled-back kernels, index ledgers and restricted equality |
| 8 | CXXXVI (implemented) | [Certified shortest-path benchmark](shortest-path-benchmark.md); user-directed comparison using canonical orthogonal components |
| 9 | CXXXVII | Canonical slope and distance-moment guidance for guard selection; matched exact search controls |

### CXXIX–CXXXVI foundation and next deliverable CXXXVII

CXXIX implements the ordered-kernel agreement idea from 20.5–20.6
and 25.5 as a finite exact lattice specialization. It admits a
rational reference matrix with an integral replacement, checks
whole-kernel equality with the actual saturated canonical prefix,
and materializes only the restricted typed map. It demonstrates
commuting category routes and rejects ambient e-graph equality.
Do not claim this elementary specialization is a new Weyl theorem.

For maps with a common typed source and target, a supplied saturated
stage inclusion J, and later-component map B, check the exact matrix
identities BJ = 0 and (R - E)J = 0. If claiming that J describes the
whole kernel of B, additionally check the rational kernel dimension,
saturation and integral basis certificate. Equivalently, a factor
witness R - E = H B gives agreement on ker B, even when R and E differ
on the ambient space. Check all source/target types and coordinate
conventions; if H is rational it is an auxiliary rational linear
map, not an integral LatticeMap.

First fixture: L with Gram diagonal (1, 4), its canonical short
rank-one stage generated by the first coefficient axis, B(x,y)=y,
R(x,y)=(x,y) and E(x,y)=(x+y,y). These differ on the ambient lattice
but their restrictions to the short stage are the same integral
isometric inclusion. Reject a replacement changing the first
column, an incorrect stage or kernel witness, and a rewrite after
a basis change that fails to transport the guard. Use an independent
matrix/nullspace check and verify the actual canonical stage using
the rational filtration API. Include a tied-slope control to avoid
inventing a proper canonical stage.

Reuse [typed transformation calculus](transformation-calculus.md),
[symbolic transformations](symbolic-transformations.md),
[ordered weak Weyl components](weak-weyl-criterion-translation.md),
and existing rational filtration, basis-change and quotient APIs.
The initial API may return a restricted typed equality certificate
rather than modify the e-graph. Do not merge ambient e-classes merely
because their representatives agree on a stage. A graph rewrite must
separately preserve its interfaces, contextual semantics and typed
interpretation. A conditional equality may be used unconditionally
only after explicit restriction to its certified source.

CXXX implements composition by pulling every later detector back
through the preceding integral replacement prefix. Agreement holds
on the intersection of the resulting kernels. Explicit entry maps
are checked column by column, including nonprimitive and zero
images. Only the restricted integral expressions enter the existing
unconditional map e-graph; graph contextual equality is checked
separately. This is a sufficient guard, not a maximal equality
domain or a general guarded saturation engine.

CXXXI implements tensor and exterior transport of guarded restricted
maps, with rational reference matrices, existing tensor and compound
Gram APIs and explicit dense-entry budgets. The supplied-matrix
lexicographic control checks joint inner injectivity and all later
component rows; it does not assert a Weyl decomposition or a new
canonical flag.

CXXXII implements fixed-basis least-norm guides on nonzero signed
tensor weight support, with supplied exact convex witnesses and
weighted target-metric residual ranking. Every candidate must pass
CXXIX independently. Matched first-success trials include a favorable
example, zero-score failure and a worse guided order. Counts exclude
guide and ranking costs; no runtime or global optimum claim follows.

CXXXIII implements supplied orthogonal components with exact metric
adjoints, positive scalar scales, projector resolution and triangular
agreement on later kernels. Same-target scalar corrections and more
general rational rectangular factors are distinguished from the
source's projected same-shape corrections. Only explicitly restricted
integral maps enter the existing symbolic equality engine.

CXXXIV implements a rank-specific canonical polygon necessary
condition from the classical norm-volume and saturation index
inequalities, inspired by the degree step of Proposition 25.15.
It compares rational powers, verifies integral injection and norm
caps independently, and integrates CXXXIII ordered norm scales.
The hexagonal example passes the filter without admitting a map;
no full Weyl slope theorem or search speedup is claimed.

CXXXV pulls every finite compatibility stage back into an actual
saturated canonical ordered kernel. It reuses dual HNF, local
correction and product-formula ledgers, with explicit unimodular
coefficient chart transport and geometric metrics kept separate.
Restricted maps and arithmetic inclusions commute; CXXXIV checks
actual injective output norm and saturation independently. Current
scope is the existing rank-two finite twist model and rank-one guard.

CXXXVI implements the user-requested shortest-path comparison and
[benchmark subpage](benchmarks.md#shortest-path-routing), now the single
location for routing measurements, comparison fixtures and commands.
The mathematical derivation remains in the chapter. It uses CXXVIII quotient labels
and CXXXIII metric components for a certified A* heuristic on
single-component edges. Goal-directed Dijkstra and Euclidean A*
are matched baselines; original CVIII is an independent control.
The goal certificate checks consistency and the settled cut.
No runtime superiority or general Weyl theorem is claimed.

Next implement CXXXVII (provisional): use CXXVIII's exact stage
moment shares and effective rank to guide selection among supplied
canonical guarded transformation candidates. Define the objective
explicitly (for example retain maximum certified mean or variance
share under a rank/norm/index budget); compare guided order with
input order on identical obligations, including worse-order and
tied-stage controls. Use the actual guard certificates, not a
probability or variance score as an equality oracle. Distinguish
uniform cell volume from arithmetic-index effects and discrete
Gaussian mass. No general optimizer or performance claim.

### Research question and evidence

Can the additional filtration and weight structure justify useful
symbolic transformations that the existing unconditional rule set
cannot express without explicit expansion? Compare guarded and
unconditional methods on matched mathematical obligations, including
rejected candidates, certificate construction and replay, expression
cost, and separately measured runtime and memory where appropriate.
Do not infer a general reduction algorithm or performance improvement
from small examples. Test whether any proposed new bound is stronger
than an appropriate classical baseline; an equality obtained by
ordinary restriction alone is not evidence of a novel theorem.

## Secondary plan — high-dimensional lattice concentration

One scoped chapter per PR. Start with orthogonal lattices and exact
rational Gram matrices. Keep chapter numbering provisional until
the preceding PR is merged.

| Order | Proposed chapter | Lattice-specific deliverable |
| --- | --- | --- |
| 1 | CXXIII (implemented) | [Fundamental-cell concentration](cell-concentration.md): exact central volume and boundary-layer fractions of orthogonal Voronoi cells |
| 2 | CXXIV (implemented) | [Nearest-lattice-point squared-distance moments and certified shell-probability bounds](distance-moments.md) |
| 3 | CXXV (implemented) | [Exact lattice vector shell counts](shell-counts.md) using truncated generating-function convolution |
| 4 | CXXVI (implemented) | [Orthogonal lattice packing and covering radii](packing-covering.md), with exact squared-radius certificates |
| 5 | CXXVII (implemented) | [Lattice quantization error and normalized second moments](quantization.md); uniform rescaling controls |
| 6 | CXXVIII (implemented) | [Canonical slope-stage concentration](filtration-concentration.md); exact moment shares and effective rank |
| 7 | Later | Discrete Gaussian concentration, reusing existing certified Gaussian sums |
| 8 | Later | Concentration under arithmetic compatibility constraints |
| 9 | Later | Concentration in projected lattice acceptance windows |
| 10 | Later | Nonorthogonal Voronoi cells and certified quantization |
| 11 | Later | High-dimensional lattice covering efficiency |
| 12 | Later | General lattice concentration inequalities, only with audited hypotheses |

## CXXIII–CXXVIII foundations and secondary next step

For an orthogonal lattice with positive diagonal Gram entries g_i,
use its centered orthogonal fundamental cell, which is also its
Voronoi cell up to null boundaries. For a common fractional inset t
on each side, with 0 through 1/2 allowed, the retained volume fraction
is (1-2t)^n. The complementary boundary layer has fraction
1-(1-2t)^n. For an absolute Euclidean inset h, the retained fraction
is the product of max(0,1-2h/sqrt(g_i)) over the axes.
The common fractional inset is implemented with exact fractions;
only extend to absolute insets when the arithmetic representation
and domain checks are explicit. Do not enumerate cube vertices or
sample randomly to compute an exact fraction.

CXXIV implements exact distance moments and certified shell
probability bounds for uniform cell volume. For later chapters, the unit integer lattice has packing radius
1/2, squared covering radius n/4, mean squared quantization error
n/12, variance of squared quantization error n/180 and normalized
second moment 1/12. For a diagonal Gram, the distance moments are
sum(g_i)/12 and sum(g_i^2)/180. The moment and shell-bound results
are implemented; CXXVI implements packing and covering squared radii.
CXXVII implements the normalized second moment API. Any probability bounds must state the
distribution and event precisely.

CXXV implements exact discrete shell and closed-ball counts via
truncated theta convolution for positive rational diagonal Gram
matrices. Denominators, degree and update budgets are explicit;
independent small-rank enumeration checks the counts.

CXXVI implements exact squared packing and covering radii, with
replayable shortest-vector and covering-corner witnesses and independent
small-rank minima, closest-point and shell-count controls.

CXXVII implements quantization error and normalized second moments
using exact positive rational roots, independent integration and
rescaling controls. The cubic lattice minimizes the normalized
moment within the orthogonal class, not among arbitrary lattices.

CXXVIII decomposes orthogonal distance moments along the existing
rational canonical filtration, retaining original coordinate labels,
tied stages and exact shares. Its effective concentration rank is
(sum(g_i))^2/sum(g_i^2). Independence is restricted to orthogonal
blocks.

When resuming the secondary track, research discrete Gaussian concentration (order 7): inspect
existing certified rank-one Gaussian intervals and CXXV finite shell
counts. Start with centered orthogonal lattices and rational weights
on a cleared integer squared-norm grid; certify omitted mass before
bounding a normalized tail probability. Check against independent
small-rank controls. Do not equate discrete Gaussian probabilities
with the uniform-cell moments.

## Reading priorities

Use the [research neighbors](../neighbors.md) and audit the relevant
source before claiming a theorem has been reproduced. For the secondary concentration direction, start with these candidate references:

- Keith Ball, [An Elementary Introduction to Modern Convex Geometry](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Ball/ball.pdf):
  elementary volume and concentration background, only as needed for lattice cells.
- Zhigljavsky and Noonan, [Covering of High-Dimensional Cubes and Quantization](https://arxiv.org/abs/2002.06118):
  distinguish cube covering and quantization from lattice-specific results.
- Conway and Sloane, [Voronoi Regions of Lattices, Second Moments of Polytopes, and Quantization](https://doi.org/10.1109/TIT.1982.1056483):
  lattice Voronoi cells and normalized second moments.

These are reading leads, not proof audits. Verify bibliographic details
and exact hypotheses before translation.

## Acceptance and deferred work

Follow [AGENTS.md](../AGENTS.md): independent exact controls, negative
and degenerate cases, executable documentation, runnable examples,
Markdown math checks and full CI. Illustrations must be generated from
the implemented lattice API, not substituted for mathematical evidence.
Preserve existing dependency and Lean scope. Merge only green exact-head PRs.

Keep the [four-paper salvage plan](four-paper-geometry-salvage-2026-12-05.md)
and [GRH salvage plan](grh-geometry-salvage-2026-12-06.md) as separate
research records. Arithmetic-preserving rewrites may be revisited in the
primary track after the guarded certificate foundation; general
auxiliary-vector height bounds remain deferred, not discarded. No general geometry engine,
general higher-rank canonical solver or RH/GRH proof is an active target.

[Application examples](../README.md#library-application-examples) ·
[Research neighbors](../neighbors.md) · [Lean scope](../lean/README.md)
