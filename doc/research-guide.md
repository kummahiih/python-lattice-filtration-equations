# Research guide

[README](../README.md) · [Documentation index](../INDEX.md) · [API examples](../INDEX.md#api-examples) · [Research directions](research-directions.md) · [Current priorities](lean-lattice-coverage.md#what-to-process-next) · [Chapter numbers](#chapter-numbers) · [Papers](../paper/README.md) · [Lean scope](#lean-formalization) · [Mind map](#library-mind-map)

For the next experiment, check the [continuation prompt](continuation-prompt.md) against recent changes. The [coverage map](lean-lattice-coverage.md) distinguishes results in the original papers from the finite statements proved or tested here.

## Parallel direction — sampled systems and digital filters

[DSP I](sampled-filter.md) derives a one-pole filter from a held-input
RC equation. Complete records have one canonical jump, while the
weighted lattice of port pairs can acquire a canonical line.
[DSP II](filter-equations.md) starts with a category equation. Solve
its feedback loop, exchange two sections and find which integer words
survive. [Synthesize a filter from a lattice](delay-filtration.md)
or compare [related theories](filter-equation-neighbors.md).
[DSP III](stream-equations.md) reconstructs a single equation for
every record length, gives a counterexample to bounded-window
identification and relates state cost to the clocked character groups.
Compare [arithmetic contexts and cost models](stream-equation-neighbors.md).
[DSP IV](arithmetic-rewrites.md) gives exact integral route and cut
certificates, necessary detours, valuation-sort connectivity at one
prime and the endpoint-domain join theorem.
[DSP V](block-inverse.md) reconstructs an equation from a polynomial
basis and one boundary. Compare [numerical realization](block-equations.md)
with [minimum observation width](block-characters.md), then
[split and recombine a state](additive-rewrites.md).
[Next experiments](examples/sampled-systems.md#next-experiments)
start with minimum arithmetic state and changes of clock.

<a name="tensor-filtrations-and-full-sections"></a>

## Tensor filtrations, full sections and finite glue

CCXVII follows local degree changes from a fixed flag to a test for a common adapted basis.

Read CCX–CCXIII to see how to test proposed stages. CCXIV and CCXV explain two ways a proposed stage can change. Equal slopes combine ranks, and saturation can change the covolume even when the rank stays fixed. CCXVI determines which block isometries survive that enlargement.

- [CCX — Which tensor stages do the factor filters predict?](tensor-filters.md) Try two diagonal factors and test all 197 candidate flags on a three-by-three grid.
- [CCXI — Are 3×3 checks enough for a tensor filtration?](tensor-subgrids.md) Try a 4×4 table that becomes possible after deleting any row or column.
- [CCXII — Which tensor filtrations are possible on a finite grid?](tensor-cancellation.md) Prove a necessary and sufficient rule by induction, then apply it to three factors and to a 4×5 grid.
- [CCXIII — What do tensors reveal about sieve probability roots?](sieve-tensors.md) Read several bits from one flag and compare jump lattices on independent and shared events.
- [CCXIV — How do equal slopes merge in a tensor filtration?](tensor-grades.md) Count seven directions in one jump and test a nonorthogonal flag.
- [CCXV — What does a sum of full sections miss?](full-sections.md) Count the missing cosets and see why saturation can reverse a filtration.
- [CCXVI — Which block isometries survive enlargement?](glue-extension.md) Compare embedded glue, surviving symmetries and canonical stages.

- [CCXVII — How do local degrees change along an adapted flag?](local-degrees.md) Compare signed primary lengths, projected covolumes and actual canonical directions.
  [Section 9](shifted-sections.md) detects failed lifts by shifting the second lattice and bounds the degree change of every fixed-rank section.

- [CCXVIII — What does a projected flag forget about its Voronoi cell?](planar-voronoi.md) Recover a planar lattice from three numbers and compare a canonical transition with the actual facets.

- [CCXIX — When can a nonsplit canonical flag attain the product covering radius?](planar-attachment.md) Check the two-layer criterion, transport an attachment and compare the two triangular optima.

## Topics by question

| Question | Chapters |
| --- | --- |
| How do boundary data determine a lattice? | [Boundary values](examples/categorical-foundations.md#boundary-values-and-integer-lattices) (CLXXIV–CLXXVI) · [Random walks and port lattices](examples/categorical-foundations.md#random-walks-and-port-lattices) (CLXXXIV–CLXXXVI, CXCII) |
| What can a Fourier sample record? | [Signed samples and record lattices](examples/categorical-foundations.md#signed-fourier-samples-and-record-lattices) (CLXXVII–CLXXXIII) · [Kernel and Fourier examples](examples/categorical-foundations.md#kernel-and-fourier-examples) |
| How do sieve supports affect observations? | [Quantum error correction](examples/categorical-foundations.md#quantum-error-correction) (CLXXXVIII–CXCI, [CCIX](quantum-supports.md), [CCXX](orbit-overlap.md)) · [Moving boundaries and probability roots](examples/categorical-foundations.md#from-moving-sieve-boundaries-to-the-critical-line) (CXCIII–CXCVI) |
| How do arithmetic restrictions change geometry? | [Quasicrystal moiré](quasicrystal-moire.md) (CXX) · [Arithmetic filtrations of parent lattices](quasicrystal-arithmetic.md) (CXXII) |
| How do contacts constrain a filtration? | [Contact graphs and canonical filtrations](examples/lattice-concentration.md#contact-graphs-and-canonical-filtrations) (CLXXXVII) · [Packing and covering priorities](lean-lattice-coverage.md#what-to-process-next) |

## Chapter numbers

The [research chapters](../INDEX.md#research-chapters) connect examples by question. The [full list](../INDEX.md#all-markdown-files) links directly to individual chapters. This table orders the topic guides by their first chapter. Later chapters return to earlier topics.

| Topic index | Chapters |
| --- | --- |
| [Canonical filtrations and exact maps](examples/filtrations-and-maps.md) | I–VIII, CIX–CXIX, CXXI, CXXIX–CXXXV, CXXXVII–CXXXIX, CXLII–CLI |
| [Parametric families and symmetry](examples/parametric-families.md) | IX–XII |
| [Incidence and deduction](examples/incidence-deduction.md) | XIII–XXI |
| [Categorical foundations and equation solving](examples/categorical-foundations.md) | XXII–XXIX, CLV–CLXXXVI, CLXXXVIII–CXCVI, CXCVIII–CCXXX |
| [Slopes, degrees and duality](examples/slopes-and-duality.md) | XXX–XLVI |
| [Gaussian mass and estimates](examples/gaussian-estimates.md) | XLVII–L |
| [Module lattices and metric identities](examples/module-lattices.md) | LI–LXIII |
| [Flags, Weyl components and tensor powers](examples/flags-and-tensor-powers.md) | LXIV–LXXVII |
| [Factored metrics and symbolic geometry](examples/symbolic-lattice-geometry.md) | LXXVIII–LXXXII, CVIII, CXXXVI, CXL–CXLI, CXCVII |
| [Crystals and quasicrystals](examples/crystals-and-quasicrystals.md) | LXXXIII–LXXXVII, CXX, CXXII |
| [Music and composition](examples/music.md) | LXXXVIII, supplement, CLII |
| [Exact bases and orthogonal geometry](examples/basis-geometry.md) | LXXXIX–CVII |
| [Cells and concentration](examples/lattice-concentration.md) | CXXIII–CXXVIII, CLIII–CLIV, CLXXXVII, CCXVIII–CCXIX |
| [Sampled systems and digital filters](examples/sampled-systems.md) | DSP I–V |

## From observations to equations

[CCXXX — Extremal geometry of arithmetic persistence](extremal-persistence.md)
Find the first failure of cubic minimality in high rank at large primes.
Compare the [uniform bound](extremal-persistence.md#6-a-uniform-comparison-by-changing-the-random-flag)
with the [rank-seven counterexample](extremal-persistence.md#4-a-hyperplane-before-the-simplex).

[CCXXIX — Arithmetic persistence of canonical lattice filtrations](arithmetic-persistence.md)
Test which spans survive every lattice in a modulus interval. [Count surviving chains](arithmetic-persistence.md#5-counting-complete-prime-chains) when a cut is vulnerable, or [split the new computation](arithmetic-persistence.md#11-incremental-computation) where a cut is guaranteed.

[CCXXVIII — Canonical lattice filtrations and neural network compression](neural-compression.md)
Read the [published paper](https://certxiv.org/abs/certxiv:2701.00007v1). [Run the comparison](neural-compression.md#test-the-pruning-algorithm) on a layer with identical individual scores or supply your own calibration inputs. Read a distortion bound from the polygon and check [which arguments Lean verifies](../lean/README.md#neural-compression).

[CCXXVII — Which canonical stages do the readings force?](forced-stages.md)
See why all compatible lattices can have the same stage even when they need different prices to reveal it.

[CCXXVI — Which coordinate views recover the canonical filtration?](coordinate-excess-entropy.md)
Compare a fixed coordinate budget with a price per coordinate. Test whether the resulting chain recovers every canonical stage.

[CCXXV — What can the selected forms pay for?](gram-floor.md)
Compute a corrected Gram determinant, compare at the chosen rank
and test for [shared denominators](frame-separation.md). The
[involution examples](involution-cost.md) separate equality of
canonical rank profiles from equality of embedded lattices.
The [manuscript](../paper/selected-rank/README.md) and
[comparison of the editions](../research/upstream/editions.md)
distinguish the proof with unchanged A, B and C from the optional
selection and completion estimates.

[CCXXIV — What does one more direction cost?](shared-obstructions.md)
Compute the quotient left after old denominators are removed. Compare
[the two RH arguments for selecting forms](shared-obstructions.md#5-the-shortened-argument),
[prime costs](index-allowance.md), [projection deficits](projection-defect.md)
and [simultaneous stabilizers](fixer-audit.md).

[CCXXIII — Which rows can still agree?](primitive-slopes.md)
Find every failed row from a gcd, price an ordered list of tests and
[bound the tail of the list size](large-fibers.md). Compare
[small supports for torsion](record-torsion.md#two-minima-without-enumerating-supports)
and [random subspaces](overlap-audit.md#6-a-finite-budget-for-random-subspaces).

[CCXXII — How rare are ambiguous sieve readings?](short-separators.md)
Search by denominator, price a second measurement and compare
[finite menus and optimal trees](observation-decisions.md).
Test [integer targets on three readings](record-torsion.md) or
[estimate missing dimensions](overlap-audit.md#4-what-the-arithmetic-adds).

[CCXXI — How many sieve rows recover the cutoff?](cutoff-recovery.md)
Find a repeated pair of exact readings. Choose a second row that
always works. [Two lattices](observation-lattices.md) connect the
canonical filtration to unresolved pairs and the additive kernel test.

[What can overlapping observations tell us together?](overlap-information.md)
Start with three hidden switches. Turn unresolved questions into pairs
of labels, choose a measurement and see how the same idea helps in
[Theorem B](overlap-information.md#restrict-first-in-theorem-b).

[Can counts be roots of a category equation?](count-equations.md)
Start with [two rounded readings](rounded-roots.md). Find the
possible counts and see when the two-root equation works.

[Can we recover the counts without the denominator?](population-counts.md)
Find every population consistent with the probability roots and see
when one lattice measurement determines the original counts.

[A filtration as the solutions of one equation](filtration-words.md)
Change the last letter of a word to create a stage. Build a probability
experiment from the solutions and recover the same marked filtration.

[Directed arrows from a lattice filtration](filter-arrows.md)
See which axes have to enter together and when the arrows recover
a probability comparison.

[Roots of a category equation](discard-roots.md) Start with `(X-A)*(X-B)`.
Find the exceptions, prescribe the roots and recover the gaps in a word.

[Can two observers see a third letter?](word-origins.md) Start with
two words that agree on every pair count. Follow the probability roots
through a lattice filtration to the category equations it generates.

[**CCIV — Category equations and their roots**](category-equation-roots.md) applies root equations to six of the [published papers](../paper/README.md#published-papers). [Read the collection draft](../paper/category-equations/category-equations.pdf).

[**CCVI — Finite-list recovery from a tied sieve root**](tied-roots.md) connects [the component algorithm](component-roots.md) to cutoff recovery and error correction. [Read the paper](../paper/tied-roots/tied-roots.pdf) or [try the standalone decoders](../paper/tied-roots/README.md).

See the [ordered sieve paper and its earlier editions](../paper/README.md#reconstructing-ordered-prime-sieves-from-stationary-random-walk-agreements) and the [stationary coincidences draft](../paper/README.md#other-manuscripts).

## Theta series and arithmetic constraints

Compare [finite square blocks](theta-square-blocks.md) with the [Fourier boundary case](theta-fourier-boundary.md). Follow [theta fibers](theta-fibers.md) to the [source index](theta-source-index.md), [roadmap](theta-research-roadmap.md) and [theta checkpoint](theta-continuation-prompt.md).

The [chain bound](chain-gauge.md) depends on the [shared middle lattice](path-lattices.md).
For a prescribed canonical line, compare the minimum index at
[one prime](one-prime-flags.md), [several primes](simultaneous-flags.md)
and [all primes](all-prime-flags.md).

## Riemann hypothesis (RH/GRH) research examples

[Two checks of the shortened Alpöge–Claude argument](overlap-audit.md)
follow the original errors through the selection of translates
and bound the weight of each nullity threshold.

[CCXX — How much dimension can overlap hide?](orbit-overlap.md)
starts with six sites in a sieve code. Follow the projection estimate
in the shortened Alpöge–Claude argument and the integer basis change
in OpenAI’s separate argument for Dedekind zeta functions.
See [sources and limits](../neighbors.md#sieve-overlap-and-two-rh-arguments).

The earlier exact rational lattice examples draw on the
[Alpöge/Claude GRH formalization](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
They reconstruct selected arithmetic and geometric ingredients independently. They do not verify RH or GRH.

- [CX — Rational product formula](rational-product-formula.md)
- [CXI — Arithmetic height](rational-height.md)
- [CXII — Rational height from a common sublattice](relative-lattice-height.md)
- [CXIII — Local denominator clearing](denominator-clearing.md)
- [CXIV — Gram bounds and rational corrections](gram-bounds.md)
- [CXV — Finite rational twisted lattices](rational-twists.md)
- [CXVI — Index–covolume inequality](index-covolume.md)
- [CXVII — Rational rotations and coincidence lattices](arithmetic-rotation.md)
- [CXVIII — Rational shears and common congruence kernels](arithmetic-deformation.md)
- [CXIX — Illustrated moiré patterns and coincidence lattices](moire-lattices.md)
- [CXXI — Filtration by arithmetic compatibility](arithmetic-filtration.md)
- [CLXVII — Step bounds and nonzero minors](chain-minors.md)
- [CLXVIII — Signed heights and auxiliary columns](auxiliary-heights.md)
- [CLXIX — Volume on successive images](chain-volumes.md)
- [CLXX — Traces and determinant transfer](determinant-transfer.md)
- [CLXXI — Joint projectors on integer inputs](joint-projectors.md)
- [CLXXII — Partial averages on the Boolean cube](cube-filtration.md)
- [CLXXIII — What does the detector keep?](reference-phase.md)

See the [GRH salvage roadmap](grh-geometry-salvage-2026-12-06.md)
and [research neighbors](../neighbors.md) for the source declarations,
assumptions and remaining research steps.

## Symbolic equation solving

See [the research design and executable examples](structure-aware-symbolic-solver.md).
Version 0.2.0 adds graph-to-lattice embedding, exact rank-two filtration-guided
factorization candidates, and a direct neighborhood-intersection control.
Accepted candidates are checked against the original graph equation's contextual semantics, including exposed interfaces, frozen operations, connector identity and special I/O dispatch. Boundary repair is followed by `context_equal`. Edge agreement alone is insufficient.

Version 0.4.0 extends the bounded, proof-checked e-graph to the original `C`,
`I`, `O`, `+`, `*` and `-` operators, with contextual equality, boundary-preserving
lattice proposals, congruence rebuilding, additive cost extraction, and
plain/intersection/lattice modes. See [equality saturation](equality-saturation.md)
for worked examples, invariants, and limits. Higher-order lattice search,
complete e-matching and performance comparisons remain future work.
This prototype does not claim a speedup.

## Lean formalization

See [lean/README.md](../lean/README.md) for the upstream Set/product identity,
the graph-algebra model (including I/O dispatch and boundary repair), and
exact rank-two lattice arithmetic. Run `lake build` from the repository root. The [source proof index](source-proof-index.md) records mathematical coverage and proof status.
The Lean proofs also connect a computed rank-two lattice certificate to a
contextually equivalent category expression with delta-boundary repair. See [certified transformation](certified-transformation.md). They are
mathematical models and do not certify the full Python implementation.

- [Guarded transformation calculus](../lean/GuardedTransformation.lean) proves
conditional equality, kernel coverage under explicit hypotheses and
finite typed composition with pulled-back guards (CXXIX–CXXX).
- [Guarded transport](../lean/GuardedTransport.lean) covers generator and
finite-combination congruence and the all-later kernel criterion (CXXXI),
with matrix functoriality kept as an explicit premise.
- [Orthogonal component calculus](../lean/OrthogonalComponents.lean) proves
normalized section/projector identities and ordered correction and
energy-ledger implications (CXXXIII), under supplied metric identities.
- [Arithmetic and slope ledgers](../lean/ArithmeticGuards.lean) give the
cleared norm-volume filter and compatibility restriction implications
(CXXXIV–CXXXV), with explicit geometric and quotient premises.
- [Certified shortest paths](../lean/CertifiedShortestPath.lean) formalizes
finite-walk optimality from heuristic and settled-cut premises, not the
Python queue or radical comparator (CVIII, CXXXVI).
- [Weighted flag certificates](../lean/WeightedFlagCertificate.lean) prove
finite fixed-basis supporting inequalities and coordinate uniqueness
in an integer-cleared model (LXXV, CXXXII).
- [Finite concentration ledgers](../lean/LatticeConcentration.lean) cover
central fractions, effective-rank bounds and grouped moment identities
in cleared units, not continuous integration (CXXIII–CXXVIII).

## Earlier research plans

The [geometry plan of 5 December 2026](four-paper-geometry-salvage-2026-12-05.md) and the [arithmetic plan of 6 December](grh-geometry-salvage-2026-12-06.md) record earlier priorities. Check the [research neighbors](../neighbors.md) for the original sources and limits on novelty claims.

## Library mind map

This tree groups the examples by subject. The [connections between chapters](research-directions.md#how-the-questions-connect)
show where one question draws on several subjects. The final branch
lists planned work.

```mermaid
mindmap
  root((Lattice research library))
    Filtrations and structure
      Canonical slopes and degrees
      Duality and subquotients
      Parametric families and symmetry
      Flags and tensor powers
    Sampled systems and digital filters
      Held inputs and time grids
      Integral records and endpoint indices
      Weighted port reflections
      Category equations and state equivalence
      Delay-stable lattices and minimum filter banks
      Uniform equations and arithmetic state
    Symbolic category equations
      Typed lattice maps
      Ordered-kernel transformation certificates
      Compositional guarded transformations
      Guarded tensor and exterior transport
      Weighted-flag-guided transformations
      Orthogonal component and triangular certificates
      Quantitative slope and covolume admissibility
      Arithmetic compatibility inside ordered guards
      Concentration-guided canonical guard selection
      Nonnested slope-block guard selection
      Saturated integral agreement kernels
      Intrinsic canonical flags of agreement domains
      Exact short-span stages of agreement domains
      Arithmetic compatibility of agreement domains
      Inverse arithmetic control of planar canonical directions
      Minimum-index control of complete canonical flags
      Minimum-index control of partial canonical flags
      Global optimization of mixed canonical flags
      Exact higher-rank stability certificates
      General canonical-flag optimization
      Incidence deduction
      Word positions and probability root filtrations
      Categorical equation solving
      Subtraction and exact roots for selections
      Tensor stages and simultaneous arrivals
      Testing tensor filtrations on subgrids
      Balanced comparisons as category equations
      Sieve probability roots on independent and shared events
      Cutoff recovery and observation lattices
      Short second rows and optimal observation trees
      Integer sums of proper records and torsion
      Recovering counts from marked probability roots
      Rounded counts as roots of category equations
      Factored and lazy metrics
      Certified rewrites
    Euclidean lattice arithmetic
      Exact bases and Gram matrices
      Exterior and reciprocal lattices
      Shortest vectors and closest points
      Symbolic search and benchmarks
        Exact goal-directed routing
        Canonical-stage A*
        Shortest-vector comparisons
    Module and Gaussian lattices
      Trace metrics and real places
      Module structures and projections
      Gaussian mass and duality
      ML-KEM mathematical foundations
    Arithmetic compatibility
      Rational heights and product formula
      Shared path bounds and nonzero minors
      Signed heights and auxiliary columns
      Volumes and traces along paths
      Joint projectors and cube lattices
      Finite glue transport and inherited degree changes
      Local index ledgers and canonical flag comparisons
      Integral harmonic extensions
      Two-port laws and determinant minima
      Boundary data and shifted theta series
      Walk probabilities and port lattices
      Signed shell measurements, record lattices and correction
      Prime sieve supports and quantum error correction
      Local denominators and indices
      Twists and common kernels
      Coincidence lattices and moire
      GRH-inspired elementary examples
    Crystals and projections
      Rotations and scaling
      Periodic levels and motifs
      Cut-and-project quasicrystals
      Parent arithmetic filtrations
      Musical applications
    Verification
      Exact certificates
      Executable examples and tests
      Lean mathematical models
    High-dimensional lattice cells
      Fundamental-cell concentration
      Squared-distance moments and bounds
      Discrete lattice shell counts
      Packing and covering
      Contact graphs and canonical filtrations
      Quantization and normalized moments
        Planar Voronoi cells and projected quotients
        Attachments and triangular extrema
      Canonical slope-stage concentration
        Effective concentration rank
    Planned lattice research
      Primary filtration-certified transformations
        Further filtration-guided transformations
      Secondary concentration research
        Discrete Gaussian concentration
        Arithmetic compatibility concentration
        Projected acceptance windows
        Common minimizers on semistable planes
        High-dimensional covering efficiency
        General lattice concentration inequalities
```
