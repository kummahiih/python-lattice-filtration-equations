# Verification matrix for CCXXIX

[Chapter](arithmetic-persistence.md) · [CCXXX matrix and graph](extremal-verification.md) · [Root proof map](../lean/README.md#ccxxix--arithmetic-persistence)

The starting point is ae829a80810824a6d02435d610b6fcc747975ad8, main through PR 411. Each status covers the whole numbered claim, including quantifiers, attainment and equality cases. Targets describe what the Lean statements must say. Line numbers refer to the starting revision.

Use **Fully proved** for complete in-project derivations and **Proved through an established and formally imported result** for exact matches with checked imports. **Conditional on unproved mathematical hypotheses** requires a mathematical instantiation with specific open premises. **Abstract logical reduction only** means the representation or its connection to the problem is missing. **Computationally checked examples only** covers particular instances. **Unformalized** includes results for which only a peripheral ingredient exists. **Incorrect or requiring correction** takes precedence when the claim itself fails.

## Dependencies

Arrows run from a requirement to its consumer. This graph includes open mathematical obligations. The sharpness argument for A3.1 does not need A3.2 and the word law does not assume the product rule.

```mermaid
flowchart TD
  Z["Saturation, splitting, index and projection"] --> G["Section cost and submodularity"]
  G --> S["A2.1 separator and splicing"]
  Z --> I["Nested index bounds and placements"]
  S --> M["A3.1 full interval"]
  I --> M
  I --> T["A3.2 Smith orbit"]
  S --> T
  M --> D["A4.1 distance"]
  T --> R["A4.2 layers and relative matching"]
  S --> Q["A11.1 lifted reconstruction"]
  Z --> Q
  Z --> F["A5.1 reduction and flag fibers"]
  S --> F
  F --> J["A9.1 partial flags"]
  F --> P["A5.2 product"]
  M --> P
  F --> W["A5.3 precedence"]
  W --> B["A6.1 bounds"]
  P --> B
  I --> U["A7.1 uniform semistability"]
  U --> H["A7.2 Haar estimate and maximum"]
  B --> H
  G --> A["A8.2 simultaneous basis"]
  A --> X["A8.1 primal and dual shape extrema"]
  B --> X
  F --> C["A8.3 compact chart and sign patterns"]
```

The most reusable steps are the geometry of a single saturated extension, price comparison against incomparable rational spans, and counting the lifts of one prescribed filtered hyperplane. Exactness for a sum of integral sections is a further requirement for adaptation. The CCXXX graph explains where those dependencies recur.

## Statement audit

Throughout, $M$ is an arbitrary finite-rank Euclidean lattice, sections are intersections with rational spans, costs are base-two log covolumes and the polygon uses increasing slopes. Moduli are positive integers. Unless otherwise specified the experiment is uniform over embedded complete chains ending at $pM$ with prime index $p$ at each step. A cut is a nonzero proper span. Survival allows refinements. A dash means no matching declaration or substantive reduction at baseline.

| Claim and location | Intended quantified Lean result and mathematical assumptions | Baseline declarations and extra premises | Dependencies and missing steps | Status at baseline |
| --- | --- | --- | --- | --- |
| [Lemma 2.1](arithmetic-persistence.md#2-conventions-and-a-separator-lemma), L66 | For every cut, maximum incoming and minimum outgoing secants give exactly the weak closed and strict open support intervals. All cuts of any flag occur iff successive block endpoint tests are strict. Splice their local filtrations, with no extras iff all blocks are semistable. | NeuralCalibration.stable takes two supports, abstract rank laws, submodularity and error bounds. SlopeProof.nested_gap uses integer score premises. | Section discreteness, attainment, submodularity, metric quotient, vertex characterization and arbitrary flag splicing. | Abstract logical reduction only |
| [Theorem 3.1](arithmetic-persistence.md#3-sharp-universal-thresholds), L128 | For any old interior vertex and $m$, survival for every intermediate subgroup iff a common strict price exists iff $g_i\gt\log_2 m$. Both intervals, midpoint and simultaneous endpoint loss. | ArithmeticPersistence.common_prices, one_price and NeuralCalibration.persistence_iff assume control and tight increments, jointly for the last two. | A2.1, actual index bounds and a complement realizing the section scale and unchanged projection. | Abstract logical reduction only |
| [Theorem 3.2](arithmetic-persistence.md#prescribing-the-entire-quotient-type), L176 | For any cut and prescribed rational Smith factors in divisibility order, over all placements realize the maximum of adjusted incoming profiles and minimum of adjusted outgoing profiles together. Width, intervals and strict test follow. | LocalDegrees.grade_telescope, grade_compose are sums for supplied exponents. | A2.1, Smith reduction, layers, optimizing spans and integral completion through three nested spans. A given inclusion has its own endpoints. | Unformalized |
| [Corollary 4.1](arithmetic-persistence.md#4-a-distance-and-a-polygon-comparison), L293 | Minimum homothety spread for losing a fixed old vertex equals log of the ceiling of the exponential gap. Round to powers of $p$ for support at one prime. | — | A3.1, homothety invariance, spread and exact type of witness. | Unformalized |
| [Theorem 4.2](arithmetic-persistence.md#displacements-matched-by-flag-position), L330 | For every commensurable pair and every selection of size $j$, both ordered and relative-position shifts sum between the two extremal Smith log sums. Total equality, price inclusions and polygon bounds. | NeuralCalibration.sandwich, entry_bounds assume greatest winners, within-bounds and submodularity. | A2.1, A3.2 layer lemma, simultaneous rational basis and exterior filtration composition for the relative matching. | Abstract logical reduction only |
| [Theorem 5.1](arithmetic-persistence.md#5-counting-complete-prime-chains), L417 | For any marked stages, show independent uniform internal flags and independent deletion word of weight $p^{c(w)}/G$ by counting fibers. Survival iff all prefix endpoint tests hold. | BlockHermiteCounting.fixed_blocks counts static charts. | Reduction isomorphism, graded intersections, hyperplane lift choices, Gaussian normalization and A2.1. | Computationally checked examples only |
| [Corollary 5.2](arithmetic-persistence.md#5-counting-complete-prime-chains), L454 | For every selection of guaranteed cuts, local-time canonical histories are independent. Multiply arbitrary selected internal event probabilities. | — | A2.1, A3.1, A5.1 and coverage of all local times. | Unformalized |
| [Theorem 5.3](arithmetic-persistence.md#linear-extensions-in-every-rank), L501 | For each tuple of internal flags the minimal right prerequisites exist, define an acyclic order with the internal orders, and its weighted extensions are exactly passing words. | — | A5.1, monotone endpoints and terminal shift. | Unformalized |
| [Theorem 6.1](arithmetic-persistence.md#6-bounds-and-equality-cases), L545, equality tests L588 | For every vulnerable component prove the reverse mass lower bound, mean, pair and global complement upper bounds. Characterize sharpness by extrema at the swap, two hardest allowed pairs and all admissible mean pairs. | No general declaration. The exploratory script counts the binary plane examples. | A5.1–3, uniform Grassmannian images, graph count, positive fibers, realizing the prescribed prefix on a safe surrounding word. | Computationally checked examples only |
| [Theorem 7.1](arithmetic-persistence.md#7-when-no-block-can-split), L658 | Every modulus modification of a normalized grade of rank $n$ is semistable iff every proper section of rank $j$ has $v^n\ge m^{j(n-j)}$. Include the Smith variant and exact flag criterion. | — | Section and quotient index products, attainable extremes, A2.1, A3.1 and A3.2. | Unformalized |
| [Corollary 7.2](arithmetic-persistence.md#7-when-no-block-can-split), L682 | Some absolute $C$ works for all primes and all ranks one or at least $Cp^2$. The mean bound is attained for every prescribed increasing slope sequence, with the stated Haar limit for boundedly many grades. | No Lean import of Shapira–Weiss Prop. 3. The probability limit is an external mathematical input. | A6.1, A7.1, simultaneous Rankin estimate, positive measure, orthogonal realization, union bound and conditioning. | Unformalized |
| [Theorem 8.1](arithmetic-persistence.md#8-sharp-extrema-over-shapes), L736 | For all allowances in the stated neighborhood the cubic minimum equals coordinate avoidance and the root maximum equals the mean bound. Classify equality including zero allowance. | — | A5.1, A6.1, A8.2, duality and index exclusion, single-basis coupling, root minors, swap necessity. | Unformalized |
| [Lemma 8.2](arithmetic-persistence.md#an-integral-basis-for-nearly-minimal-sections), L757 | For $n\le n_0$ all sections of cost at most $n/(100n_0^3)$ of a normalized semistable lattice are coordinate in one integral basis. | — | Volume defect with index, angle contraction, triple exclusion, closure, exact integral sums and lifts from join-irreducibles. | Unformalized |
| [Theorem 8.3](arithmetic-persistence.md#an-exact-finite-description-for-arbitrary-gaps), L943 | For fixed prime and ranks produce a finite effective semialgebraic partition in squared gap factors for all attainable patterns and probabilities. Include attainment and decision for algebraic inputs. | — | A5.1, compact chart, uniform exterior bounds, saturated enumeration, sign tests and effective elimination. | Unformalized |
| [Proposition 9.1](arithmetic-persistence.md#9-other-arithmetic-paths), L1003 | For prescribed positive drops summing to rank and each fixed tuple of internal partial flags, count lifts by the allocation exponent in §9 and obtain the Gaussian total before filtering. | — | A5.1 reduction, independent graph lifts at each step, partial flag refinement and A2.1. | Unformalized |
| [Theorem 11.1](arithmetic-persistence.md#11-incremental-computation), L1203 | For any rational cuts and supplied true local canonical flags, projected metric computation and lifted bases reconstruct the global canonical flag iff the cuts are canonical. Discovery calls use only unresolved block ranks. | BlockQuotientMetric.block_metric_entry uses integer residual equations and a supplied orthogonal residual. | A2.1, saturated completion, projection composition, Schur complements, full preimages, cumulative covolumes and solver accounting. | Computationally checked examples only |

## Baseline dependency checks

[ArithmeticPersistence](../lean/LatticeFiltration/ArithmeticPersistence.lean) imports [NeuralCalibration](../lean/LatticeFiltration/NeuralCalibration.lean), whose Domains supplies ranks, meet, join, modularity and separation. Within quantifies over nested increments. A caller of common_prices must already prove the changed costs submodular and exhibit two tight increments. The quantifier exchange also requires simultaneous attainment. The integer part proves determinant_test, strict_floor, maximum_modulus and verify_cutoff for positive denominators and a supplied cross-product identity. Neither the slope interpretation nor the validity of any supplied filtration follows from those checks.

The [published comparisons](arithmetic-persistence.md#12-sources-proof-scope-and-paper-potential) have different domains. At the pinned arithmetic-control revision, ArithmeticFlagControlResults.tuple_multiplicity counts chart fibers with a stage predicate. In ForcedLatticeStages, rectangle and extreme_realized glue compatible records for supplied scores. In the finite-price project unique_iff uses attained Secants and rectangle_attained uses a rectangular cover. None is imported as the desired Euclidean theorem. The family of all placements, a single embedding and a fixed-bottom interval have different quantifiers.

For certificate specifications, keep the input canonicality obligation separate. Stage arithmetic is meaningful for a verified profile. Projected reconstruction needs the additional geometry of A11.1 and probability replay needs CCXXX 10.1. The Python tests check executions independently. No Lean theorem in the baseline verifies the Python runtime.

## Current results

Read the baseline table together with this update. [Replay instructions and scope](../geometry/README.md) give the model and the trust boundary. Unlisted rows retain their original status. The namespace for the geometric results is `Persistence`.

| Claim | Current status | Direct proof and remaining obligations |
| --- | --- | --- |
| 2.1 | Fully proved | `finite_sections`, `incoming_attained`, `outgoing_attained`, `separator`, `strict_separator` and `vertex_iff` give attainment and both intervals. `nested` and `Vertex.chain` order the respective minimizers and vertices. `first_iff` and `last_iff` identify the projected endpoint tests. `Cuts.passes`, `boundary_tests`, `reconstruction` and `exact_flag` prove the finite flag clauses, including the no-refinement criterion. |
| 3.1 | Fully proved | `persistence` assumes only the old interior vertex and positive modulus in a Euclidean lattice. `Between.bounds` compares nested projected increments. `worst_exists` splits a projection over the integers. `Worst.exact` and `persistence` prove simultaneous attainment. `faces` supplies the two supporting chords for `equality_loss` and `optimal_margin`. `Adjacent.face` identifies the slopes for consecutive vertices. |
| 3.2 | Fully proved for the orbit of prescribed factors | [SmithOrbit.lean](../geometry/Persistence/SmithOrbit.lean), `Smith.orbit`, gives simultaneous attainment, minimum signed width, common weak and strict price intervals and universal retention at any proper nonzero rational cut. The classification of abstract finite abelian groups is separate. |
| 4.1 | Fully proved for the ordinary and single-prime escape formulas | [EscapeSupport.lean](../geometry/Persistence/EscapeSupport.lean), `Escape.ordinary_classes` and `prime_classes`, give minima over actual losing lattices. The distance uses the least integral modulus after rational homothety. |
| 4.2 | Fully proved for the two matchings | [Relative.lean](../geometry/Persistence/Relative.lean), `Smith.relative` and `relative_prices`, start at commensurability. They give the subset inequalities, total equality, price inclusions and polygon bounds at integer ranks. The geometric matching uses the intrinsic joint multiplicities. The extension to changes of metric is separate. |
| 5.1 | Fully proved | For arbitrary marked cuts, `Profile.coverage`, `unique`, `projected`, `point_law`, `all_prefixes` and `survival_average` identify the actual projected histories and give the exact rational law. `FlagRepresentatives.chain_history` identifies the internal coordinate chains with complete flags. See [the chain calculation](prime-flags.md). |
| 5.2 | Fully proved | For a fixed representing chart, `Profile.independent` factors arbitrary events on the complete group walks. `vertex_onBlock_lift` and `vertex_onBlock_restrict` identify the internal canonical spans. `Profile.boundaries`, `group_splice`, `splice_history` and `factorization` derive the survival product for any choice of guaranteed old cuts. |
| 5.3 | Fully proved | `Profile.alpha_mono`, `beta_mono`, `initial`, `alpha_final` and `beta_final` give the geometric hypotheses of `PrimeFlags.linear_extensions`. `Profile.table_iff`, `extensions` and `weighted_survivors` in [Extensions.lean](../geometry/Persistence/Extensions.lean) give the least prerequisites, acyclicity, equivalence and exact count for a fixed tuple of internal chains. |
| 6.1 | Fully proved for the displayed bounds and three equality criteria | [MeanBounds.lean](../geometry/Persistence/MeanBounds.lean), [MeanEqualities.lean](../geometry/Persistence/MeanEqualities.lean) and [Complement.lean](../geometry/Persistence/Complement.lean) apply to the actual walks. The separate disjoint-pair product observation and the plane example are outside these theorems. |
| 7.1 | Fully proved | `uniform_semistable`, `uniform_power` and `fixSection_cost` treat the modulus interval. `uniform_block` and `uniform_flag` give the full flag criterion in scale-invariant costs. [SmithUniform.lean](../geometry/Persistence/SmithUniform.lean), `Smith.uniform`, proves the fixed-type section criterion, including equality. |
| 8.1 | Fully proved | [ShapeCube.lean](../geometry/Persistence/ShapeCube.lean), [ShapeMaximum.lean](../geometry/Persistence/ShapeMaximum.lean), [ShapeAvoid.lean](../geometry/Persistence/ShapeAvoid.lean) and [ZeroCube.lean](../geometry/Persistence/ZeroCube.lean) give the attained extrema and the zero-allowance classifications. The shape calculation below uses actual embedded walks. |
| 8.2 | Fully proved | `Adaptation.nearly_minimal` constructs one integral basis before quantifying over the sections. See [the projection argument](extremal-verification.md#integral-adaptation). The separate product-of-sines formula is not needed in this proof and remains open. |
| 8.3 | Partial | [ShapeRange.lean](../geometry/Persistence/ShapeRange.lean), `Profile.shape_extrema`, proves finiteness of the attainable probabilities and attainment of both extrema for the ranks and means of any exact profile. It ranges over all ambient realizations and counts actual walks. The [bounded basis and finite coordinates](#integral-coordinates) cover the first-loss configurations. The semialgebraic partition, passing patterns and effective decision procedure remain open. |
| 9.1 | Fully proved for prescribed partial walks | `Profile.prescribed_paths`, `partial_sum` and `partial_drops` count the actual lifts and those retaining the marked spans, with the Gaussian multinomial denominator. Conditional factorization and general finite quotients are separate. |
| 11.1 | Fully proved for the mathematical reconstruction criterion | `Cuts.basis`, `schur_integral`, `schur_empty`, `project_twice`, `quotient_section`, `full_lift`, `lift_rows`, `lift_basis`, `quotient_volume`, `reconstruction` and `boundary_tests` give the metric, full integral preimages, cumulative volumes and the iff. By `block_rank` the local problems have exactly the rank differences. This is a specification using the true local vertices. No trace of an executable solver, Smith reduction algorithm, runtime bound or Python implementation has been verified. |

### Shape extrema

For any exact profile, `Profile.Near` takes any common rank bound $n$ and requires the vulnerable allowances to be at most $1/(100n^3)$. By `near_cut` this implies the hypothesis of `shape_minimum`. The latter identifies the minimum over all realizations with a coordinate avoidance count divided by the total number of flags. The two sides of each interior grade use the same flag. At zero allowance `zero_cube` and `ambient_probability` characterize minimizers by orthonormal integral bases on the incident grades.

[RootProfile.lean](../geometry/Persistence/RootProfile.lean) realizes the normalized root Gram matrix $G(1)$ in every grade while preserving the ordered ranks and means. [RootBound.lean](../geometry/Persistence/RootBound.lean) uses the minor estimate for the deformation and a logarithmic supporting line to exclude every proper nonzero cheap section. Orthogonal complementation supplies the dual estimate. `root_attains` and `shape_maximum` give attainment and equality of the mean and avoidance bounds. `shape_avoid_iff` characterizes equality by proper section costs, and `shape_avoid_zero` gives stability on exactly the incident grades, with no restriction on the others. The shape chamber algorithm for arbitrary gaps is separate.

### Integral coordinates

[FirstLossBasis.lean](../geometry/Persistence/FirstLossBasis.lean) proves `FirstLoss.finite_coordinates` for every normalized lattice given a length bound on an integral basis. At fixed rank, basis bound and length cutoff, a single finite set contains the coordinates of every vector below the cutoff. `bounded_basis_coordinates` derives both bounds for [CCXXX configurations](extremal-verification.md#first-geometric-obstruction) with bounded allowance. Their independent short vectors supply a frame. An effective basis bound for arbitrary grades, exterior-coordinate bounds, saturated enumeration, sign tests and effective elimination remain open.

### Smith placements and relative position

[SmithCost.lean](../geometry/Persistence/SmithCost.lean) works in a real basis whose integer span is the first lattice. Scaling those generators by positive real factors gives the second. Successive ratios must be integral. This includes rational factors below one. The total change follows from the actual Gram determinant. At each pivot take the coordinatewise maximum of the diagonal and the constant pivot. This constructs a common sublattice. Monotonicity of three nested increments bounds each subquotient by its two pivot comparisons, giving the smallest and largest sums.

[SmithOptimization.lean](../geometry/Persistence/SmithOptimization.lean) attains both adjusted means by taking a finite union of score sublevels over the possible ranks. Optimizing over all spans is equivalent to optimizing at each rank and then over ranks, since the adjustment is constant at each rank. [SmithPlacement.lean](../geometry/Persistence/SmithPlacement.lean) uses one integral basis adapted to the three optimizing spans. A permutation puts the largest and smallest factors on disjoint blocks. [SmithSection.lean](../geometry/Persistence/SmithSection.lean) computes the actual intersections and their Gram determinants. For uniform semistability the adverse placement instead assigns the smallest factors to whichever section is being tested.

[SmithInitial.lean](../geometry/Persistence/SmithInitial.lean) clears a common scale and obtains a positive diagonal from full-rank integral bases. [SmithPair.lean](../geometry/Persistence/SmithPair.lean) replaces a pair of entries by their gcd and lcm while preserving both lattices. A lexicographically least attainable diagonal therefore has integral successive ratios. [SmithPresentation.lean](../geometry/Persistence/SmithPresentation.lean) removes the scale. It proves uniqueness because each prefix log sum is the minimum cost change among all rational sections of that rank. This is an existence proof. It gives no runtime bound for Smith reduction.

[EscapeMetric.lean](../geometry/Persistence/EscapeMetric.lean) proves homothety invariance, symmetry, the triangle inequality and the zero criterion on commensurable pairs. `Escape.smith_distance` gives the spread of the extreme log factors. The exact nearest losses come from the adverse section and projection in §3.1. The valuation sum and the interpretation by building distances have no separate formal proof here.

[SmithLabels.lean](../geometry/Persistence/SmithLabels.lean) constructs the ordered labeling and telescopes the actual canonical means with multiplicity. [GeometricMatching.lean](../geometry/Persistence/GeometricMatching.lean) constructs the other matching from the mixed differences of intersection ranks. [SmithPrice.lean](../geometry/Persistence/SmithPrice.lean) compares supporting spans at each price. The sum of the matched maxima is bounded by the cost of the common sublattice. Subtracting either total gives both bounds at a pivot. This proof avoids exterior powers and does not require an integral basis simultaneously adapted to two flags.

### Partial walks

[PartialWalk.lean](../geometry/Persistence/PartialWalk.lean) uses inclusions with actual relative indices. [PartialTransport.lean](../geometry/Persistence/PartialTransport.lean) applies the endpoint tests only at the given states. [PartialWalkTuple.lean](../geometry/Persistence/PartialWalkTuple.lean) starts from independently specified internal paths, computes the allocations and counts their lifts. It permits zero local drops. The exponents in the stored path are in insertion order. Reverse them for the chapter's deletion order.

### Mean bounds on the original histories

For an exact profile, `Profile.mean_probability` counts all walks, proves positivity of the denominator and bounds the rational probability of retaining every old vertex. At local deletion count $h$, `state_index` and `localGrade_index` compute the index $p^h$ in the actual projected lattice. Then `localGrade_mean` and `bracket` identify the mean and put it between the two endpoints. The ordered test uses the same internal chain on both sides of each grade. The proof reverses the stored word before taking prefixes.

The lower bound is the mass of the reverse deletion order. The first upper bound is the mass passing every mean test. The next excludes every vulnerable pair completed on the left before the right starts. Equality with each bound is characterized over **all scheduled words and internal chains** by positivity of each fiber. [Through.lean](../geometry/Persistence/Through.lean) constructs schedules that isolate any specified pair of local counts. `Profile.local_equalities` gives the swap test for the reverse bound, the comparisons at every admissible local mean pair and the two hardest states for avoidance. Independent quantification over the incident histories expresses the extrema.

[AdjacentMass.lean](../geometry/Persistence/AdjacentMass.lean) computes the exact adjacent-pair mass even with other grades present. `Profile.avoids_bound` and `Profile.complement_bound` prove the adjacent and cumulative-rank estimates. The latter is strict with a third grade. The proof compares Gaussian fractions using the actual rank of the old span. The direct two-block graph count remains available as `PrimeFlags.complement_count`.

### API and external premises

For a genuine adjacent pair of grades, `canonical_test` in [Certificate.lean](../geometry/Persistence/Certificate.lean) interprets the powered squared-volume ratio in `stage_persistence`. The bridge uses `Face.log_squared`, `log_ratio`, `gram_vol` and `quotient_volume`. `stage_tie` constructs a losing lattice and `verify_boundary` proves the bracketing test for every positive modulus. The original integer checker remains separate. It requires the exact rational encoding. Merely checking a list of ranks and determinants cannot certify the input geometry.

The A11.1 results justify the mathematical reconstruction in `refine_small_sections` given correct local answers. The proof of the [weighted recurrence](prime-flags.md#weighted-recurrence-and-recombination) counts the original histories for a supplied prefix predicate. The [probability certificate](extremal-verification.md#probability-certificate) has a separate executable Lean reference using joint flag enumeration. The [joint endpoint proof](extremal-verification.md#joint-endpoint-compression) now covers finite differences and threshold rows. The Gaussian formula for the cumulative counts and the Python implementation remain open. No execution of the three Python functions is identified with a Lean function.

For A7.2, [Shapira and Weiss, Proposition 3, p. 876](https://www.numdam.org/item/10.1016/j.crma.2014.08.019.pdf#page=2) gives the simultaneous estimate for covolumes raised to the reciprocal rank. Its normalization matches the chapter. There is no imported Lean proof of this estimate here. The measure limit, its conditioning, and attainment for all prescribed slopes remain outside the checked results.
