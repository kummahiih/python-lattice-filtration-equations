# Canonical lattice filtration equations

A small classical research prototype that computes exact canonical filtrations of selected Euclidean lattices and expresses the resulting inclusion graphs with [python-category-equations](https://github.com/kummahiih/python-category-equations). Inspired by the canonical filtration used in Anthropic's November 2026 [lattice research](https://github.com/anthropics/formal-math/tree/main/lattices), not an implementation of its quantum algorithm or a cryptographic attack.

## Research objective: a Minimum Description Length test

The primary research question is whether category equations provide a
more economical mathematical language, rather than merely another way
to draw relationships. The test corpus is the filtration-related mathematical proof structure
of Anthropic's *Galactic quasi-polynomial quantum algorithms for integral
and module lattices*, rather than every argument in the paper. Complete
the selected source-grounded translations; then clean, consolidate and
simplify the proofs before evaluating the result. See the
[proof index](doc/source-proof-index.md) and
[continuation prompt](doc/continuation-prompt.md).

Three nested corpora measure whether reuse amortizes the notation cost:

| Corpus | Subject-defined scope |
| --- | --- |
| A | Section 10, canonical filtration theory and its necessary dependencies |
| B | A plus structural determinant and filtration mathematics of Section 11 and relevant dependencies |
| C | B plus the broader structural theory of tensor products, Weyl filtrations, weighted flags and maximal slopes, emphasizing Sections 20, 21 and 25 and their dependencies |

Record a precise item manifest and dependency closure before measuring
compression. Preserve the existing translations but defer unrelated
material. Include all difficult proofs in the selected scope, not only
proofs that compress well. Report each corpus separately and distinguish
any preliminary results from conclusions about the expanded theory.
Do not claim whole-paper coverage from this subject-defined selection.

Start with the [MDL corpus manifest and Corpus A audit](doc/mdl-corpus-manifest.md). The preliminary comparison follows the audited A corpus and does not wait for B or C.

**Falsifiable hypothesis:** category equations reduce the total
description length of the theory while preserving its deductive content.
The cost of introducing the notation, its semantics, inference rules
and any additional mathematical certificates must be earned back by
reuse across the proofs. A short expression that omits an essential
geometric premise or shifts its proof into a helper library is not a
compression of the same theory.

Compare four presentations of the same corpus:

| Presentation | Role |
| --- | --- |
| Original Anthropic proof | Unmodified reference baseline |
| Cleaned conventional proof | Strong baseline, with the same opportunity for simplification |
| Cleaned category-equation proof | Test of the notation |
| Hybrid proof | Identify where the notation helps and where ordinary mathematics is simpler |

Use a fixed common background and a declared encoding. Count definitions,
reusable lemmas, proof rules and proof bodies once per presentation, including
any extra machinery needed to interpret or verify them. Compare equivalent
statements and hypotheses, not just selected examples or diagrams.
Use normalized mathematical tokens and counts of independent definitions
and rules as diagnostic measures; use a fixed, reproducible code length in
bits (including language-specific overhead and any dictionary/model costs)
as the primary MDL-inspired comparison. Formal proof size under comparable
libraries and automation is a separate corroborating measure.

Freeze the corpus, encoding, shared background, evaluation rules and
decision criterion before final scoring, and give the conventional and
category-equation versions comparable simplification effort. Report both
absolute and relative lengths, the amortization of notation costs and
sensitivity to reasonable alternative encodings. These are practical
MDL-inspired measurements, not exact Kolmogorov complexity or a proof of
global shortestness.

If the cleaned category-equation presentation does not beat the cleaned
conventional baseline after all required costs are included, reject the
compression hypothesis for this corpus and protocol. A hybrid improvement
would support only selective usefulness, not superiority of the full
notation. A negative result is an intended possible outcome, not a reason
to change the metric or selectively remove difficult proofs. Machine
verification, proof discovery and pedagogical benefits are distinct
hypotheses and must not be inferred from length alone.

### Paranoid proof cross-check

`--paranoid` is the review standard, not a command-line option.
Before scoring, read each proof against the pinned paper and check
that all four presentations prove the same claim under the same
hypotheses. Verify every dependency, quotient metric, sign, strict
endpoint and rank-zero convention. Try to break each shortcut with
a boundary case or a counterexample, especially when two diagrams
have the same shape. Record which steps Lean actually verifies and
which it assumes. Keep the scores hidden while reviewing, and do
not score while a material discrepancy is open. See the [review queue](research/mdl/corpus-a/REVIEW-QUEUE.md)
and the [threshold residual counterexamples](doc/mdl-threshold-residual-review.md).

The [revised MDL results](research/mdl/category-v2/PILOT-RESULTS.md)
are the reported comparison for A, B and C. The category proofs are
4.23%, 3.17% and 2.20% larger than the cleaned conventional proofs,
respectively. The hybrid ties conventional in all three. The revised
presentation replaces duplicate graph explanations; it is a
post-hoc comparison of the same selected proofs and fixed encoding.

The same [comparison chart](research/mdl/category-v2/PILOT-RESULTS.md)
also reports [Corpus D](research/mdl/corpus-d/PILOT-RESULTS.md), a
separate workload for equally factored inputs and local quotient queries.

The [optimization operation map](research/mdl/corpus-e/OPERATION-MAP.md)
traces the D operations and related A–C proof sites before a matched
optimized comparison. See the [complete paired results](research/mdl/corpus-e/PILOT-RESULTS.md).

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

## Research and worked examples for human reasoning

One continuous collection (I–LXXVII) develops both directions of the same approach: exact lattice geometry expressed in category equations, and category equations used to discover, simplify and deduce mathematical structures with geometric certificates. Each collection explains its mathematical premises, examples, verification and limits; the runnable modules reproduce the corresponding experiments.

1. [I — Canonical filtration and symbolic equations](doc/worked-lattice-examples.md): Canonical stages, equal-slope refinements, optional paths, boundary termination, subtraction and changes of basis, with exact lattice metadata and checked inclusions.
    Run `python -m lattice_filtration_equations.examples`.
2. [II — Advanced lattice examples](doc/advanced-lattice-examples.md): Summand interleavings, slope merging, meet/join and exact projected quotient maps, with solver comparisons.
    Run `python -m lattice_filtration_equations.advanced_examples`.
3. [III — Duality and oblique decompositions](doc/dual-lattice-examples.md): Rational quotient metrics, dual canonical flags and annihilator reversal of refinement diagrams.
    Run `python -m lattice_filtration_equations.dual_examples`.
4. [IV — Coupled lattice components](doc/coupled-lattice-examples.md): Certify supplied higher-rank flags in coupled semistable components and select the canonical subdiagram symbolically.
    Run `python -m lattice_filtration_equations.coupled_examples`.
5. [V — Automatic lattice-block discovery](doc/automatic-discovery.md): Bounded discovery of mixed rank-two blocks in coupled higher-rank metrics, flag certification and upstream solver comparisons.
    Run `python -m lattice_filtration_equations.discovery`.
6. [VI — Collective signed relations](doc/collective-relations.md): Discover relations across three components and rank-one/two flags without a prescribed pairing; symbolic selection and metric expansion.
    Run `python -m lattice_filtration_equations.collective`.
7. [VII — Typed transformation calculus](doc/transformation-calculus.md): Lattice maps, changes of basis, quotient projections, duality and metric cancellation; exact path equality and commuting-diagram checks alongside graph rewriting.
    Run `python -m lattice_filtration_equations.transformations`.
8. [VIII — Symbolic transformations and saturation](doc/symbolic-transformations.md): Typed map expressions, bounded semantic-class saturation, checked algebraic witnesses and pullback metric expansions.
    Run `python -m lattice_filtration_equations.symbolic_examples`.
9. [IX — Exact parametric families](doc/parametric-families.md): Symbolic parameter regions for equal coupled A2 components and a three-component LDL family, rational specializations and equal-slope merging by the extension theorem.
    Run `python -m lattice_filtration_equations.parametric`.
10. [X — Equal-component classification](doc/equal-family-classification.md): Classify the rank-four family by swap and A2 rotation symmetry, including a semistability proof for the entire weak-coupling region.
    Run `python -m lattice_filtration_equations.equal_classification`.
11. [XI — Unequal-component classification](doc/unequal-family-classification.md): Classify every positive binary K tensor A2 by rotation-invariant planes and exact rank-two reduction.
    Run `python -m lattice_filtration_equations.unequal_classification`.
12. [XII — Larger A2 quotient blocks](doc/a2-larger-blocks.md): Certify supplied A2 tensor flags with rank-four semistable quotient blocks; rank-six parameter regions and equality walls.
    Run `python -m lattice_filtration_equations.a2_blocks`.
13. [XIII — Collective incidence and quotient derivations](doc/graph-relations.md): Start from genuine category terms, discover exact collective relations, check boundary-preserving rewrites against direct column grouping and construct a typed quotient.
    Run `python -m lattice_filtration_equations.graph_relations`.
14. [XIV — Deduction of missing category equations](doc/graph-completion.md): Reconstruct binary neighborhoods from exact Gram kernels and integer relations, including weighted carries, ambiguity and infeasibility. Distinguish constrained completion from equality rewriting.
    Run `python -m lattice_filtration_equations.graph_completion`.
15. [XV — Compositional deduction](doc/compositional-deduction.md): Construct a full adder, balanced chains, cyclic and residual deductions with replayable proofs and simultaneous controls.
    Run `python -m lattice_filtration_equations.deduction_examples`.
16. [XVI — Automatic premise discovery](doc/kernel-deduction.md): Discover compositional category-equation deductions by bounded sparse search in a supplied Gram kernel, with raw-basis, redundant-pool and simultaneous-decoding controls.
    Run `python -m lattice_filtration_equations.kernel_examples`.
17. [XVII — Adaptive premise selection](doc/adaptive-deduction.md): Choose certified kernel premises using currently observed neighborhoods and actual category-expression costs; compare against static and simultaneous controls.
    Run `python -m lattice_filtration_equations.adaptive_examples`.
18. [XVIII — Signed category formula synthesis](doc/formula-synthesis.md): Derive compact difference, complement and residual-update constructions and bounded formulas from certified binary premises; verify contextual repair and compare proof costs.
    Run `python -m lattice_filtration_equations.formula_examples`.
19. [XIX — Partially observed category equations](doc/masked-deduction.md): Propagate individual observed incidences and exact Gram cardinalities into restricted category constructions, distinguishing absence from missing information.
    Run `python -m lattice_filtration_equations.masked_examples`.
20. [XX — Off-diagonal overlap deductions](doc/overlap-deduction.md): Use certified Gram intersections as active category premises, retain product facts separately from bits, and compare against bit-only and independent full-Gram controls.
    Run `python -m lattice_filtration_equations.overlap_examples`.
21. [XXI — Projected overlap deductions](doc/projection-deduction.md): Project certified local kernel choices and product facts into tighter overlap bounds, deriving positive category incidences with replayable provenance and independent prefix controls.
    Run `python -m lattice_filtration_equations.projection_examples`.
22. [XXII — Categorical foundations](doc/categorical-foundations.md): Prove a balanced ordinary fragment is an ordered monoid, realize a strict monoidal refinement category and a typed Karoubi subcategory, and identify an exact Gram functor on relabelings and its limits.
    Run `python -m lattice_filtration_equations.categorical_examples`.
23. [XXIII — Idempotents and categorical completion](doc/categorical-completion.md): Classify all balanced idempotents and their isomorphisms, characterize splitting, identify the nonpassing Karoubi category with edge-set cospans up to equivalence, and establish a categorical product criterion.
    Run `python -m lattice_filtration_equations.completion_categories_examples`.
24. [XXIV — Passing arrows and adjunctions](doc/passing-categories.md): Describe all Karoubi hom-sets, characterize the nonpassing factorization ideal and exact partial reflection/coreflection domains, and exhibit tensor and edge-functor obstructions.
    Run `python -m lattice_filtration_equations.passing_categories_examples`.

25. [XXV — Hom lattices and zero completions](doc/hom-enrichment.md): Derive canonical dependency posets, finite distributive hom lattices, join enrichment, explicit meet and absorption obstructions, free quantaloid completion and the separate ideal quotients.
    Run `python -m lattice_filtration_equations.hom_enrichment_examples`.

26. [XXVI — Categorical residuation](doc/residuation.md): Solve typed compositional inequalities directly by allowed boundary and edge bits; characterize exact factors by output-cover clauses, and derive products of principal ideals with actual category terms.
    Run `python -m lattice_filtration_equations.residuation_examples`.

27. [XXVII — Simultaneous category equations](doc/simultaneous-equations.md): Intersect fixed-factor residual caps, characterize greatest simultaneous solutions by their coordinate projections, derive maximal solutions by increasing sweeps, and compile coupled products to generator conflicts and exact covers.
    Run `python -m lattice_filtration_equations.simultaneous_equations_examples`.

28. [XXVIII — Repeated variables and exact equations](doc/exact-equations.md): Derive square root intervals and repeated-variable conflicts, compile shared exact equations into dependency/cover constraints, and verify bounded complete search and incomparable minimal solutions.
    Run `python -m lattice_filtration_equations.exact_equations_examples`.

29. [XXIX — Square closure and safe substitution](doc/square-closure.md): Derive cross-term defects, the greatest nucleus domain containing passing endomorphisms, and a canonical root quotient; exhibit a metric and contextual obstruction.
    Run `python -m lattice_filtration_equations.square_closure_examples`.

30. [XXX — Translation of the canonical-filtration proof](doc/slope-proof-translation.md): Reconstruct Theorem 10.1 via score cuts, derive the high-to-low rectangle and its residual, and test exact finite models and Lean lemmas.
    Run `python -m lattice_filtration_equations.slope_proof`.
31. [XXXI — Source audit and the parallelogram rule](doc/slope-source-audit.md): Audit XXX against Paper 1, translate Lemma 10.10, and separate the quotient diamond from metric and index certificates. See the [whole-paper proof index](doc/source-proof-index.md).
    Run `python -m lattice_filtration_equations.slope_source_audit`.
32. [XXXII — Additivity, finite index, and images](doc/degree-laws-translation.md): Translate the common metric dependencies of slope vanishing and the parallelogram rule, with an exact quotient-factorization example and a norm-versus-volume control.
    Run `python -m lattice_filtration_equations.degree_laws`.
33. [XXXIII — Dual lattices and slope reversal](doc/slope-duality-translation.md): Reverse the typed quotient triangle and verify the two annihilator isometries with a nonorthogonal Gram. Connect the result to the dual canonical filtration.
    Run `python -m lattice_filtration_equations.slope_duality`.
34. [XXXIV — Tensor products, exterior powers, and scaling](doc/degree-products-translation.md): Use a frozen incidence calculation to verify exterior multiplicities, with exact Kronecker and compound determinants and weighted scaling controls.
    Run `python -m lattice_filtration_equations.degree_products`.
35. [XXXV — Finiteness of bounded-degree submodules](doc/slope-finiteness-translation.md): Compare Grayson's exterior-power proof with the original Lean reduced-basis proof, then certify exact primitive planes in a bounded exterior box.
    Run `python -m lattice_filtration_equations.slope_finiteness`.
36. [XXXVI — Strict canonical-polygon criterion](doc/slope-polygon-criterion-translation.md): Use a frozen rectangle residual to select the two cap neighbors; check exact examples that separate strictness, concavity and majorization.
    Run `python -m lattice_filtration_equations.slope_polygon_criterion`.
37. [XXXVII — Candidate polygons and stage recovery](doc/slope-candidate-polygon-translation.md): Recover true stages above a strict error threshold, with exact finite envelopes and a sharp failure at equality.
    Run `python -m lattice_filtration_equations.slope_candidate_polygon`.
38. [XXXVIII — Slope vanishing through the image](doc/slope-vanishing-translation.md): Factor through the true kernel quotient and restricted image; check the strict cutoff, the saturation loss, and a false bound from a principal Gram block.
    Run `python -m lattice_filtration_equations.slope_vanishing`.
39. [XXXIX — Threshold term via projection vanishing](doc/slope-threshold-projection-translation.md): Compare tied maximizers, explain strictness from maximal rank, and distinguish a typed zero projection from its unchanged graph.
    Run `python -m lattice_filtration_equations.slope_threshold_projection`.
40. [XL — Shifted maps and chain bounds](doc/slope-shift-chain-translation.md): Infer and test a missing quotient arrow, contrast zero and nonzero controls, and compare the recurring projection proofs.
    Run `python -m lattice_filtration_equations.slope_shift_chain`.
41. [XLI — Threshold cuts and the canonical polygon](doc/slope-canonical-polygon-translation.md): Distinguish supporting faces from vertices and derive the opposite dual cut by complement and reversal.
    Run `python -m lattice_filtration_equations.slope_canonical_polygon`.
42. [XLII — Euclidean and module filtrations](doc/slope-module-bridge-translation.md): Use isometry invariance and field dimension to identify module steps, and test the original orthogonal example and a Gaussian tied cut.
    Run `python -m lattice_filtration_equations.slope_module_bridge`.
43. [XLIII — Hermitian definitions and normalization](doc/hermitian-definition-concordance.md): Track place weights, top ideals and quotient metrics, with a mixed-place exact control and an explicit Euclidean convention.
    Run `python -m lattice_filtration_equations.slope_place_concordance`.
44. [XLIV — The Euclidean threshold sublattice](doc/euclidean-threshold-translation.md): Transport the closed/strict cut to determinant units and check how short-vector containment differs from membership.
    Run `python -m lattice_filtration_equations.slope_euclidean_threshold`.
45. [XLV — Successive determinants and minima](doc/successive-determinants-translation.md): Compare rank cutoffs, prefix products, reciprocal dual slots and the analytic bounds, with ties and skew controls.
    Run `python -m lattice_filtration_equations.slope_successive_determinants`.
46. [XLVI — Module lines and rational comparisons](doc/module-lines-determinant-translation.md): Separate cyclic generation, saturation, strict Hadamard, and the positive-power comparison.
    Run `python -m lattice_filtration_equations.slope_module_lines`.

47. [XLVII — Gaussian mass and reciprocal width](doc/gaussian-mass-translation.md): Separate the Poisson identity from the finite shell count, and certify two opposite width comparisons with rational bounds.
    Run `python -m lattice_filtration_equations.gaussian_mass`.

48. [XLVIII — Gaussian tail and moment bounds](doc/gaussian-tilt-translation.md): Follow quadratic and linear changes of weight; compare the analytic conditions with exact rational counterexamples.
    Run `python -m lattice_filtration_equations.gaussian_tilt`.

49. [XLIX — Ball cutoffs and Gaussian row bounds](doc/gaussian-envelopes-translation.md): Transfer the quadratic tail to a different metric and use a shifted row envelope, not a centered product equality.
    Run `python -m lattice_filtration_equations.gaussian_envelopes`.

50. [L — Proper-subspace mass](doc/gaussian-subspace-translation.md): Compare two normal stretches, track the inverse scale on the dual, and check a proper-subspace mass comparison exactly.
    Run `python -m lattice_filtration_equations.gaussian_subspace`.

51. [LI — One lattice with two module structures](doc/module-definition-concordance.md): Square the signed action, identify a new primitive invariant sublattice, and verify its metric quotient.
    Run `python -m lattice_filtration_equations.module_definition`.

52. [LII — Lattice, dual, and relative form conventions](doc/lattice-conventions-concordance.md): Separate Gram determinant from covolume, integral pairing from unimodularity, and relative norm from trace.
    Run `python -m lattice_filtration_equations.lattice_conventions`.

53. [LIII — Gaussian laws in primal and dual coordinates](doc/gaussian-definition-concordance.md): Transport the inverse operator as a Gram form and certify a shifted normalizer with exact intervals.
54. [LIV — Isometry congruence and admitted projections](doc/isometry-congruence-translation.md): See why modulus two loses strict shortening and why orthogonal support does not decide dual integrality. Run `python -m lattice_filtration_equations.isometry_congruence`.
55. [LV — Commuting projections and unimodular summands](doc/boolean-projection-translation.md): Derive the projection Boolean algebra and its relative greatest element, with executable support operations. Run `python -m lattice_filtration_equations.projection_boolean`.
56. [LVI — Exact trace-form and degree comparisons](doc/trace-degree-translation.md): Detect definiteness at all real places using one rational form, and compare degrees without evaluating logarithms. Run `python -m lattice_filtration_equations.trace_degree`.
57. [LVII — Transport a spectral lower bound across real places](doc/spectral-transport-translation.md): Use the trace basis weights to obtain an exact dyadic bound, with a counterexample to using the rational bound unchanged. Run `python -m lattice_filtration_equations.spectral_transport`.
58. [LVIII — Hermite basis size and quotient Gram forms](doc/hermite-size-translation.md): Bound the coordinate basis from metric volume and distinguish a surviving quotient connector from integral primitivity. Run `python -m lattice_filtration_equations.hermite_size`.
59. [LIX — Trace-dual coordinates and a placewise error bound](doc/trace-dual-coordinates-translation.md): Read the dual basis off the trace weights, and distinguish an error guarantee from minimization. Run `python -m lattice_filtration_equations.trace_dual_coordinates`.
60. [LX — A norm-two element and its prime quotient](doc/prime-two-translation.md): Use the Chebyshev recurrence to compute a field norm, then contrast the prime quotient with a quotient containing a nilpotent. Run `python -m lattice_filtration_equations.prime_two`.
61. [LXI — Normalized covolume and line degree](doc/normalized-covolume-translation.md): Derive the trace-basis volume factor, compare a saturated line with one vector, and preserve the fixed denominator after masking a zero place. Run `python -m lattice_filtration_equations.normalized_covolume`.
62. [LXII — The same Euclidean lattice over the real subfield](doc/real-subfield-translation.md): Recover the field-valued metric by trace pairing and transfer the canonical filtration through the same Euclidean quotients. Run `python -m lattice_filtration_equations.real_subfield`.
63. [LXIII — Positive integral forms and slope bounds](doc/integral-form-bounds-translation.md): Compose the dual slope estimate and distinguish tensor from exterior eigenvalue products with an exact distinct-pair residual. Run `python -m lattice_filtration_equations.integral_form_bounds`.
64. [LXIV — Shared-basis flags and Weyl lines](doc/flag-lines-translation.md): Derive column multiplicities and distinguish a shared-basis flag from an arbitrary tensor product.
    Run `python -m lattice_filtration_equations.flag_lines`.
65. [LXV — The determinant of a module-lattice intersection](doc/module-intersection-determinant.md): Reuse the image and index comparison with an exact nonprimitive image and a zero-kernel case. Run `python -m lattice_filtration_equations.module_intersection`.

66. [LXVI — Weak duality on a saturated flag line](doc/weak-duality-translation.md): Use a supplied uniform unit-flag comparison to bound the line degree. Contrast a nonintegral form and a check of only one coordinate flag. Run `python -m lattice_filtration_equations.weak_duality`.

67. [LXVII — Column weights and highest-weight transport](doc/weyl-weights-translation.md): Separate the ambient tensor basis from its Weyl dimension, retain repeated weight slots, and compare the actual metric transport. Run `python -m lattice_filtration_equations.weyl_weights`.

68. [LXVIII — Ordered weak Weyl components and tableau tests](doc/weak-weyl-criterion-translation.md): Distinguish metric block decomposition from ordered integral agreement and test right-to-left tableau prefixes. Run `python -m lattice_filtration_equations.weak_weyl_criterion`.

69. [LXIX — Semistandard pseudo-bases and the Pieri norm](doc/semistandard-pieri-translation.md): Distinguish signed row selectors from integral straightening, derive the Pieri squared scale and telescope its ordered products. Run `python -m lattice_filtration_equations.pieri_norms`.

70. [LXX — Assembly of the weak Weyl filtration](doc/weak-weyl-assembly-translation.md): Use integral triangular tests, interleaved Pieri bounds and equal-target Gram–Schmidt in the correct order. Run `python -m lattice_filtration_equations.weak_weyl_assembly`.

71. [LXXI — Rectangular tensor squares and affine-chart minors](doc/tensor-square-chart-translation.md): Compare signed exterior transfer with a chart difference, and distinguish the highest-vector, parity and saturation deductions. Run `python -m lattice_filtration_equations.tensor_square_chart`.

72. [LXXII — Chart coefficient spaces and tensor norm bounds](doc/tensor-square-norms-translation.md): Use the same polynomial at two admissible widths to prove rank and norm bounds with exact hook-content controls. Run `python -m lattice_filtration_equations.tensor_square_norms`.

73. [LXXIII — Joint orbit moments and filtered forms](doc/filtered-forms-translation.md): Use one finite quadrature for three simultaneous moment identities and distinguish the integral triangular lift from an isolated component. Run `python -m lattice_filtration_equations.filtered_forms`.

74. [LXXIV — Tensor-power filtrations and minimal isotypic components](doc/tensor-power-filtration-translation.md): Compose the ordered filtration, distinguish minimality from a total order, and keep the first tensor factor fixed in the norm bound. Run `python -m lattice_filtration_equations.tensor_power_filtration`.

75. [LXXV — Weighted flags and their optimum](doc/weighted-flags-translation.md): Use a common compatible basis, distinguish strict decay from a zero exponent, and prove rationality and global uniqueness of the optimum. Run `python -m lattice_filtration_equations.weighted_flag_certificate`.

76. [LXXVI — The optimal flag and a minimal isotypic component](doc/isotypic-flag-translation.md): Use strict dominance, opposite-weight pairing and the supplied invariant criterion to prove occurrence. Run `python -m lattice_filtration_equations.isotypic_flag`.

77. [LXXVII — Flag-line degrees and maximal Weyl slopes](doc/maximal-slopes-translation.md): Use tensor-power amplification to bound maximal slope, and separate existential transference from the rational hexagonal check. Run `python -m lattice_filtration_equations.hexagonal_slope_control`.

78. [LXXVIII — Local quotients of factored lattices](doc/factored-lattice-d.md): Read a quotient from a factored block or graph without expanding unrelated rows. Run `python -m lattice_filtration_equations.factored_lattice`.

79. [LXXIX — Reusing a lattice factorization](doc/optimized-lattice-e.md): Keep unaffected blocks through determinant, repeated quotient and dual queries, and compare the ordinary rank-one and graph-local shortcuts.

## Dependency security

See the [dependency vulnerability assessment](doc/vulnerability-assessment.md)
for the reviewed dependency inventory, known advisories, CI hash checks and
residual risks. [AGENTS.md](AGENTS.md) links the research and security guidance
for contributors and coding agents.

## Research directions

[Continuation prompt](doc/continuation-prompt.md): research checkpoint and next experiments for the unified collection above.

[Research neighbors](neighbors.md): collected references on description length,
lattice filtration, graph expressions and related methods.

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

This project is released under the [MIT License](LICENSE). Third-party material retains its original license and copyright notices; see [lean/UPSTREAM-LICENSE](lean/UPSTREAM-LICENSE) for the upstream Lean material. Dependencies retain their respective licenses.
