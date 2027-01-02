# Documentation index

[README](README.md) · [API examples](#api-examples) · [Research chapters](#research-chapters) · [All Markdown files](#all-markdown-files)

Start with the [introduction](doc/introduction.md) for the lattice definitions or
[install the library](doc/api-examples.md#install-and-run) to try the examples.
For a particular file or chapter number, search this page for its name or number.

## API examples

Try changing one entry of the default Gram matrix. Replacing 16 by 4
shortens the last vector to length 2. Now two directions enter together.
Can you still recognize the jump when neither direction is a basis vector?

| Try it in Python | What to check in the worked chapters |
| --- | --- |
| [Group tied slopes](doc/api-examples.md#tied-slopes) | [I, §2](doc/worked-lattice-examples.md#2-see-why-a-filtration-is-canonical-rather-than-merely-a-flag) tries both ways of inserting a rank-two stage. Why does each fail? |
| [Change to a skew basis](doc/api-examples.md#a-skew-basis) | [I, §4](doc/worked-lattice-examples.md#4-a-non-coordinate-short-direction) finds a short difference. [I, §5](doc/worked-lattice-examples.md#5-a-rank-four-lattice-with-hidden-orthogonal-blocks) combines two copies at different scales and recovers the tie. |
| [Compare three category equations](doc/api-examples.md#equations) | Compare the exposed inputs and outputs. Even when those agree, [VII, §35](doc/transformation-calculus.md#35-a-counterexample-graph-equality-does-not-prove-commutativity) gives two routes that multiply by 6 and 5. |
| [Bound a random chain](doc/extremal-persistence.md#10-exact-probability-certificates) | [CCXXX](doc/extremal-persistence.md) gives a uniform cubic range and an earlier hyperplane obstruction than the simplex. |
| [Test arithmetic persistence](doc/api-examples.md#arithmetic-persistence) | [CCXXIX](doc/arithmetic-persistence.md) gives the largest guaranteed modulus and [reconstructs the new stages](doc/arithmetic-persistence.md#an-executable-rank-four-reconstruction) from two projected planes. |
| [Check the solver limits](doc/api-examples.md#mathematics-and-exactness) | [Crystal filtrations](doc/crystal-filtration.md) use a separate small-rank solver for rational data. |
| [Search and check a result](doc/api-examples.md#symbolic-shortest-search-and-benchmarks) | Compare [shortest paths](doc/symbolic-shortest-path.md) with [shortest vectors](doc/symbolic-shortest-vector.md). See [what the certificates check](doc/benchmarks.md). |

## Research chapters

[Overarching question](doc/structural-recovery.md) · [General theorems and related work](neighbors.md#recovering-a-filtration-from-observations) · [OpenAI Math neighbors](doc/openai-math-neighbors.md)

[Chapter numbers by topic](doc/research-guide.md#chapter-numbers) · [Research directions and their history](doc/research-directions.md) · [Papers](paper/README.md) · [Lean proofs](lean/README.md)

### Library application examples

Each topic guide pairs worked chapters with commands to run. The same
calculation can lead to different questions in other chapters.

| Starting point | Follow the connection |
| --- | --- |
| [Coordinate excess entropy](doc/coordinate-excess-entropy.md) | Compare fixed-size and priced views, then test what [all view values can miss](doc/coordinate-excess-entropy.md#can-the-information-alone-detect-a-missing-stage). See the [paper and Lean proofs](paper/README.md#coordinate-excess-entropy-and-the-canonical-filtration-of-a-euclidean-lattice). |
| [Forced canonical stages](doc/forced-stages.md) | Identify a plane from seven readings, then see why [one price can fail](doc/forced-stages.md#why-a-single-price-can-fail) even when every compatible lattice has the stage. See the [forced stages paper](paper/README.md#which-canonical-lattice-stages-are-forced-by-coordinate-observations), the [matroid compatibility theorem](paper/README.md#when-can-matroid-representations-be-combined-freely) and the [minimum price list](paper/README.md#finite-price-certificates-for-canonical-lattice-stages). |
| [Neural network compression](doc/neural-compression.md) | [Test the pruning algorithm](doc/neural-compression.md#test-the-pruning-algorithm) against individual scoring and use the same slopes to [allocate precision](doc/neural-compression.md#spending-precision-on-lattice-directions). See the [paper and Lean proofs](paper/README.md#can-a-lattice-filtration-improve-channel-pruning). |
| [Filtrations and exact maps](doc/examples/filtrations-and-maps.md) | Vary a length in a [parametric family](doc/examples/parametric-families.md). Compare a tie in [two summands](doc/advanced-lattice-examples.md#9-select-the-canonical-chain-merging-equal-slopes-across-summands) with a tie in a [tensor product](doc/tensor-grades.md). |
| [Incidence and deduction](doc/examples/incidence-deduction.md) | Use [category equations](doc/examples/categorical-foundations.md) to intersect the possible cutoffs from [two sieve readings](doc/overlap-information.md#two-sieve-rows-recover-one-cutoff). When does a [new row](doc/short-separators.md) help? |
| [Sampled systems and digital filters](doc/examples/sampled-systems.md) | At the last tick, a [two-input filter](doc/block-inverse.md) imposes the same parity test as the [sum of two lattice sections](doc/full-sections.md). Which cosets are missing? |
| [Symbolic geometry](doc/examples/symbolic-lattice-geometry.md) | Compare the information in a [projected flag](doc/planar-voronoi.md) with the facets needed to describe [cells and covering](doc/examples/lattice-concentration.md). |
| [Crystals and quasicrystals](doc/examples/crystals-and-quasicrystals.md) | Compare how a motif is repeated in [crystal examples](doc/crystal-examples.md) and in [music and composition](doc/examples/music.md). |
| [RH/GRH research examples](doc/research-guide.md#riemann-hypothesis-rhgrh-research-examples) | Separate [rank lost to overlap](doc/orbit-overlap.md) from the [index cost of a new direction](doc/shared-obstructions.md). Both enter the [selected-rank comparison](doc/gram-floor.md). |

The [research directions](doc/research-directions.md#how-the-questions-connect)
explain how the questions arose. The [research guide](doc/research-guide.md)
collects related chapters and open problems.

### ML-KEM paper examples

The five topic guides for the [lattice paper](README.md#ml-kem-paper-examples)
are [slopes and duality](doc/examples/slopes-and-duality.md),
[Gaussian estimates](doc/examples/gaussian-estimates.md),
[module lattices](doc/examples/module-lattices.md),
[flags and tensor powers](doc/examples/flags-and-tensor-powers.md)
and [basis geometry](doc/examples/basis-geometry.md).

## All Markdown files

This list includes every tracked Markdown file, including this page.
The chapter numbers come from the topic guides.
After staging a new, renamed or removed file, or changing a title or chapter
listing, run `python ci/markdown_index.py --write` and stage `INDEX.md`.
CI checks this list and the link from the README.

<!-- BEGIN generated Markdown catalog -->

[Project and verification](#project-and-verification) · [Topic guides](#topic-guides) · [Chapters I to XXV](#chapters-i-to-xxv) · [Chapters XXVI to L](#chapters-xxvi-to-l) · [Chapters LI to LXXV](#chapters-li-to-lxxv) · [Chapters LXXVI to C](#chapters-lxxvi-to-c) · [Chapters CI to CXXV](#chapters-ci-to-cxxv) · [Chapters CXXVI to CL](#chapters-cxxvi-to-cl) · [Chapters CLI to CLXXV](#chapters-cli-to-clxxv) · [Chapters CLXXVI to CC](#chapters-clxxvi-to-cc) · [Chapters CCI to CCXXV](#chapters-cci-to-ccxxv) · [Chapters CCXXVI to CCXXX](#chapters-ccxxvi-to-ccxxx) · [Digital filters](#digital-filters) · [Guides and companion notes](#guides-and-companion-notes) · [Papers and reviews](#papers-and-reviews) · [Research notes and replays](#research-notes-and-replays)

### Project and verification

[Back to file groups](#all-markdown-files)

- [Repository instructions for coding agents](AGENTS.md) · `AGENTS.md`
- [Documentation index](INDEX.md) · `INDEX.md`
- [Canonical lattice filtration equations](README.md) · `README.md`
- [Euclidean persistence proofs](geometry/README.md) · `geometry/README.md`
- [Lean formalization](lean/README.md) · `lean/README.md`
- [Research neighbors](neighbors.md) · `neighbors.md`

### Topic guides

[Back to file groups](#all-markdown-files)

- [Exact basis construction and orthogonal geometry](doc/examples/basis-geometry.md) · `doc/examples/basis-geometry.md`
- [Categorical foundations and equation solving](doc/examples/categorical-foundations.md) · `doc/examples/categorical-foundations.md`
- [Geometric operations, crystals and quasicrystals](doc/examples/crystals-and-quasicrystals.md) · `doc/examples/crystals-and-quasicrystals.md`
- [Canonical filtrations and exact lattice maps](doc/examples/filtrations-and-maps.md) · `doc/examples/filtrations-and-maps.md`
- [Flags, Weyl components and tensor powers](doc/examples/flags-and-tensor-powers.md) · `doc/examples/flags-and-tensor-powers.md`
- [Gaussian mass and lattice estimates](doc/examples/gaussian-estimates.md) · `doc/examples/gaussian-estimates.md`
- [Incidence relations and equation deduction](doc/examples/incidence-deduction.md) · `doc/examples/incidence-deduction.md`
- [Lattice cells and concentration](doc/examples/lattice-concentration.md) · `doc/examples/lattice-concentration.md`
- [Module lattices and exact metric identities](doc/examples/module-lattices.md) · `doc/examples/module-lattices.md`
- [Music and geometric composition](doc/examples/music.md) · `doc/examples/music.md`
- [Parametric families and symmetry](doc/examples/parametric-families.md) · `doc/examples/parametric-families.md`
- [Sampled systems and digital filters](doc/examples/sampled-systems.md) · `doc/examples/sampled-systems.md`
- [Canonical slopes, degrees and duality](doc/examples/slopes-and-duality.md) · `doc/examples/slopes-and-duality.md`
- [Factored metrics and symbolic lattice geometry](doc/examples/symbolic-lattice-geometry.md) · `doc/examples/symbolic-lattice-geometry.md`

### Chapters I to XXV

[Back to file groups](#all-markdown-files)

- [I — Canonical filtration and symbolic equations](doc/worked-lattice-examples.md) · `doc/worked-lattice-examples.md`
- [II — Advanced lattice examples](doc/advanced-lattice-examples.md) · `doc/advanced-lattice-examples.md`
- [III — Duality and oblique decompositions](doc/dual-lattice-examples.md) · `doc/dual-lattice-examples.md`
- [IV — Coupled lattice components](doc/coupled-lattice-examples.md) · `doc/coupled-lattice-examples.md`
- [V — Automatic lattice-block discovery](doc/automatic-discovery.md) · `doc/automatic-discovery.md`
- [VI — Collective signed relations](doc/collective-relations.md) · `doc/collective-relations.md`
- [VII — Typed transformation calculus](doc/transformation-calculus.md) · `doc/transformation-calculus.md`
- [VIII — Symbolic transformations and saturation](doc/symbolic-transformations.md) · `doc/symbolic-transformations.md`
- [IX — Exact parametric families](doc/parametric-families.md) · `doc/parametric-families.md`
- [X — Equal-component classification](doc/equal-family-classification.md) · `doc/equal-family-classification.md`
- [XI — Unequal-component classification](doc/unequal-family-classification.md) · `doc/unequal-family-classification.md`
- [XII — Larger A2 quotient blocks](doc/a2-larger-blocks.md) · `doc/a2-larger-blocks.md`
- [XIII — Collective incidence and quotient derivations](doc/graph-relations.md) · `doc/graph-relations.md`
- [XIV — Deduction of missing category equations](doc/graph-completion.md) · `doc/graph-completion.md`
- [XV — Compositional deduction](doc/compositional-deduction.md) · `doc/compositional-deduction.md`
- [XVI — Automatic premise discovery](doc/kernel-deduction.md) · `doc/kernel-deduction.md`
- [XVII — Adaptive premise selection](doc/adaptive-deduction.md) · `doc/adaptive-deduction.md`
- [XVIII — Signed category formula synthesis](doc/formula-synthesis.md) · `doc/formula-synthesis.md`
- [XIX — Partially observed category equations](doc/masked-deduction.md) · `doc/masked-deduction.md`
- [XX — Off-diagonal overlap deductions](doc/overlap-deduction.md) · `doc/overlap-deduction.md`
- [XXI — Projected overlap deductions](doc/projection-deduction.md) · `doc/projection-deduction.md`
- [XXII — Categorical foundations](doc/categorical-foundations.md) · `doc/categorical-foundations.md`
- [XXIII — Idempotents and categorical completion](doc/categorical-completion.md) · `doc/categorical-completion.md`
- [XXIV — Passing arrows and adjunctions](doc/passing-categories.md) · `doc/passing-categories.md`
- [XXV — Hom lattices and zero completions](doc/hom-enrichment.md) · `doc/hom-enrichment.md`

### Chapters XXVI to L

[Back to file groups](#all-markdown-files)

- [XXVI — Categorical residuation](doc/residuation.md) · `doc/residuation.md`
- [XXVII — Simultaneous category equations](doc/simultaneous-equations.md) · `doc/simultaneous-equations.md`
- [XXVIII — Repeated variables and exact equations](doc/exact-equations.md) · `doc/exact-equations.md`
- [XXIX — Square closure and safe substitution](doc/square-closure.md) · `doc/square-closure.md`
- [XXX — Translation of the canonical-filtration proof](doc/slope-proof-translation.md) · `doc/slope-proof-translation.md`
- [XXXI — Source audit and the parallelogram rule](doc/slope-source-audit.md) · `doc/slope-source-audit.md`
- [XXXII — Additivity, finite index, and images](doc/degree-laws-translation.md) · `doc/degree-laws-translation.md`
- [XXXIII — Dual lattices and slope reversal](doc/slope-duality-translation.md) · `doc/slope-duality-translation.md`
- [XXXIV — Tensor products, exterior powers, and scaling](doc/degree-products-translation.md) · `doc/degree-products-translation.md`
- [XXXV — Finiteness of bounded-degree submodules](doc/slope-finiteness-translation.md) · `doc/slope-finiteness-translation.md`
- [XXXVI — Strict canonical-polygon criterion](doc/slope-polygon-criterion-translation.md) · `doc/slope-polygon-criterion-translation.md`
- [XXXVII — Candidate polygons and stage recovery](doc/slope-candidate-polygon-translation.md) · `doc/slope-candidate-polygon-translation.md`
- [XXXVIII — Slope vanishing through the image](doc/slope-vanishing-translation.md) · `doc/slope-vanishing-translation.md`
- [XXXIX — Threshold term via projection vanishing](doc/slope-threshold-projection-translation.md) · `doc/slope-threshold-projection-translation.md`
- [XL — Shifted maps and chain bounds](doc/slope-shift-chain-translation.md) · `doc/slope-shift-chain-translation.md`
- [XLI — Threshold cuts and the canonical polygon](doc/slope-canonical-polygon-translation.md) · `doc/slope-canonical-polygon-translation.md`
- [XLII — Euclidean and module filtrations](doc/slope-module-bridge-translation.md) · `doc/slope-module-bridge-translation.md`
- [XLIII — Hermitian definitions and normalization](doc/hermitian-definition-concordance.md) · `doc/hermitian-definition-concordance.md`
- [XLIV — The Euclidean threshold sublattice](doc/euclidean-threshold-translation.md) · `doc/euclidean-threshold-translation.md`
- [XLV — Successive determinants and minima](doc/successive-determinants-translation.md) · `doc/successive-determinants-translation.md`
- [XLVI — Module lines and rational comparisons](doc/module-lines-determinant-translation.md) · `doc/module-lines-determinant-translation.md`
- [XLVII — Gaussian mass and reciprocal width](doc/gaussian-mass-translation.md) · `doc/gaussian-mass-translation.md`
- [XLVIII — Gaussian tail and moment bounds](doc/gaussian-tilt-translation.md) · `doc/gaussian-tilt-translation.md`
- [XLIX — Ball cutoffs and Gaussian row bounds](doc/gaussian-envelopes-translation.md) · `doc/gaussian-envelopes-translation.md`
- [L — Proper-subspace mass](doc/gaussian-subspace-translation.md) · `doc/gaussian-subspace-translation.md`

### Chapters LI to LXXV

[Back to file groups](#all-markdown-files)

- [LI — One lattice with two module structures](doc/module-definition-concordance.md) · `doc/module-definition-concordance.md`
- [LII — Lattice, dual, and relative form conventions](doc/lattice-conventions-concordance.md) · `doc/lattice-conventions-concordance.md`
- [LIII — Gaussian laws in primal and dual coordinates](doc/gaussian-definition-concordance.md) · `doc/gaussian-definition-concordance.md`
- [LIV — Isometry congruence and admitted projections](doc/isometry-congruence-translation.md) · `doc/isometry-congruence-translation.md`
- [LV — Commuting projections and unimodular summands](doc/boolean-projection-translation.md) · `doc/boolean-projection-translation.md`
- [LVI — Exact trace-form and degree comparisons](doc/trace-degree-translation.md) · `doc/trace-degree-translation.md`
- [LVII — Transport a spectral lower bound across real places](doc/spectral-transport-translation.md) · `doc/spectral-transport-translation.md`
- [LVIII — Hermite basis size and quotient Gram forms](doc/hermite-size-translation.md) · `doc/hermite-size-translation.md`
- [LIX — Trace-dual coordinates and a placewise error bound](doc/trace-dual-coordinates-translation.md) · `doc/trace-dual-coordinates-translation.md`
- [LX — A norm-two element and its prime quotient](doc/prime-two-translation.md) · `doc/prime-two-translation.md`
- [LXI — Normalized covolume and line degree](doc/normalized-covolume-translation.md) · `doc/normalized-covolume-translation.md`
- [LXII — The same Euclidean lattice over the real subfield](doc/real-subfield-translation.md) · `doc/real-subfield-translation.md`
- [LXIII — Positive integral forms and slope bounds](doc/integral-form-bounds-translation.md) · `doc/integral-form-bounds-translation.md`
- [LXIV — Shared-basis flags and Weyl lines](doc/flag-lines-translation.md) · `doc/flag-lines-translation.md`
- [LXV — The determinant of a module-lattice intersection](doc/module-intersection-determinant.md) · `doc/module-intersection-determinant.md`
- [LXVI — Weak duality on a saturated flag line](doc/weak-duality-translation.md) · `doc/weak-duality-translation.md`
- [LXVII — Column weights and highest-weight transport](doc/weyl-weights-translation.md) · `doc/weyl-weights-translation.md`
- [LXVIII — Ordered weak Weyl components and tableau tests](doc/weak-weyl-criterion-translation.md) · `doc/weak-weyl-criterion-translation.md`
- [LXIX — Semistandard pseudo-bases and the Pieri norm](doc/semistandard-pieri-translation.md) · `doc/semistandard-pieri-translation.md`
- [LXX — Assembly of the weak Weyl filtration](doc/weak-weyl-assembly-translation.md) · `doc/weak-weyl-assembly-translation.md`
- [LXXI — Rectangular tensor squares and affine-chart minors](doc/tensor-square-chart-translation.md) · `doc/tensor-square-chart-translation.md`
- [LXXII — Chart coefficient spaces and tensor norm bounds](doc/tensor-square-norms-translation.md) · `doc/tensor-square-norms-translation.md`
- [LXXIII — Joint orbit moments and filtered forms](doc/filtered-forms-translation.md) · `doc/filtered-forms-translation.md`
- [LXXIV — Tensor-power filtrations and minimal isotypic components](doc/tensor-power-filtration-translation.md) · `doc/tensor-power-filtration-translation.md`
- [LXXV — Weighted flags and their optimum](doc/weighted-flags-translation.md) · `doc/weighted-flags-translation.md`

### Chapters LXXVI to C

[Back to file groups](#all-markdown-files)

- [LXXVI — The optimal flag and a minimal isotypic component](doc/isotypic-flag-translation.md) · `doc/isotypic-flag-translation.md`
- [LXXVII — Flag-line degrees and maximal Weyl slopes](doc/maximal-slopes-translation.md) · `doc/maximal-slopes-translation.md`
- [LXXVIII — Local quotients of factored lattices](doc/factored-lattice-d.md) · `doc/factored-lattice-d.md`
- [LXXIX — Reusing a lattice factorization](doc/optimized-lattice-e.md) · `doc/optimized-lattice-e.md`
- [LXXX — Category equations as lazy lattice constructors](doc/lazy-lattice.md) · `doc/lazy-lattice.md`
- [LXXXI — Lazy category products and implicitly constructed lattices](doc/symbolic-group-lattice.md) · `doc/symbolic-group-lattice.md`
- [LXXXII — Exact lattice geometry through symbolic cuts and signed category equations](doc/symbolic-cuts.md) · `doc/symbolic-cuts.md`
- [LXXXIII — Turning and scaling geometric category terms](doc/geometric-terms.md) · `doc/geometric-terms.md`
- [LXXXIV — Crystal operations and labeled periodic motifs](doc/crystal-operations.md) · `doc/crystal-operations.md`
- [LXXXV — Canonical filtrations of crystal translation lattices](doc/crystal-filtration.md) · `doc/crystal-filtration.md`
- [LXXXVI — Quasicrystals: cut, project and filter](doc/quasicrystals.md) · `doc/quasicrystals.md`
- [LXXXVII — Symmetry breaking, parent filtration walls and acceptance windows](doc/quasicrystal-transitions.md) · `doc/quasicrystal-transitions.md`
- [LXXXVIII — Geometric equations as music](doc/geometric-music.md) · `doc/geometric-music.md`
- [LXXXIX — Exact basis construction and orthogonal geometry](doc/basis-construction.md) · `doc/basis-construction.md`
- [XC — Orthogonal lattice decomposition and symbolic direct sums](doc/orthogonal-decomposition.md) · `doc/orthogonal-decomposition.md`
- [XCI — Tensor geometry and Barnes–Wall lattices](doc/tensor-geometry.md) · `doc/tensor-geometry.md`
- [XCII — Quadratic embeddings and trace metrics](doc/quadratic-geometry.md) · `doc/quadratic-geometry.md`
- [XCIII — Finite level structures and periodically labeled lattices](doc/level-geometry.md) · `doc/level-geometry.md`
- [XCIV — Exterior geometry, areas and volumes](doc/exterior-geometry.md) · `doc/exterior-geometry.md`
- [XCV — Reciprocal lattices and geometric density](doc/reciprocal-geometry.md) · `doc/reciprocal-geometry.md`
- [XCVI — Dominance order and partition equations](doc/partition-geometry.md) · `doc/partition-geometry.md`
- [XCVII — Exact geometric certificates](doc/geometric-certificates.md) · `doc/geometric-certificates.md`
- [XCVIII — Certificate-preserving symbolic geometry](doc/certified-symbolic-geometry.md) · `doc/certified-symbolic-geometry.md`
- [XCIX — Factored congruence witnesses and symbolic metrics](doc/factored-congruence-witnesses.md) · `doc/factored-congruence-witnesses.md`
- [C — Certified duality and subquotient operations](doc/derived-geometric-certificates.md) · `doc/derived-geometric-certificates.md`

### Chapters CI to CXXV

[Back to file groups](#all-markdown-files)

- [CI — Certificate-preserving category-equation simplification](doc/certified-graph-simplification.md) · `doc/certified-graph-simplification.md`
- [CII — Certified Euclidean minima and closest points](doc/euclidean-minima-certificates.md) · `doc/euclidean-minima-certificates.md`
- [CIII — Successive-length bounds from certified filtrations](doc/filtration-length-bounds.md) · `doc/filtration-length-bounds.md`
- [CIV — Symbolic synthesis of Euclidean length certificates](doc/length-certificate-synthesis.md) · `doc/length-certificate-synthesis.md`
- [CV — Arithmetic refinement of geometric length certificates](doc/length-certificate-refinement.md) · `doc/length-certificate-refinement.md`
- [CVI — Comparative performance of symbolic geometric search](doc/svp-benchmark.md) · `doc/svp-benchmark.md`
- [CVII — Lightweight first-minimum certificates](doc/lightweight-svp.md) · `doc/lightweight-svp.md`
- [CVIII — Simple symbolic shortest-path search](doc/symbolic-shortest-path.md) · `doc/symbolic-shortest-path.md`
- [CIX — Two ways to group lattice directions](doc/minima-filtration-examples.md) · `doc/minima-filtration-examples.md`
- [CX — Why rational size balances across primes](doc/rational-product-formula.md) · `doc/rational-product-formula.md`
- [CXI — Arithmetic height is not ordinary length](doc/rational-height.md) · `doc/rational-height.md`
- [CXII — Rational height from a common sublattice](doc/relative-lattice-height.md) · `doc/relative-lattice-height.md`
- [CXIII — Clearing denominators one prime at a time](doc/denominator-clearing.md) · `doc/denominator-clearing.md`
- [CXIV — Areas, Gram bounds and rational corrections](doc/gram-bounds.md) · `doc/gram-bounds.md`
- [CXV — One grid, two rational twists](doc/rational-twists.md) · `doc/rational-twists.md`
- [CXVI — Combining arithmetic index and geometric volume](doc/index-covolume.md) · `doc/index-covolume.md`
- [CXVII — A rotation that preserves geometry but changes arithmetic](doc/arithmetic-rotation.md) · `doc/arithmetic-rotation.md`
- [CXVIII — Two shears and their common arithmetic kernel](doc/arithmetic-deformation.md) · `doc/arithmetic-deformation.md`
- [CXIX — Moiré patterns and exact coincidence lattices](doc/moire-lattices.md) · `doc/moire-lattices.md`
- [CXX — Quasicrystal moiré with the geometric API](doc/quasicrystal-moire.md) · `doc/quasicrystal-moire.md`
- [CXXI — Filtration by arithmetic compatibility](doc/arithmetic-filtration.md) · `doc/arithmetic-filtration.md`
- [CXXII — Arithmetic filtrations of quasicrystal parents](doc/quasicrystal-arithmetic.md) · `doc/quasicrystal-arithmetic.md`
- [CXXIII — Fundamental-cell concentration in orthogonal lattices](doc/cell-concentration.md) · `doc/cell-concentration.md`
- [CXXIV — Squared nearest-lattice-point distance concentration](doc/distance-moments.md) · `doc/distance-moments.md`
- [CXXV — Exact discrete lattice vector shell counts](doc/shell-counts.md) · `doc/shell-counts.md`

### Chapters CXXVI to CL

[Back to file groups](#all-markdown-files)

- [CXXVI — Exact packing and covering radii of orthogonal lattices](doc/packing-covering.md) · `doc/packing-covering.md`
- [CXXVII — Quantization error and normalized second moments](doc/quantization.md) · `doc/quantization.md`
- [CXXVIII — Distance concentration along canonical slope stages](doc/filtration-concentration.md) · `doc/filtration-concentration.md`
- [CXXIX — Ordered-kernel agreement and stage-local transformations](doc/ordered-kernel.md) · `doc/ordered-kernel.md`
- [CXXX — Compositional guarded lattice transformations](doc/guarded-composition.md) · `doc/guarded-composition.md`
- [CXXXI — Guarded tensor and exterior transport](doc/guarded-transport.md) · `doc/guarded-transport.md`
- [CXXXII — Weighted-flag-guided lattice transformations](doc/weight-guided-transformations.md) · `doc/weight-guided-transformations.md`
- [CXXXIII — Orthogonal components and triangular transformation certificates](doc/orthogonal-components.md) · `doc/orthogonal-components.md`
- [CXXXIV — Quantitative slope admissibility](doc/slope-admissibility.md) · `doc/slope-admissibility.md`
- [CXXXV — Arithmetic compatibility inside ordered guards](doc/arithmetic-guards.md) · `doc/arithmetic-guards.md`
- [CXXXVI — Certified shortest-path methods](doc/shortest-path-benchmark.md) · `doc/shortest-path-benchmark.md`
- [CXXXVII — Concentration-guided canonical guards](doc/concentration-guided-guards.md) · `doc/concentration-guided-guards.md`
- [CXXXVIII — Nonnested slope-block guard selection](doc/block-union-guards.md) · `doc/block-union-guards.md`
- [CXXXIX — Maximal whole-block domains of composed guards](doc/composed-block-guards.md) · `doc/composed-block-guards.md`
- [CXL — Optional-factor products and their lattice invariants](doc/optional-factor-lattices.md) · `doc/optional-factor-lattices.md`
- [CXLI — Efficiently testing Simon’s congruence with the lattice API](doc/simon-congruence.md) · `doc/simon-congruence.md`
- [CXLII — Exact saturated agreement kernels](doc/saturated-agreement.md) · `doc/saturated-agreement.md`
- [CXLIII — Intrinsic canonical filtrations of agreement domains](doc/agreement-filtration.md) · `doc/agreement-filtration.md`
- [CXLIV — Minima filtrations of agreement domains](doc/agreement-minima.md) · `doc/agreement-minima.md`
- [CXLV — Arithmetic compatibility of agreement domains](doc/arithmetic-agreement.md) · `doc/arithmetic-agreement.md`
- [CXLVI — Inverse arithmetic control of planar canonical directions](doc/arithmetic-flag-control.md) · `doc/arithmetic-flag-control.md`
- [CXLVII — Minimum-index control of complete canonical flags](doc/complete-flag-control.md) · `doc/complete-flag-control.md`
- [CXLVIII — Minimum-index control of a rank-three partial canonical flag](doc/partial-flag-control.md) · `doc/partial-flag-control.md`
- [CXLIX — Global minimum-index control of mixed canonical flags](doc/block-flag-control.md) · `doc/block-flag-control.md`
- [CL — Exact higher-rank stability certificates](doc/stability-certificates.md) · `doc/stability-certificates.md`

### Chapters CLI to CLXXV

[Back to file groups](#all-markdown-files)

- [CLI — General prescribed canonical flags](doc/general-flag-control.md) · `doc/general-flag-control.md`
- [CLII — Loom, seven turns](doc/loom.md) · `doc/loom.md`
- [CLIII — Theta series of rational cosets](doc/theta-cosets.md) · `doc/theta-cosets.md`
- [CLIV — Theta series along a primitive sublattice](doc/theta-fibers.md) · `doc/theta-fibers.md`
- [CLV — Finite weighted kernels and arithmetic domains](doc/weighted-kernels.md) · `doc/weighted-kernels.md`
- [CLVI — Finite action-groupoid spans](doc/action-spans.md) · `doc/action-spans.md`
- [CLVII — Ternary Fourier square and agreement domains](doc/ternary-fourier.md) · `doc/ternary-fourier.md`
- [CLVIII — Fourier charts and simultaneous recovery](doc/ternary-charts.md) · `doc/ternary-charts.md`
- [CLIX — Matrix Gauss sums](doc/matrix-gauss.md) · `doc/matrix-gauss.md`
- [CLX — Integral domains of Gauss paths](doc/gauss-domains.md) · `doc/gauss-domains.md`
- [CLXI — A residue field with nine elements](doc/nine-fourier.md) · `doc/nine-fourier.md`
- [CLXII — Sharp bounds for weighted chains](doc/chain-gauge.md) · `doc/chain-gauge.md`
- [CLXIII — Choosing one lattice for several paths](doc/path-lattices.md) · `doc/path-lattices.md`
- [CLXIV — A prescribed canonical line at one prime](doc/one-prime-flags.md) · `doc/one-prime-flags.md`
- [CLXV — One canonical line with simultaneous prime constraints](doc/simultaneous-flags.md) · `doc/simultaneous-flags.md`
- [CLXVI — A finite test for bounds at every prime](doc/all-prime-flags.md) · `doc/all-prime-flags.md`
- [CLXVII — What a nonzero minor sees in a chain](doc/chain-minors.md) · `doc/chain-minors.md`
- [CLXVIII — Signed heights and auxiliary columns](doc/auxiliary-heights.md) · `doc/auxiliary-heights.md`
- [CLXIX — Volume on successive images](doc/chain-volumes.md) · `doc/chain-volumes.md`
- [CLXX — Traces and determinant transfer](doc/determinant-transfer.md) · `doc/determinant-transfer.md`
- [CLXXI — Joint projectors on integer inputs](doc/joint-projectors.md) · `doc/joint-projectors.md`
- [CLXXII — Partial averages on the Boolean cube](doc/cube-filtration.md) · `doc/cube-filtration.md`
- [CLXXIII — What does the detector keep?](doc/reference-phase.md) · `doc/reference-phase.md`
- [CLXXIV — Which integer boundaries have an integer interior?](doc/port-lattices.md) · `doc/port-lattices.md`
- [CLXXV — The least interior determinant for a two-port law](doc/two-ports.md) · `doc/two-ports.md`

### Chapters CLXXVI to CC

[Back to file groups](#all-markdown-files)

- [CLXXVI — Can the boundary determine the lattice?](doc/boundary-theta.md) · `doc/boundary-theta.md`
- [CLXXVII — How many Fourier readings recover a weighted shell?](doc/quarter-shell.md) · `doc/quarter-shell.md`
- [CLXXVIII — Losing one Fourier reading](doc/shell-erasures.md) · `doc/shell-erasures.md`
- [CLXXIX — Four Fourier samples and the eight-dimensional root lattice](doc/shell-images.md) · `doc/shell-images.md`
- [CLXXX — Which measurements distinguish two rank-sixteen lattices?](doc/record-grams.md) · `doc/record-grams.md`
- [CLXXXI — Which Fourier reading was corrupted?](doc/shell-correction.md) · `doc/shell-correction.md`
- [CLXXXII — The fewest readings for one unknown error](doc/shell-designs.md) · `doc/shell-designs.md`
- [CLXXXIII — Correcting one reading with the least integral index](doc/integral-samples.md) · `doc/integral-samples.md`
- [CLXXXIV — What can a walker tell us about the boundary?](doc/walker-zeta.md) · `doc/walker-zeta.md`
- [CLXXXV — Can a walker recognize the sieve?](doc/sieve-walk.md) · `doc/sieve-walk.md`
- [CLXXXVI — The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning](doc/sieve-family.md) · `doc/sieve-family.md`
- [CLXXXVII — Can a contact graph determine a canonical filtration?](doc/contact-graphs.md) · `doc/contact-graphs.md`
- [CLXXXVIII — Can a prime sieve protect a qubit?](doc/quantum-sieve.md) · `doc/quantum-sieve.md`
- [CLXXXIX — How many sieve periods protect a qubit?](doc/sieve-periods.md) · `doc/sieve-periods.md`
- [CXC — How far can a sieve code correct a shift?](doc/sieve-radius.md) · `doc/sieve-radius.md`
- [CXCI — Can we recover the qubit without identifying the error?](doc/sieve-overlap.md) · `doc/sieve-overlap.md`
- [CXCII — The walker’s hidden origin and the Riemann zeta function](doc/sieve-amplitudes.md) · `doc/sieve-amplitudes.md`
- [CXCIII — Why does the zeta mean square grow like T log T?](doc/sieve-mean-square.md) · `doc/sieve-mean-square.md`
- [CXCIV — Read a probability root from a lattice filtration](doc/probability-root.md) · `doc/probability-root.md`
- [CXCV — Which sieve probability roots enter the lattice first?](doc/root-tower.md) · `doc/root-tower.md`
- [CXCVI — Why do dyadic sieve probability roots select the critical line?](doc/critical-scale.md) · `doc/critical-scale.md`
- [CXCVII — Can two observers see a third letter?](doc/word-origins.md) · `doc/word-origins.md`
- [CXCVIII — What are the roots of (X − A) \* (X − B)?](doc/discard-roots.md) · `doc/discard-roots.md`
- [CXCIX — Which arrows does a lattice filtration give us?](doc/filter-arrows.md) · `doc/filter-arrows.md`
- [CC — A lattice filtration as the solutions of one equation](doc/filtration-words.md) · `doc/filtration-words.md`

### Chapters CCI to CCXXV

[Back to file groups](#all-markdown-files)

- [CCI — Can we recover the counts without the denominator?](doc/population-counts.md) · `doc/population-counts.md`
- [CCII — What if the probability roots are rounded?](doc/rounded-roots.md) · `doc/rounded-roots.md`
- [CCIII — Can the possible counts be roots of a category equation?](doc/count-equations.md) · `doc/count-equations.md`
- [CCIV — Category equations and their roots](doc/category-equation-roots.md) · `doc/category-equation-roots.md`
- [CCV — Compiling a sieve equation by strong components](doc/component-roots.md) · `doc/component-roots.md`
- [CCVI — Finite-list recovery from a tied sieve root](doc/tied-roots.md) · `doc/tied-roots.md`
- [CCVII — Correcting bursts in a circular record with category equations](doc/circular-checksums.md) · `doc/circular-checksums.md`
- [CCVIII — Checksums when the reader does not know the fault type](doc/alternative-faults.md) · `doc/alternative-faults.md`
- [CCIX — Which occupied sites can protect a qubit?](doc/quantum-supports.md) · `doc/quantum-supports.md`
- [CCX — Which tensor stages do the factor filters predict?](doc/tensor-filters.md) · `doc/tensor-filters.md`
- [CCXI — Are 3×3 checks enough for a tensor filtration?](doc/tensor-subgrids.md) · `doc/tensor-subgrids.md`
- [CCXII — Which tensor filtrations are possible on a finite grid?](doc/tensor-cancellation.md) · `doc/tensor-cancellation.md`
- [CCXIII — What do tensors reveal about sieve probability roots?](doc/sieve-tensors.md) · `doc/sieve-tensors.md`
- [CCXIV — How do equal slopes merge in a tensor filtration?](doc/tensor-grades.md) · `doc/tensor-grades.md`
- [CCXV — What does a sum of full sections miss?](doc/full-sections.md) · `doc/full-sections.md`
- [CCXVI — Which block isometries survive enlargement?](doc/glue-extension.md) · `doc/glue-extension.md`
- [CCXVII — Local degree changes and adapted filtrations at one prime](doc/local-degrees.md) · `doc/local-degrees.md`
- [CCXVIII — Planar Voronoi cells and projected flags](doc/planar-voronoi.md) · `doc/planar-voronoi.md`
- [CCXIX — A canonical plane followed by a line](doc/planar-attachment.md) · `doc/planar-attachment.md`
- [CCXX — How much dimension can overlap hide?](doc/orbit-overlap.md) · `doc/orbit-overlap.md`
- [CCXXI — How many sieve rows recover the cutoff?](doc/cutoff-recovery.md) · `doc/cutoff-recovery.md`
- [CCXXII — How rare are ambiguous sieve readings?](doc/short-separators.md) · `doc/short-separators.md`
- [CCXXIII — Which rows can still agree?](doc/primitive-slopes.md) · `doc/primitive-slopes.md`
- [CCXXIV — What does one more direction cost?](doc/shared-obstructions.md) · `doc/shared-obstructions.md`
- [CCXXV — What can the selected forms pay for?](doc/gram-floor.md) · `doc/gram-floor.md`

### Chapters CCXXVI to CCXXX

[Back to file groups](#all-markdown-files)

- [CCXXVI — Which coordinate views recover the canonical filtration?](doc/coordinate-excess-entropy.md) · `doc/coordinate-excess-entropy.md`
- [CCXXVII — Which canonical stages do the readings force?](doc/forced-stages.md) · `doc/forced-stages.md`
- [CCXXVIII — Canonical lattice filtrations and neural network compression](doc/neural-compression.md) · `doc/neural-compression.md`
- [CCXXIX — Arithmetic persistence of canonical lattice filtrations](doc/arithmetic-persistence.md) · `doc/arithmetic-persistence.md`
- [CCXXX — Extremal geometry of arithmetic persistence](doc/extremal-persistence.md) · `doc/extremal-persistence.md`

### Digital filters

[Back to file groups](#all-markdown-files)

- [DSP I — When does a digital filter produce a lattice?](doc/sampled-filter.md) · `doc/sampled-filter.md`
- [DSP II — Digital lattice filters as category equations](doc/filter-equations.md) · `doc/filter-equations.md`
- [DSP III — One category equation for every record length](doc/stream-equations.md) · `doc/stream-equations.md`
- [DSP IV — Which category-equation rewrites are arithmetically possible?](doc/arithmetic-rewrites.md) · `doc/arithmetic-rewrites.md`
- [DSP V — Which multiple-input category equations realize prescribed arithmetic behavior?](doc/block-inverse.md) · `doc/block-inverse.md`

### Guides and companion notes

[Back to file groups](#all-markdown-files)

- [Matrix representatives for CCXXX §6](doc/adaptive-flags.md) · `doc/adaptive-flags.md`
- [DSP V · Can several arithmetic rewrites do what one cannot?](doc/additive-rewrites.md) · `doc/additive-rewrites.md`
- [Using the filtration API](doc/api-examples.md) · `doc/api-examples.md`
- [Research track — Arithmetic control of canonical filtrations](doc/arithmetic-flag-control-roadmap.md) · `doc/arithmetic-flag-control-roadmap.md`
- [DSP IV · Arithmetic guards on category-equation rewrites](doc/arithmetic-rewrite-neighbors.md) · `doc/arithmetic-rewrite-neighbors.md`
- [Verification matrix for CCXXIX](doc/arithmetic-verification.md) · `doc/arithmetic-verification.md`
- [Lattice search benchmarks](doc/benchmarks.md) · `doc/benchmarks.md`
- [DSP V · How many observed wires does the equation need?](doc/block-characters.md) · `doc/block-characters.md`
- [DSP V · Which observations determine an ordered equation?](doc/block-equations.md) · `doc/block-equations.md`
- [Certified lattice-guided transformation](doc/certified-transformation.md) · `doc/certified-transformation.md`
- [Research continuation prompt](doc/continuation-prompt.md) · `doc/continuation-prompt.md`
- [Illustrated crystal examples](doc/crystal-examples.md) · `doc/crystal-examples.md`
- [DSP II · From a lattice back to a filter equation](doc/delay-filtration.md) · `doc/delay-filtration.md`
- [Minimizing the divisibility walk equation](doc/divisibility-minimum.md) · `doc/divisibility-minimum.md`
- [Paper companion — A divisibility network in two representations](doc/divisibility-walk.md) · `doc/divisibility-walk.md`
- [Equality saturation, first implementation](doc/equality-saturation.md) · `doc/equality-saturation.md`
- [Verification matrix for CCXXX](doc/extremal-verification.md) · `doc/extremal-verification.md`
- [Which signal-flow results apply to category equations?](doc/filter-equation-neighbors.md) · `doc/filter-equation-neighbors.md`
- [What does fixing a second vector cost?](doc/fixer-audit.md) · `doc/fixer-audit.md`
- [Selective four-paper geometry salvage — 2026-12-05](doc/four-paper-geometry-salvage-2026-12-05.md) · `doc/four-paper-geometry-salvage-2026-12-05.md`
- [When can two Poincaré translates share a denominator?](doc/frame-separation.md) · `doc/frame-separation.md`
- [Illustrated examples: turning and scaling lattices](doc/geometric-examples.md) · `doc/geometric-examples.md`
- [GRH arithmetic geometry salvage — easy cases first (2026-12-06)](doc/grh-geometry-salvage-2026-12-06.md) · `doc/grh-geometry-salvage-2026-12-06.md`
- [Separate divisibility loss from index cost](doc/index-allowance.md) · `doc/index-allowance.md`
- [Introduction: lattices and lattice equations](doc/introduction.md) · `doc/introduction.md`
- [What does an involutive translate add?](doc/involution-cost.md) · `doc/involution-cost.md`
- [How often does a reading leave a long list?](doc/large-fibers.md) · `doc/large-fibers.md`
- [Lean coverage report](doc/lean-coverage.md) · `doc/lean-coverage.md`
- [How much of the recent lattice mathematics is here?](doc/lean-lattice-coverage.md) · `doc/lean-lattice-coverage.md`
- [Local-to-Global Obstructions in Tensor Filtrations and Digital Filter Cascades](doc/local-to-global.md) · `doc/local-to-global.md`
- [Choosing one row for an entire fiber](doc/observation-decisions.md) · `doc/observation-decisions.md`
- [Two lattices for the same observation](doc/observation-lattices.md) · `doc/observation-lattices.md`
- [OpenAI Math neighbors for lattice filtrations](doc/openai-math-neighbors.md) · `doc/openai-math-neighbors.md`
- [How much of the target can the translates miss?](doc/overlap-audit.md) · `doc/overlap-audit.md`
- [When do two rows say the same thing?](doc/overlap-incidence.md) · `doc/overlap-incidence.md`
- [What can overlapping observations tell us together?](doc/overlap-information.md) · `doc/overlap-information.md`
- [Prime chains and graded flag counts](doc/prime-flags.md) · `doc/prime-flags.md`
- [When does the mean projection see the whole rank gain?](doc/projection-defect.md) · `doc/projection-defect.md`
- [Second quality control review](doc/quality-control-followup.md) · `doc/quality-control-followup.md`
- [Third quality control review](doc/quality-control-third.md) · `doc/quality-control-third.md`
- [Quality control review](doc/quality-control.md) · `doc/quality-control.md`
- [When does a joint integer function split into pair functions?](doc/record-torsion.md) · `doc/record-torsion.md`
- [Research directions](doc/research-directions.md) · `doc/research-directions.md`
- [Research guide](doc/research-guide.md) · `doc/research-guide.md`
- [CCXVII §9 — Can both lattices use the same adapted basis?](doc/shifted-sections.md) · `doc/shifted-sections.md`
- [CXCII — Can a sieve measurement produce the critical line?](doc/sieve-origin-spectrum.md) · `doc/sieve-origin-spectrum.md`
- [CXCII companion — What can three sieve coefficients prove about zeta zeros?](doc/sieve-zero-proofs.md) · `doc/sieve-zero-proofs.md`
- [Paper 1 proof-translation index](doc/source-proof-index.md) · `doc/source-proof-index.md`
- [Research note for CL — Strictly stable finite-index sublattices](doc/stable-sublattice-existence.md) · `doc/stable-sublattice-existence.md`
- [DSP III · Which observations determine an equation?](doc/stream-equation-neighbors.md) · `doc/stream-equation-neighbors.md`
- [Which observations determine a canonical filtration?](doc/structural-recovery.md) · `doc/structural-recovery.md`
- [Research design: lattice-guided equality saturation](doc/structure-aware-symbolic-solver.md) · `doc/structure-aware-symbolic-solver.md`
- [Simple symbolic shortest-vector search (paper-aligned)](doc/symbolic-shortest-vector.md) · `doc/symbolic-shortest-vector.md`
- [LXXXVIII supplement: Tensor fractal rhythm and lyrics](doc/tensor-fractal-lyrics.md) · `doc/tensor-fractal-lyrics.md`
- [Resume the theta correspondence programme](doc/theta-continuation-prompt.md) · `doc/theta-continuation-prompt.md`
- [A boundary case of the finite Fourier square](doc/theta-fourier-boundary.md) · `doc/theta-fourier-boundary.md`
- [Category equations, theta lifts and arithmetic correspondences](doc/theta-research-roadmap.md) · `doc/theta-research-roadmap.md`
- [Theta research source index](doc/theta-source-index.md) · `doc/theta-source-index.md`
- [A finite block example of the upstream square law](doc/theta-square-blocks.md) · `doc/theta-square-blocks.md`
- [Can a bounded tied row identify one endpoint?](doc/tied-endpoints.md) · `doc/tied-endpoints.md`
- [Dependency vulnerability assessment](doc/vulnerability-assessment.md) · `doc/vulnerability-assessment.md`

### Papers and reviews

[Back to file groups](#all-markdown-files)

- [Research papers](paper/README.md) · `paper/README.md`
- [Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains](paper/arithmetic-control-v3/README.md) · `paper/arithmetic-control-v3/README.md`
- [Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains](paper/arithmetic-control-v4/README.md) · `paper/arithmetic-control-v4/README.md`
- [Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains](paper/arithmetic-flag-control-draft.md) · `paper/arithmetic-flag-control-draft.md`
- [Editorial revision — 13 December 2026](paper/arithmetic-flag-control-editorial-review.md) · `paper/arithmetic-flag-control-editorial-review.md`
- [Paper literature audit — prescribed canonical lattice flags](paper/arithmetic-flag-control-literature.md) · `paper/arithmetic-flag-control-literature.md`
- [Manuscript plan — Arithmetic control of canonical lattice filtrations](paper/arithmetic-flag-control-outline.md) · `paper/arithmetic-flag-control-outline.md`
- [Manuscript proof and reference audit](paper/arithmetic-flag-control-proof-audit.md) · `paper/arithmetic-flag-control-proof-audit.md`
- [Version 2 revision notes](paper/arithmetic-flag-control-v2-revision.md) · `paper/arithmetic-flag-control-v2-revision.md`
- [Independent finite verification — arithmetic flag control](paper/arithmetic-flag-control-verification.md) · `paper/arithmetic-flag-control-verification.md`
- [Category equations and their roots](paper/category-equations/README.md) · `paper/category-equations/README.md`
- [Proof coverage for the divisibility walk](paper/divisibility-walk/CLAIM_MAP.md) · `paper/divisibility-walk/CLAIM_MAP.md`
- [Finite-size bias in stationary coincidences on the divisibility graph](paper/divisibility-walk/README.md) · `paper/divisibility-walk/README.md`
- [From the sieve to a finite test](paper/divisibility-walk/preliminary.md) · `paper/divisibility-walk/preliminary.md`
- [Can a lattice filtration improve channel pruning?](paper/neural-pruning/README.md) · `paper/neural-pruning/README.md`
- [Quantum Error Correction on Least-Prime-Factor Supports](paper/quantum-sieve/README.md) · `paper/quantum-sieve/README.md`
- [Canonical filtrations of dyadic sieve probability roots](paper/root-tower/README.md) · `paper/root-tower/README.md`
- [How the sieve lattice fits the literature](paper/root-tower/literature.md) · `paper/root-tower/literature.md`
- [Why the main height cancels](paper/selected-rank/README.md) · `paper/selected-rank/README.md`
- [Referee checks on the selected-rank paper](paper/selected-rank/review.md) · `paper/selected-rank/review.md`
- [Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres](paper/sieve-certificates/README.md) · `paper/sieve-certificates/README.md`
- [certXiv working notes](paper/sieve-certificates/certxiv.md) · `paper/sieve-certificates/certxiv.md`
- [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements](paper/sieve-family-v4/README.md) · `paper/sieve-family-v4/README.md`
- [Proof and evidence map](paper/sieve-family/CLAIM_MAP.md) · `paper/sieve-family/CLAIM_MAP.md`
- [The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning](paper/sieve-family/README.md) · `paper/sieve-family/README.md`
- [Evidence for Chapter CXCIII, version 3](paper/sieve-mean-square/CLAIM_MAP.md) · `paper/sieve-mean-square/CLAIM_MAP.md`
- [Sources and verification records for Chapter CXCIII](paper/sieve-mean-square/EVIDENCE.md) · `paper/sieve-mean-square/EVIDENCE.md`
- [Moving sieve boundaries and the mean square of the Riemann zeta function](paper/sieve-mean-square/README.md) · `paper/sieve-mean-square/README.md`
- [From walker origins to the critical-line mean square](paper/sieve-mean-square/literature.md) · `paper/sieve-mean-square/literature.md`
- [Finite-list recovery from a rational observation](paper/tied-roots/README.md) · `paper/tied-roots/README.md`

### Research notes and replays

[Back to file groups](#all-markdown-files)

- [Connections between chapters](research/connections.md) · `research/connections.md`
- [Failed ideas and counterexamples](research/failures.md) · `research/failures.md`
- [Observations](research/observations.md) · `research/observations.md`
- [Questions to try](research/questions.md) · `research/questions.md`
- [The two final comparisons, line by line](research/upstream/editions.md) · `research/upstream/editions.md`
- [Replaying the selected-rank comparison](research/upstream/selected-replay.md) · `research/upstream/selected-replay.md`
