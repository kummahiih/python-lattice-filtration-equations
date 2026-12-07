# Exact basis construction and orthogonal geometry

[Back to example categories](../../README.md#ml-kem-paper-examples) · Chapters LXXXIX–CV.

89. [LXXXIX — Exact basis construction and orthogonal geometry](../basis-construction.md): Construct a saturated prefix basis from independent vectors, reduce it, and verify exact Gram--Schmidt length ratios and the typed basis change.
    Run `python -m lattice_filtration_equations.basis_construction`.

90. [XC — Orthogonal lattice decomposition and symbolic direct sums](../orthogonal-decomposition.md): Verify integral orthogonal frames and projector identities, discover coordinate blocks, and keep repeated direct sums factored.
    Run `python -m lattice_filtration_equations.orthogonal`.

91. [XCI — Tensor geometry and Barnes–Wall lattices](../tensor-geometry.md): Exact factored tensor metrics, the two quadratic-ring slices, subset-transform coordinates, and a binary discriminant normalization.
    Run `python -m lattice_filtration_equations.tensor_geometry`.

92. [XCII — Quadratic embeddings and trace metrics](../quadratic-geometry.md): Exact real and imaginary quadratic metrics, trace and Euclidean duals, principal fractional ideals, and the unweighted maximal-order filtration classification.
    Run `python -m lattice_filtration_equations.quadratic_geometry`.

93. [XCIII — Finite level structures and periodically labeled lattices](../level-geometry.md): Canonical quotient labels by full-rank integer kernels, exact quotient automorphisms and supplied lattice-isometry checks, with coefficient-chart periodic motifs.
    Run `python -m lattice_filtration_equations.level_geometry`.

94. [XCIV — Exterior geometry, areas and volumes](../exterior-geometry.md): Signed wedge coordinates, factored compound metrics, complementary dual volumes, induced typed maps and exact filtration volume ledgers.
    Run `python -m lattice_filtration_equations.exterior_geometry`.

95. [XCV — Reciprocal lattices and geometric density](../reciprocal-geometry.md): Exact rational reciprocal periods, periodic position density, reciprocal phases, Gaussian density bounds and dual filtration checks.
    Run `python -m lattice_filtration_equations.reciprocal_geometry`.

96. [XCVI — Dominance order and partition equations](../partition-geometry.md): Ordered dominance and exact Abel certificates, compressed shape multiplicities, reduced-width loss, paired column replacements, and log-free determinant evaluation.
    Run `python -m lattice_filtration_equations.partition_geometry`.

97. [XCVII — Exact geometric certificates](../geometric-certificates.md): Exact rational form order, signed degree comparisons, integral tensor-exterior witnesses, and certified degree polygon error bounds for supplied saturated flags.
    Run `python -m lattice_filtration_equations.geometric_certificates`.

98. [XCVIII — Certificate-preserving symbolic geometry](../certified-symbolic-geometry.md): Recheck transported integral forms, polygon flags, density and finite-level quotient maps after exact typed-map simplification.
    Run `python -m lattice_filtration_equations.certified_geometry`.

99. [XCIX — Factored congruence witnesses and symbolic metrics](../factored-congruence-witnesses.md): Verified ambient or compound form factors, lazy exterior-tensor entries, small-factor congruence transport and shared polygon checks.
    Run `python -m lattice_filtration_equations.factored_certificates`.

100. [C — Certified duality and subquotient operations](../derived-geometric-certificates.md): Replayable proof tapes deriving universal rank bounds and polygon slack under duality, saturated flag subquotients and integral isometries.
    Run `python -m lattice_filtration_equations.derived_certificates`.

101. [CI — Certificate-preserving category-equation simplification](../certified-graph-simplification.md): Frozen graph path ledgers and explicit replay of isometry and adapted quotient polygon obligations after graph extraction.
    Run `python -m lattice_filtration_equations.certified_graph`.

102. [CII — Certified Euclidean minima and closest points](../euclidean-minima-certificates.md): Exact small-rank successive length minima and closest-point ties, and non-enumerative optimality from replayable polygon bounds.
    Run `python -m lattice_filtration_equations.euclidean_minima`.

103. [CIII — Successive-length bounds from certified filtrations](../filtration-length-bounds.md): Projected window-product inequalities, exact rational root comparisons and individual Euclidean minima intervals, with attained bounds certifying exactness.
    Run `python -m lattice_filtration_equations.filtration_length_bounds`.

104. [CIV — Symbolic synthesis of Euclidean length certificates](../length-certificate-synthesis.md): Bounded metric-derived integral-form candidates, adapted charts, rational polygon slack and incidence-metric proposals with independent certificate replay.
    Run `python -m lattice_filtration_equations.length_synthesis`.

105. [CV — Arithmetic refinement of geometric length certificates](../length-certificate-refinement.md): Exact quadratic-content rounding for lengths and exterior volumes, cross-window isolation, and compatible proof portfolios.
    Run `python -m lattice_filtration_equations.length_refinement`.

- [Illustrated supplement — Simple symbolic shortest-vector search](../symbolic-shortest-vector.md): Signed category-equation proposals and globally checked geometric minima, distinct from route length. Run `python -m lattice_filtration_equations.symbolic_shortest_vector`.

106. [CVI — Comparative performance of symbolic geometric search](../svp-benchmark.md): Matched toy rank-two SVP baselines, candidate-count control, measured construction and verification time and Python memory peaks. Run `python -m lattice_filtration_equations.svp_benchmark --repeat 5`.

107. [CVII — Lightweight first-minimum certificates](../lightweight-svp.md): Direct quadratic-content and scaled identity verification, matched benchmark extension. Run `python -m lattice_filtration_equations.lightweight_svp`.

**Python example sources:** [`basis_construction.py`](../../src/lattice_filtration_equations/basis_construction.py) · [`orthogonal.py`](../../src/lattice_filtration_equations/orthogonal.py) · [`tensor_geometry.py`](../../src/lattice_filtration_equations/tensor_geometry.py) · [`quadratic_geometry.py`](../../src/lattice_filtration_equations/quadratic_geometry.py) · [`level_geometry.py`](../../src/lattice_filtration_equations/level_geometry.py) · [`exterior_geometry.py`](../../src/lattice_filtration_equations/exterior_geometry.py) · [`reciprocal_geometry.py`](../../src/lattice_filtration_equations/reciprocal_geometry.py) · [`partition_geometry.py`](../../src/lattice_filtration_equations/partition_geometry.py) · [`geometric_certificates.py`](../../src/lattice_filtration_equations/geometric_certificates.py) · [`certified_geometry.py`](../../src/lattice_filtration_equations/certified_geometry.py) · [`factored_certificates.py`](../../src/lattice_filtration_equations/factored_certificates.py) · [`derived_certificates.py`](../../src/lattice_filtration_equations/derived_certificates.py) · [`certified_graph.py`](../../src/lattice_filtration_equations/certified_graph.py) · [`euclidean_minima.py`](../../src/lattice_filtration_equations/euclidean_minima.py) · [`filtration_length_bounds.py`](../../src/lattice_filtration_equations/filtration_length_bounds.py) · [`length_synthesis.py`](../../src/lattice_filtration_equations/length_synthesis.py) · [`length_refinement.py`](../../src/lattice_filtration_equations/length_refinement.py) · [`symbolic_shortest_vector.py`](../../src/lattice_filtration_equations/symbolic_shortest_vector.py) · [`svp_benchmark.py`](../../src/lattice_filtration_equations/svp_benchmark.py) · [`lightweight_svp.py`](../../src/lattice_filtration_equations/lightweight_svp.py)
