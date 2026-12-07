# Canonical slopes, degrees and duality

[Back to example categories](../../README.md#ml-kem-paper-examples) · Chapters XXX–XLVI.

30. [XXX — Translation of the canonical-filtration proof](../slope-proof-translation.md): Reconstruct Theorem 10.1 via score cuts, derive the high-to-low rectangle and its residual, and test exact finite models and Lean lemmas.
    Run `python -m lattice_filtration_equations.slope_proof`.
31. [XXXI — Source audit and the parallelogram rule](../slope-source-audit.md): Audit XXX against Paper 1, translate Lemma 10.10, and separate the quotient diamond from metric and index certificates. See the [whole-paper proof index](../source-proof-index.md).
    Run `python -m lattice_filtration_equations.slope_source_audit`.
32. [XXXII — Additivity, finite index, and images](../degree-laws-translation.md): Translate the common metric dependencies of slope vanishing and the parallelogram rule, with an exact quotient-factorization example and a norm-versus-volume control.
    Run `python -m lattice_filtration_equations.degree_laws`.
33. [XXXIII — Dual lattices and slope reversal](../slope-duality-translation.md): Reverse the typed quotient triangle and verify the two annihilator isometries with a nonorthogonal Gram. Connect the result to the dual canonical filtration.
    Run `python -m lattice_filtration_equations.slope_duality`.
34. [XXXIV — Tensor products, exterior powers, and scaling](../degree-products-translation.md): Use a frozen incidence calculation to verify exterior multiplicities, with exact Kronecker and compound determinants and weighted scaling controls.
    Run `python -m lattice_filtration_equations.degree_products`.
35. [XXXV — Finiteness of bounded-degree submodules](../slope-finiteness-translation.md): Compare Grayson's exterior-power proof with the original Lean reduced-basis proof, then certify exact primitive planes in a bounded exterior box.
    Run `python -m lattice_filtration_equations.slope_finiteness`.
36. [XXXVI — Strict canonical-polygon criterion](../slope-polygon-criterion-translation.md): Use a frozen rectangle residual to select the two cap neighbors; check exact examples that separate strictness, concavity and majorization.
    Run `python -m lattice_filtration_equations.slope_polygon_criterion`.
37. [XXXVII — Candidate polygons and stage recovery](../slope-candidate-polygon-translation.md): Recover true stages above a strict error threshold, with exact finite envelopes and a sharp failure at equality.
    Run `python -m lattice_filtration_equations.slope_candidate_polygon`.
38. [XXXVIII — Slope vanishing through the image](../slope-vanishing-translation.md): Factor through the true kernel quotient and restricted image; check the strict cutoff, the saturation loss, and a false bound from a principal Gram block.
    Run `python -m lattice_filtration_equations.slope_vanishing`.
39. [XXXIX — Threshold term via projection vanishing](../slope-threshold-projection-translation.md): Compare tied maximizers, explain strictness from maximal rank, and distinguish a typed zero projection from its unchanged graph.
    Run `python -m lattice_filtration_equations.slope_threshold_projection`.
40. [XL — Shifted maps and chain bounds](../slope-shift-chain-translation.md): Infer and test a missing quotient arrow, contrast zero and nonzero controls, and compare the recurring projection proofs.
    Run `python -m lattice_filtration_equations.slope_shift_chain`.
41. [XLI — Threshold cuts and the canonical polygon](../slope-canonical-polygon-translation.md): Distinguish supporting faces from vertices and derive the opposite dual cut by complement and reversal.
    Run `python -m lattice_filtration_equations.slope_canonical_polygon`.
42. [XLII — Euclidean and module filtrations](../slope-module-bridge-translation.md): Use isometry invariance and field dimension to identify module steps, and test the original orthogonal example and a Gaussian tied cut.
    Run `python -m lattice_filtration_equations.slope_module_bridge`.
43. [XLIII — Hermitian definitions and normalization](../hermitian-definition-concordance.md): Track place weights, top ideals and quotient metrics, with a mixed-place exact control and an explicit Euclidean convention.
    Run `python -m lattice_filtration_equations.slope_place_concordance`.
44. [XLIV — The Euclidean threshold sublattice](../euclidean-threshold-translation.md): Transport the closed/strict cut to determinant units and check how short-vector containment differs from membership.
    Run `python -m lattice_filtration_equations.slope_euclidean_threshold`.
45. [XLV — Successive determinants and minima](../successive-determinants-translation.md): Compare rank cutoffs, prefix products, reciprocal dual slots and the analytic bounds, with ties and skew controls.
    Run `python -m lattice_filtration_equations.slope_successive_determinants`.
46. [XLVI — Module lines and rational comparisons](../module-lines-determinant-translation.md): Separate cyclic generation, saturation, strict Hadamard, and the positive-power comparison.
    Run `python -m lattice_filtration_equations.slope_module_lines`.

**Python example sources:** [`slope_proof.py`](../../src/lattice_filtration_equations/slope_proof.py) · [`slope_source_audit.py`](../../src/lattice_filtration_equations/slope_source_audit.py) · [`degree_laws.py`](../../src/lattice_filtration_equations/degree_laws.py) · [`slope_duality.py`](../../src/lattice_filtration_equations/slope_duality.py) · [`degree_products.py`](../../src/lattice_filtration_equations/degree_products.py) · [`slope_finiteness.py`](../../src/lattice_filtration_equations/slope_finiteness.py) · [`slope_polygon_criterion.py`](../../src/lattice_filtration_equations/slope_polygon_criterion.py) · [`slope_candidate_polygon.py`](../../src/lattice_filtration_equations/slope_candidate_polygon.py) · [`slope_vanishing.py`](../../src/lattice_filtration_equations/slope_vanishing.py) · [`slope_threshold_projection.py`](../../src/lattice_filtration_equations/slope_threshold_projection.py) · [`slope_shift_chain.py`](../../src/lattice_filtration_equations/slope_shift_chain.py) · [`slope_canonical_polygon.py`](../../src/lattice_filtration_equations/slope_canonical_polygon.py) · [`slope_module_bridge.py`](../../src/lattice_filtration_equations/slope_module_bridge.py) · [`slope_place_concordance.py`](../../src/lattice_filtration_equations/slope_place_concordance.py) · [`slope_euclidean_threshold.py`](../../src/lattice_filtration_equations/slope_euclidean_threshold.py) · [`slope_successive_determinants.py`](../../src/lattice_filtration_equations/slope_successive_determinants.py) · [`slope_module_lines.py`](../../src/lattice_filtration_equations/slope_module_lines.py)
