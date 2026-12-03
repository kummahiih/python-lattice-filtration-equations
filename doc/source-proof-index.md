# Paper 1 proof-translation index

**Source:** Anthropic, *Galactic quasi-polynomial quantum algorithms for integral and module lattices*, title-page date November 2026 (no printed version number). [Pinned PDF](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf), Git blob 7923d429bb02cff07f82cf4959090bba23b36d74, 283 PDF pages. [Original Lean tree](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices), commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b; [upstream numbered-item index](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/INDEX.md#paper-1) and [statement departures](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/departures.md#paper-1). The PDF is the source for printed claims; Lean may reorganize the proof. Maths only; identifying a section below does not translate or implement it.

**Status vocabulary:** Pending = not individually audited; Source-read = checked against the PDF; Reconstruction = a mathematical reconstruction including alternatives; Translated = faithful argument with obligations made explicit; Example = exact executable slice only; Local Lean = conditional theorem in this repo; Upstream proof read = inspected original statement/proof, not a local rerun. None of the local items is a full formalization of the original metric theorem.

## Current proof block

In the Lean column, paths are relative to the upstream lattices directory. Local chapter links: [XXX](slope-proof-translation.md), [XXXI](slope-source-audit.md), [local Lean scope](../lean/README.md), [local Lean file](../lean/SlopeProof.lean).

| Printed item | Dependencies used in this translation | Upstream Lean path and declaration | Local status |
| --- | --- | --- | --- |
| 1.2 (15): rational lattices, metric dual and orthogonal summands | Integral bases, determinant and pairing | proof/QL/LinAlg/Form/Lattice.lean: mem_dualLattice, IsIntegralOn.le_dualLattice, isBasis_dualFamily, isSummand_iff_exists; Form/Matrix.lean: bilin_inv_mulVec | Concordance [LII](lattice-conventions-concordance.md); exact dual and basis-index Example |
| 1.3 (15), Appendix A.2 notation (247): Gaussian law on the metric dual | 1.2 and 9.4; positive definite inverse form; shifted mass and scalar width | proof/QLStatement/P01/Data/Integral.lean: gaussProb; proof/QL/P01/Sampler/Width.lean: quad_inv_mul, summable_sharp, map_ints_sharpLaw; proof/QL/Lattice/Gauss/Mass/Basic.lean: latticeGaussian_real | Concordance [LIII](gaussian-definition-concordance.md); exact normalization and cross-term Example; Local Lean strict finite order; no sampling |
| 9.4 (43–44): algebraic dual, relative trace/norm, Gaussian form notation | 1.2; inverse form; relative positive order; Appendix A.2 | proof/QL/LinAlg/Form/Matrix.lean: sesq_mulVec; Positive/Relative.lean: le_trace_smul, trace_inv_mul_le_card; proof/QL/P01/Part1/Tools/Masses.lean: rhoForm_smul | Concordance [LII](lattice-conventions-concordance.md); exact relative spectral Example; Local Lean capped sum |
| 9.3 (42–43): Euclidean/module ranks, action, saturation and scalar restriction | 10.1 for term invariance; irreducibility of the power-of-two polynomial; orthogonal projection and dual pairing | proof/QLStatement/Base/Lattice/Modules.lean: IsModLat, IsSubmod, IsRational; proof/QL/Lattice/Module/Basic.lean: sq, dvd_rk, sub, along, dual; Module/Filtration.lean: semistable_iff | Concordance [LI](module-definition-concordance.md); exact typed metric quotient, support and sign Example; Local Lean rank equality |
| 10.3, 10.4 (54–55): lattice, metrics, rank and degree | Number field places; fractional ideals; quotient metric; 10.5 for slope extrema | proof/QL/Lattice/Hermitian/Basic.lean and Degree/TopPower.lean: IsPseudoBasis.deg_eq, Metric.deg_idealLine; Degree/Covolume.lean: Metric.covol_eq | Concordance [XLIII](hermitian-definition-concordance.md); mixed-place Example; Local Lean integer cancellation and offset |
| 10.5 (55–56): Additivity, Index and Images | 10.3–10.4; pseudo-bases, orthogonal projections, determinants, finite index | proof/QL/Lattice/Hermitian/Degree/Additivity.lean: QL.HermitianLattice.deg_eq_add_quotient, rk_eq_add_quotient, mu_quotient_le_mu_imageUnder_operatorNorm; Degree/Index.lean: QL.HermitianLattice.IsPair.exists_sub, QL.Metric.deg_eq_sub_log_relIndex; Degree/Scaling.lean: QL.Metric.deg_le_deg_imageUnder | Translated [XXXII](degree-laws-translation.md); upstream quotient, index, and image proofs read; exact Euclidean Example; Local Lean integer ledgers |
| 10.5 (55–56): Duality | 10.3–10.5 Additivity; bidual, pseudo-basis, orthogonal quotient metrics | proof/QL/Lattice/Hermitian/Degree/Duality.lean: QL.HermitianLattice.deg_dual, mu_dual, exists_iso_dual, muMax_dual; proof/QL/Lattice/Hermitian/Filtration/Dual.lean: isIsometry_dual_quotient, exists_isIsometry_quotient_dual, exists_isIsometry_subquotient_dual | Translated [XXXIII](slope-duality-translation.md); upstream bodies read; exact Euclidean Example; Local Lean order slice |
| 10.5 (55–56): Tensor products and Scaling | 10.3–10.4; Kronecker and compound determinants, place weights | proof/QL/Lattice/Hermitian/Degree/Product.lean: QL.Metric.deg_tensorSpan, deg_exteriorPowerModule; QL.HermitianLattice.mu_tensor, mu_wedge; Degree/Scaling.lean: QL.Metric.deg_smul, mu_smul | Translated [XXXIV](degree-products-translation.md); upstream bodies read; exact Example; Local Lean integer slice |
| 10.5 (55–56): Finiteness | 10.3–10.4, restriction of scalars and covolume normalization; Grayson Lemma 1.15 (exterior powers); upstream Lean (different reduced-basis proof) | proof/QL/Lattice/Hermitian/Degree/Laws.lean: QL.HermitianLattice.finite_le_deg; Degree/Covolume.lean: QL.Metric.deg_eq_covol; proof/QL/Lattice/Reduce/Finite.lean: QL.Euclid.IsDiscreteLattice.finite_covol_le | Translated [XXXV](slope-finiteness-translation.md); cited proof and upstream bodies checked separately; exact rank-four Example; Local Lean bounded-code slice |
| 10.6 (56): slope vanishing | 10.4, 10.5 Images and Index | proof/QL/Lattice/Hermitian/Filtration/Scale.lean: QL.HermitianLattice.eq_zero_of_slopes_mapNorm, eq_zero_of_slopes; Degree/Laws.lean: mu_le_muMax | Translated [XXXVIII](slope-vanishing-translation.md); upstream bodies read; exact Example; Local Lean strict contradiction and weak-boundary arithmetic |
| 10.7(a,b) (56–57): threshold term and greatest maximizer | 10.4, 10.5 Additivity/Finiteness/Index, 10.6; upstream generic projection comparison uses supermodularity from 10.10(a) | proof/QL/Lattice/Hermitian/Filtration/Scale.lean: HermitianLattice.existsUnique_ge, le_ge, ge_le, deg_sub_le_ge, le_ge_of_deg_sub_eq; proof/QL/Lattice/Slope/Scale.lean: Degree.exists_isMaxH_rk, existsUnique_ge; Basic.lean: le_of_slopes | Translated [XXXIX](slope-threshold-projection-translation.md); upstream bodies read; exact Example; Local Lean integer score slice |
| 10.7(c,d) (57): shifted functoriality and chain bounds | 10.5, 10.6, 10.7(a,b); 10.10(a) for alternate score proofs | proof/QL/Lattice/Hermitian/Filtration/Scale.lean: imageUnder_ge_le_operatorNorm, imageUnder_ge_eq, muMax_le_of_isFlag; proof/QL/Lattice/Slope/Scale.lean: muMaxOn_le_max, min_le_muMinOn | Translated [XL](slope-shift-chain-translation.md); upstream bodies read; exact examples and reusable typed descent; Local Lean surjectivity and vanishing |
| 10.8 (57–58): chain, characterization, dual and subquotients | 10.7; 10.5 Duality/Finiteness and metric quotient identities | PaperDetails/P01/PartTwo.lean: QL.P01.Corollary_10_8; proof/QL/P01/Main/HermitianSlopes.lean: QL.HermitianLattice.canonicalFiltration, isTheChain | Translated [XLI](slope-canonical-polygon-translation.md); upstream chain and polygon proofs read; metric duality reused from XXXIII; exact Example and local endpoint slice |
| 10.9 (58): polygon and slopes | 10.4, 10.8 | proof/QL/P01/Lemmas/Degrees.lean: QL.HermitianLattice.upperBoundary_natCast, muAt_eq, muAt_ends | Translated [XLI](slope-canonical-polygon-translation.md); integer polygon and slopes; witnessed rank-space example, not a local metric formalization |
| 10.1 (53; proof 59): Euclidean canonical filtration | 10.7(c), 10.8, 9.3 for normalization and module conventions | PaperDefs/P01/PartTwo.lean: QL.P01.Theorem_10_1; proof/QL/Named/PartTwo.lean: QL.ModuleLattices.canonicalFiltration_holds | Translated [XLII](slope-module-bridge-translation.md); Euclidean and module bodies read; exact Example; Local Lean preservation and rank induction only |
| 10.2 (53–54): orthogonal example | 10.1 | Fig. 10.1 indexed upstream; exact example declaration not asserted | Translated and exactly reproduced in [XLII](slope-module-bridge-translation.md) |
| 10.10(a,b) (59): parallelogram and rank-one bound | 10.3–10.5 Additivity, Images, Index | proof/QL/P01/Lemmas/Degrees.lean: QL.HermitianLattice.supermodular, le_deg_cut; proof/QL/Lattice/Hermitian/Degree/Laws.lean: deg_add_deg_le, deg_subquotient_le, neg_mean_log_le_deg_line | Translated XXXI; upstream proof bodies read; exact Euclidean rank-two Example; Local Lean integer ledger |
| 10.11 (60): strict proper-term criterion | 10.8 Characterization, 10.9 least majorant, 10.10(a) | proof/QL/P01/Lemmas/Degrees.lean: HermitianLattice.criterion; proof/QL/Lattice/Slope/Polygon.lean: Degree.isTerm_of_concave | Translated [XXXVI](slope-polygon-criterion-translation.md); upstream bodies read; exact Example; Local Lean integer inequality slice |
| 10.12–10.13 (60): finite candidate polygon and stage recovery | 10.8 uniqueness, 10.9 slopes, 10.11 proper-term criterion | proof/QL/P01/Lemmas/Degrees.lean: HermitianLattice.isLeast_polygonOf, determined; proof/QL/Lattice/Slope/PolygonOf.lean: Degree.mem_of_polygon_le; proof/QL/Analysis/Polygon/Majorant.lean: IsPlot.mem_of_isVertex | Translated [XXXVII](slope-candidate-polygon-translation.md); upstream bodies read; exact Example; Local Lean integer error and lowering slices |
| 11.1–11.2 (61): Euclidean threshold and bounds | 9.3, 10.5 Duality, 10.7(a–d); (11.1) | proof/QL/Lattice/Filtration/Below.lean: eq_below_iff, mem_below, covol_below_le, linearImage_below; Extremes.lean: ndMax_along_le, iInf_le_ndMin, ndMax_le_iSup | Translated [XLIV](euclidean-threshold-translation.md); exact diagonal Example; Local Lean order slice |
| 11.3–11.4 (61–62): successive determinants and comparisons | 10.5, 10.7–10.9, 11.2, A.2 Poisson summation, Minkowski's first theorem | proof/QL/Lattice/Filtration/Profile.lean: isLeast_ndj, ndj_dual, prod_ndj, isGreatest_pow_div_covol, ndj_mem_Icc, ndj_le_lam; Smoothing/Slopes.lean: prod_max_le_rhoSet, ndj_last_le_smoothing | Translated [XLV](successive-determinants-translation.md); rational slot Example; Poisson translated in XLVII; Minkowski external |
| 11.5–11.6 (62–63): saturated module lines and rational determinant comparison | 9.3, 10.1, 10.5 Index, 11.2–11.4, Hadamard | proof/QL/Lattice/Module/Filtration.lean, Lines.lean; proof/QL/Lattice/Euclid/Volume/Covolume.lean: nd_le_iff_pow; proof/QL/Lattice/Filtration/Profile.lean | Translated [XLVI](module-lines-determinant-translation.md); exact cyclotomic rank-one Example; comparison of supplied powers, no decoding procedure |

| A.2(a,c) (248): Poisson identity, coset bounds and two width monotonicities | Poisson summation for Schwartz functions; Fourier transform of a Gaussian; reciprocal order | proof/QL/Lattice/Gauss/Mass/Basic.lean: rhoCoset_poisson_bounds, gaussianMass_eq_dual, rhoSet_monotoneOn; proof/QL/Gauss/Form/Basic.lean: formMass_poisson, formMass_neg | Translated [XLVII](gaussian-mass-translation.md); rational shell Example; Local Lean additive bound; (b) in XLVIII |
| A.2(b), A.3, A.4 (248): quadratic tail and linear moment bound | A.2(a), spectral theorem, Markov inequality, completing the square | proof/QL/Lattice/Gauss/Tail/Quadratic.lean: latticeLaw_quad_tail, latticeLaw_quad_tail', latticeGaussian_inner_tail, latticeLaw_ex_exp; Subgauss.lean: hasSum_cosetLaw_exp; proof/QL/Gauss/Form/Tail.lean: quad_tail_aux, formLaw_quad_tail, formLaw_quad_tail_weak | Translated [XLVIII](gaussian-tilt-translation.md); rational diagonal and shift Examples; Local Lean tail-order composition |

| A.5 (249): Gaussian mass outside a ball | A.2(b); original versus weighting metric; first minimum; isolating the zero term | proof/QL/P01/Part1/Tools/Masses.lean: conc; proof/QL/Gauss/Form/Ball.lean: formLaw_ball_tail, gaussMass_ball_le, formMass_sub_one_le | Translated [XLIX](gaussian-envelopes-translation.md); rational shell Example; Local Lean self-bound |
| A.6(a), (A.1) (249): dual mass from bounded Gram–Schmidt lengths | A.2(a); Gram–Schmidt; positive iterated sums; geometric tail | proof/QL/Gauss/Schmidt/Mass.lean: formMass_succ_le, formMass_inv_le_of_gsSq; proof/QL/Gauss/Int/Mass.lean: intMass_mem; proof/QL/Lattice/Gauss/Mass/Basic.lean: rhoSet_dual_le_of_basis | Translated [XLIX](gaussian-envelopes-translation.md); exact skew row Example; analytic dependencies explicit |
| A.6(b), A.7 (249–250): proper subspace mass | A.2(a); A.5; rank-one metric deformation | proof/QL/Lattice/Smoothing/Subspace.lean: latticeLaw_subspace_le, latticeGaussian_subspace_le_of_dual; proof/QL/Gauss/Form/Hyperplane.lean: formLaw_subspace_le, formLaw_subspace_le_of_dual; proof/QL/P01/Part1/Tools/Masses.lean: proper_space, subspace | Translated [L](gaussian-subspace-translation.md); rational mass and exact dual Gram Example; Local Lean finite majorant |

The numbered Gaussian-mass lemma block of Appendix A.2 (A.2–A.7, including Remark A.3) has written coverage above. This does not cover Appendix A.3 or amount to a full local analytic formalization.

## Whole-paper coverage map

Sections 1–8 are Part 1, 9–13 Part 2, 14–25 Part 3, 26–30 Part 4, and 31–42 Part 5. For every pending section, the upstream numbered-item index is the theorem/declaration inventory; this map records scope, not proof coverage. Future sessions should add proof-level rows with source, dependencies, and verification state before counting a section as covered. The table enumerates the upstream index's numbered theorem, lemma, proposition, corollary and definition entries (T/L/P/C/D). Unnumbered claims, equations, remarks and algorithms are not included in this column.

| Section | Printed start | Indexed proof and definition items | Status |
| --- | ---: | --- | --- |
| §1 | 14 | T 1.1, D 1.2, D 1.3, T 1.4, C 1.5 | Definitions 1.2 and 1.3 concordances above; other items not translated |
| §2 | 22 | P 2.1, D 2.2, P 2.3, D 2.4, L 2.5 | Pending |
| §3 | 25 | D 3.1, D 3.2, L 3.3, D 3.4, T 3.5, P 3.8 | Pending |
| §4 | 28 | D 4.1, L 4.2, P 4.4, C 4.6, D 4.7, L 4.8, L 4.9, T 4.11 | Pending |
| §5 | 32 | L 5.1, T 5.2, C 5.3 | Pending |
| §6 | 34 | L 6.1, P 6.3 | Pending |
| §7 | 36 | L 7.1, L 7.2, P 7.3, P 7.4, P 7.5 | Pending |
| §8 | 39 | See upstream index | Pending |
| §9 | 41 | T 9.1, D 9.3, D 9.5, L 9.6, D 9.7, D 9.8, C 9.9, D 9.10, C 9.11 | Definition 9.3 and Convention 9.4 structural concordances above; other items not translated |
| §10 | 53 | T 10.1, D 10.3, D 10.4, L 10.5, L 10.6, T 10.7, C 10.8, D 10.9, L 10.10, L 10.11, D 10.12, L 10.13 | Written translation and concordance above; not a full local formalization |
| §11 | 60 | D 11.1, C 11.2, D 11.3, C 11.4, L 11.5, L 11.6, D 11.7, P 11.8, D 11.9, L 11.10, P 11.11, L 11.12, T 11.14, C 11.15, C 11.17 | 11.1–11.6 translated above; operational decoding not being implemented; other mathematical coverage pending |
| §12 | 69 | D 12.1, C 12.2, L 12.4, D 12.5, L 12.6, P 12.7, D 12.8, L 12.9, C 12.10, L 12.13 | Pending |
| §13 | 80 | L 13.1, C 13.2, D 13.4, P 13.5, C 13.6, D 13.7, C 13.8 | Pending |
| §14 | 91 | T 14.1 | Pending |
| §15 | 96 | D 15.1, L 15.2, L 15.3, D 15.4, L 15.5, D 15.6, L 15.7, D 15.8, L 15.9, D 15.10, L 15.11, T 15.12, D 15.13, C 15.14 | Pending |
| §16 | 101 | D 16.1, L 16.2, D 16.3, L 16.4, D 16.5, P 16.6, L 16.7, L 16.8, L 16.9 | Pending |
| §17 | 106 | D 17.1, L 17.2, L 17.4, D 17.5, D 17.7, P 17.9, D 17.11, P 17.14, T 17.16 | Pending |
| §18 | 113 | See upstream index | Pending |
| §19 | 116 | L 19.1, L 19.2, P 19.3, D 19.4, L 19.5, C 19.6, P 19.7 | Pending |
| §20 | 120 | D 20.1, D 20.4, D 20.5, P 20.6, D 20.7, D 20.9, L 20.10, D 20.11, L 20.12, L 20.13, D 20.14, L 20.15, T 20.16 | Pending |
| §21 | 128 | D 21.1, T 21.2, D 21.3, L 21.4, L 21.6, P 21.7, L 21.8, L 21.9, D 21.10, L 21.11, P 21.13, P 21.14 | Pending |
| §22 | 137 | L 22.1, D 22.2, T 22.4, D 22.5, P 22.6, D 22.7, P 22.8, L 22.9, P 22.11, L 22.12, L 22.13, L 22.14, L 22.15, L 22.17, L 22.18, P 22.19 | Pending |
| §23 | 148 | L 23.1, L 23.2, L 23.3, P 23.5, L 23.6 | Pending |
| §24 | 154 | P 24.1, D 24.2, L 24.3, P 24.4, T 24.5, C 24.8, C 24.9 | Pending |
| §25 | 159 | T 25.1, P 25.4, L 25.5, C 25.6, D 25.7, D 25.8, L 25.9, D 25.10, L 25.11, D 25.12, P 25.14, P 25.15, C 25.17 | Pending |
| §26 | 171 | T 26.1, D 26.2, T 26.3 | Pending |
| §27 | 176 | P 27.1, C 27.2 | Pending |
| §28 | 178 | L 28.1, L 28.2, P 28.4 | Pending |
| §29 | 181 | D 29.1, L 29.2, D 29.3, L 29.4, D 29.6, L 29.7, L 29.8, D 29.9, L 29.10, L 29.11 | Pending |
| §30 | 185 | P 30.1, L 30.2, P 30.4, P 30.5, P 30.6 | Pending |
| §31 | 192 | T 31.1, T 31.2, D 31.3, T 31.4, T 31.5, D 31.6, T 31.7 | Pending |
| §32 | 201 | D 32.1, L 32.2, D 32.3, L 32.4, L 32.5, L 32.6, D 32.7, L 32.8, P 32.9, D 32.10, L 32.11, L 32.12, D 32.13, P 32.15, T 32.16 | Pending |
| §33 | 208 | D 33.1, T 33.2, D 33.4, D 33.5, L 33.6, T 33.7 | Pending |
| §34 | 210 | D 34.1, L 34.2, T 34.3, D 34.4, L 34.5, L 34.6, L 34.7, L 34.8 | Pending |
| §35 | 214 | L 35.1, D 35.2, P 35.3, D 35.4 | Pending |
| §36 | 216 | D 36.1, L 36.2, T 36.3, C 36.5 | Pending |
| §37 | 219 | D 37.1, L 37.2, L 37.3, D 37.4, D 37.5, L 37.6, D 37.7, L 37.8, D 37.9, L 37.10, P 37.12, T 37.13, T 37.14, L 37.15 | Pending |
| §38 | 228 | P 38.1, P 38.2, T 38.3, C 38.4, T 38.5 | Pending |
| §39 | 233 | D 39.1, L 39.2, P 39.3, L 39.4, P 39.5, T 39.6, D 39.7, C 39.8 | Pending |
| §40 | 237 | D 40.1, L 40.2, T 40.3 | Pending |
| §41 | 240 | D 41.1, P 41.2, T 41.3, D 41.4, L 41.5, C 41.6 | Pending |
| §42 | 243 | P 42.1, C 42.4, D 42.5, C 42.6 | Pending |
