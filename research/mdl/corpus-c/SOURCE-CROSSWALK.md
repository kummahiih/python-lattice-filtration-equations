# Corpus C source crosswalk, draft (unscored)

Paper and Lean are separate witnesses. The pinned upstream
revision for both is 6bb031d7ecd6f25331359cd20e5d4333f389da9b.
Entries below are location concordances, not claims that
this repository builds the upstream project or inherits its
axiom policy. Before acceptance compare hypotheses, statement
scope and dependencies against the printed source explicitly.

| Source | Pinned upstream paths relative to lattices/proof/QL/P01 |
| --- | --- |
| 20.9–20.13 | Weyl/Standard.lean for row words and pseudo-basis interface; Weyl/Pieri.lean for elementary column map; Weyl/PieriNorm.lean: pieriNorm_eq, kappa_up, pieriW_mul_transpose; Weyl/Product.lean: pathW_mul_transpose. |
| 20.14–20.16 | Weyl/Product.lean: span_pathTilde, span_pathTilde_below, Path.eq_R_iff, Path.tau, Path.homInner_R_le_W; Weyl/Decomp.lean for ordered weak condition. |
| 21.1–21.4 | Square/Chart.lean: chart_exchange, Alpha.sigma_ne_zero, Alpha.sigma_swap, chart_highest; Square/Theorem.lean: square_symmetry, exists_eq_pow_of_mem_Vsq; Square/PurityCore.lean: exists_eq_pow_wedge. |
| 21.5–21.7 | Square/Cauchy.lean: dual_cauchy, hook_content, Alpha.dimV_nu_le; Square/ChartNorm.lean: exists_chart_isometry, chart_unique, chart_dim; Square/Sigma.lean: inv_pow_le_Ndim_div, len_sigma_sq_le_bE, sigma_norms. |
| 21.8–21.9 | Square/Norms.lean: finite_orbit; Square/Filtered.lean: exists_isProj, net_spec, filtered_spaces; Square/Components.lean: isSymm_iff_ssComp. The proof of 21.9 continues to printed p. 134. |
| 25.5–25.6 | MaxSlope/Power.lean: IsWeylFil.compose, IsWeylFil.exists_of_minimal, exists_isWeylFil_pow. |
| 25.7–25.11 | MaxSlope/Flag.lean for compatible flags, MaxSlope/Weight.lean for contracts_iff_tabRep, hmWeight_vtens, IsTensor.hmWeight_eq; MaxSlope/Optimal.lean: existsUnique_optimal, WFlag.Optimal.plus_spec. |
| 25.12–25.14 | MaxSlope/Optimal.lean: mul_norm_le, not_lt, exists_isoPart_ne_zero; MaxSlope/Polar.lean: exists_bihomogeneous, IsInvariant.exists_isEquivariant, isoPart_ne_zero_of_valueAt. Record Hilbert–Mumford as a shared charged input when used as such. |
| 25.1(a,b structural), 25.4, 25.15–25.16 | MaxSlope/Lines.lean: IsTensor.definedOver, lines, deg_line_le; MaxSlope/Main.lean: exists_quot_ge, isSat_tpow, log_error_le, muMax_weyl_le, eval_deg_le_muMax_weyl, exists_isIntegralForm_of_lines, duality_forms. Record the Minkowski variant and transference estimate as separate shared mathematical inputs. |
| 25.3 rational validation | MaxSlope/Hexagonal.lean: isGreatest_deg_line, semistable, eval_polygon, eval_deg_lt. Do not retain extension-field proof as a deduction if validation is restricted to the rational example. |

Keep endpoint and sign controls explicit: ordered
integral agreement is on common later kernels, rational projection
is not globally integral, smallest support exponent zero
does not decay, and equal sorted weights do not identify
weighted flags. C's theorem-level cross-check should not
label any of these conclusions as a consequence of a
matching incidence graph alone.
