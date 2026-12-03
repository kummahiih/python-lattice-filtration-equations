# Corpus A audit: A01–A03 foundation obligations

Pinned Paper 1, printed pp. 54–56. This is the first audit pass,
not an assertion that the four lanes are equivalent. The proof
index records original Lean paths and existing executable slices.
No length was measured.

| Obligation | Paper argument to retain | Audit and simplification checkpoint |
| --- | --- | --- |
| 10.3(a–d); (10.1) | Real versus complex places; complex linearity convention; weighted archimedean mean with complex weight two; saturated intersection, quotient orthogonal complement, induced dual/tensor/exterior metrics and operator norm; fractional-ideal bound on the weighted log | XLIII already proves (10.1) using the principal ideal index and norm product; retain it for A09. Equality in the bound holds exactly when the principal ideal equals I. State complex linearity in the first variable consistently across lanes. Distinguish metric dual coordinates from the algebraic dual and do not infer projected quotient membership from graph support. |
| 10.4; (10.2) | Rank-one degree, top determinant, degree zero on the zero lattice, slope only at nonzero rank, fixed-rank maxima, both extrema and semistability; degree independence of determinant generator, invariance under field extension, the standard-metric free lattice of degree zero, and Euclidean specialization | XLIII derives the formula and checks invariance: under extension, log ideal norms and field degree both scale by the extension degree, and sums of local weights above each old place scale by the same factor. Record the zero-lattice extrema conventions separately. Record that existence of extrema depends on 10.5, not a free premise of the definition. |
| 10.5 Additivity | Saturated quotient projective; compatible pseudo-basis and Gram determinant factorization with orthogonal projections | XXXII. Organize a reusable adapted pseudo-basis lemma once for Additivity and Duality. A split of modules is not an orthogonal splitting; compare the induced metric Schur complement. |
| 10.5 Index | Same determinant vector and metric, change only its full-rank fractional ideal; index equals ratio of absolute norms | XXXII. Explicitly retain the strict improvement of degree under proper saturation. Use the same signed log ledger across 10.5 and 10.10 without making the sign a graph law. |
| 10.5 Images | Kernel saturated from torsion-free target; quotient map to image bijects without being isometric; placewise norm cap and top-exterior inequality with the correct rank | XXXII. Keep the distinction between the induced image and its saturation. Separate the placewise norm cap from degree arithmetic. Use exact examples where nonsaturation or an expanding metric invalidates a proposed shortcut. |
| 10.5 Duality | Orthogonal annihilator with inverse metric, ideal inversion, bidual and extremum reversal | XXXIII. Share the same adapted pseudo-basis lemma. Verify the annihilator's quotient metric is identified, not merely the dimensions or the rank. Record all duality signs and rank-zero endpoints used later. |
| 10.5 Tensor products | Kronecker determinant formula and ideal multiplicities; each basis index occurs in the same number of exterior monomials | XXXIV. Count a standard determinant/compound identity in the common register if used across lanes. Test repeated indices are excluded from exterior monomials. Seek mathematically relevant factor selection, not just alternate names for binomial coefficients. |
| 10.5 Scaling | A place-wise scalar scales the top Gram determinant by its rank power | XXXIV. Reuse the normalized top-line log ledger; the one-half factor from squared norms stays visible. |
| 10.5 Finiteness and extrema | Paper cites Grayson Lemma 1.15; nonzero fixed-rank maxima follow, and extrema use Additivity and Duality. Paper's argument is not identical to the reconstructed exterior proof or upstream reduced-basis proof | XXXV. Compare common imported theorem versus full proof in separate lanes before freeze; record the exact same available background. Check the bound at a strictly lower cutoff to derive finiteness at a non-strict edge without altering the statement. Preserve the paragraph after Scaling (mean slope between extremes and both semistability criteria). |
| 10.6 | Strict inequality on the maximal slope of the target relative to the minimal slope of the source and operator norm bound forces map zero | XXXVIII. Consolidate a factor-through-nonzero-image lemma: quotient slope bounded below, image slope bounded above by its saturation, then norm shift. Use as the same deduction in 10.7(a,c) rather than repeating the chain. Retain the equality counterexample. |

First shared-deduction candidates across *both* cleaned lanes:
(1) a compatible pseudo-basis for a saturated pair and its
annihilator, (2) a single normalized determinant/ideal log ledger
with explicit place measure and inverse/quotient types,
(3) a nonzero-image comparison from 10.5 Images and Index
that supplies 10.6 and later threshold functoriality, and
(4) a strict/weak endpoint library used by the threshold and
polygon recovery blocks. Compare the category residual or typing
step only where removing it loses an actual deduction. Do not
count the statement as verified merely because a local example
satisfies it.

Next: expand these rows into agreed hypotheses/conclusions,
trace proof uses in A04–A08, disambiguate dependencies that are
called before declaration in the formal version, and make the
matching conventional/category proof rewrite. Exact paper and
translation files above are available; no score or codec output
has been generated.

## Outcome and handoff

The first audit pass matches the foundation obligations to the
source and current chapter locations. The finite-index term of the
nonzero-image estimate can be retained once and reused; see the
[paired rewrite](mdl-image-lemma-comparison.md). First-pass comparison
of the 10.7(a–d) proof shows genuine reuse: all four applications
are to a typed inclusion or composite into a quotient, with its own
norm bound and domain/codomain slope hypotheses. A04–A08 should
record those hypotheses instead of substituting an untyped graph
identity. The original theorem presents both chain bounds, not only
the upper bound.

Common-background closure, exact source-lane transcriptions, the
other two audit blocks, and complete matching proof variants are
still required. The candidate byte framing was tested only on
synthetic token streams. Do not equate any test count or draft
proof size with an MDL result.
