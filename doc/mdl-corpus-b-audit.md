# Corpus B prespecified structural obligations (draft)

Scope retained from the manifest, not from any Corpus A score:
Definitions 11.1, 11.3, Corollaries 11.2, 11.4, Lemmas 11.5,
11.6 (supplied-data comparison and structural threshold), and
Proposition 11.8 alone. The p. 65 proof of 11.8 is included
through (11.3), stopping before its operational applications.
No decoding, embedding or sampler construction is included.

| Source item | Obligations and minimum closure |
| --- | --- |
| B01 · 11.1, incl. (11.1) | Translate from slope parameter t=-ln lambda, lambda>0, with weak eta_det threshold and strict nd_min on the quotient. Zero conventions nd_min(0)=+infinity, eta_det(0)=0. Include rank-one semistability, monotonicity on sublattices/quotients and duality/mean sandwich. Reuse A02, A04, A08. |
| B02 · 11.2(a–c) | Contain all short vectors and semistable sublattices, det cut bound by score comparison to zero and the equivalent slope-maximizer; weak monotonicity/isometric invariance, both chain bounds under negative exponentiation. The zero-cut covolume is one, not zero. Reuse A02/A04/A05. |
| B03 · 11.3 | Analytic Gaussian mass, geometric successive minima and smoothing threshold, with exactly reciprocal width on the metric dual. Include the clause definitions only; no sampling algorithms or implementation. |
| B04 · 11.4(a–c) | Inside threshold interval alpha_i <= lambda < alpha_(i+1), minimum threshold by rank, reversed reciprocal duality, all-rank product, variational product including equality choices, Poisson bound. Both interval-wise quotient bounds and Gram–Schmidt specialization. Shortest-vector and successive-minima comparisons, and **2/3** times the last successive determinant on the left of the smoothing inequality. Printed p. 62 checked visually. |
| B05 · 11.5(a–c) | Module invariance and multiplicities divisible by ring degree; all extremizers stated. Rank-one module semistability by canonical module terms. Saturated field line versus cyclic module and Hadamard, with containment from B02. |
| B06 · 11.6(a,b) | Exact sign comparison of the normalized determinant to lambda using the supplied rational powers, at both strict ends and equality; largest canonical term satisfying the threshold. Include the mathematical bit-length declaration with its hypotheses, without building any solver or HNF procedure. |
| B07 · 11.8, (11.3) | For an abstract exact sequence of module lattices with module rank-one quotient P, F saturated and not contained in A with stated normalized bound; D=F intersect A saturated. Keep indexed image, contraction, both ranks and the j=0 factor one. Reuse A02 Additivity, Images, Index and the B Euclidean determinant convention. |

The only Poisson input used by 11.4(a) is Lemma A.2(a) at W in its
own real span, its positive terms and the zero contribution one.
Keep the exact reciprocal width and scale factor. Minkowski's first
theorem is the only shortest-vector external premise for 11.4(c).
The smoothing estimate uses W in X* with lambda=1/eta and the
last-to-first reversed reciprocal; the upper mass bound is 3/2 and
thus produces 2/3 on the other side. Do not select unrelated tails
or external decoding lemmas just because earlier chapters exist.

The [working B packets](../research/mdl/corpus-b/README.md) keep A's
accepted proofs as exact prefixes, and charge the B analytic inputs
symmetrically. In particular use Poisson and the Gaussian Fourier
transform only for the unshifted lattice identity. The positive-rank
smoothing endpoint requires a convergent Gaussian majorant and
continuity; rank zero has no least positive admissible width and is
not used in that estimate. See the [pre-score review candidate](../research/mdl/corpus-b/FINAL-REVIEW.md)
and [fixed protocol](../research/mdl/corpus-b/FROZEN-PROTOCOL.md); do not
score B before its separate accepted preregistration.
