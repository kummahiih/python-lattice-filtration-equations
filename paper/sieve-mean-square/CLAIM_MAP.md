# Evidence for Chapter CXCIII, version 3

[Published v2](https://certxiv.org/abs/certxiv:2612.00135v2) · [Review of v2](https://certxiv.org/abs/certxiv:2612.00135v2#ai-review) · [Source guide](EVIDENCE.md) · [Published v1](https://certxiv.org/abs/certxiv:2612.00135v1) · [Review of v1](https://certxiv.org/abs/certxiv:2612.00135v1#ai-review)

## What Lean checks

The [standalone project replayed for v2](https://github.com/kummahiih/Probability-root-prime-sieve/tree/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/lean) uses Lean 4.34.0. The main result `Sieve.MeanSquare.walker_reconstruction` is the finite identity in Sections 2 and 9.2. At every odd arrival of at least three, if the row length is below two to the power j, then j successive bits recover that length. Each step halves the graph cutoff with rounding down. An absent row contributes zero.

| Step | Declarations in `Sieve.MeanSquare` |
| --- | --- |
| Select the hub and reverse traversals, with no duplicates | `mem_origins`, `origins_nodup` |
| Apply the first sieve step and count both classes | `retained_iff`, `report_counts` |
| Count ordered pairs with replacement and take the integer roots | `pairs_length`, `report_root` |
| Recover the bit by subtraction and by comparing agreements with disagreements | `row_excess`, `bit_eq`, `pair_excess` |
| Read successive digits and reconstruct the length | `half_row`, `unpack_eq`, `readBits_eq`, `walker_reconstruction` |

The [v2 replay report](https://certxiv.org/objects/verifications/job-02e2a0f6b1ba/FYKODVEZEEMGTO2RGHS4YF2MG2/report.json) identifies commit `99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5`. In [`LatticeFiltration.Sieve.MeanSquare`](https://github.com/kummahiih/Probability-root-prime-sieve/blob/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/lean/LatticeFiltration/Sieve/MeanSquare.lean#L198-L213), the final proof composes [`readBits_eq`](https://certxiv.org/abs/certxiv:2612.00135v2#claim-readBits_eq) with [`unpack_eq`](https://certxiv.org/abs/certxiv:2612.00135v2#claim-unpack_eq). The report lists 16 inspected theorem names and 15 verified declarations, including these two. The [author's combined claim](https://certxiv.org/abs/certxiv:2612.00135v2#claim-walker-reconstruction) has paper-level evidence. The module is unchanged in v3. This record applies only to v2.

The paper uses independent stationary walks to convert counts into probabilities. This step and all analytic results are outside the Lean proof. Lean and Python run independently.

## Exact computations, numerical examples and written arguments

The first script is `verify_sieve_mean_square.py`. Its output is in [expected-output.txt](expected-output.txt). The second, `check_sieve_revision.py`, checks floating-point illustrations. The third, `check_autocorrelation.py`, bounds the full integral with rational intervals. The section numbers refer to the [revised manuscript](sieve-mean-square.tex).

| Manuscript claim | Evidence | Scope |
| --- | --- | --- |
| §2, table and root identity | `_graph`, `_counts`, `_check_histories` | All 992 selected rows for graph sizes 3 through 64. Construct the strict arrows and prune their targets directly. Check pair masses using original degrees and compare with row arithmetic. Removing the hub reverses the bit. At size 12, adding the proper divisor 3 at arrival 9 breaks the count. |
| §2, finite and infinite digit formulas | `_check_digits`, `_check_windows` | 310 observed doubling prefixes and 1,615 rational prefix tests. Halving uses observed bits to recover integer parts in each tested window. The infinite limit is proved by telescoping in the paper. |
| §2.1, uniqueness for k walkers | Homogeneity and polynomial identity | Written proof for each fixed positive k. The worked chapter enumerates the 27 triples when there are two retained origins and one deleted origin. The research tests enumerate up to five walkers. The Lean project covers two walkers and the finite digit reconstruction. |
| §§3.1–3.3, the two illustrated rows | `_check_worked_example` | Enumerate sizes 12 through 23. Arrival 3 changes at 15, 18 and 21. Arrival 5 changes at 15 and 20. Check the two lists of origin counts, their mixed sums and all three frequency cutoffs in the table. |
| §3.3, diagonal and mixed jump table | `jump_gram`, `_check_windows` | Compare counts from strict integer endpoints with both graph differences and reconstructed fractional jumps in 145 evaluations of 144 distinct pairs. At X = 5, the choices T = 5 and T = X coincide. These counts omit endpoint terms, drift and off-diagonal integrals. |
| §§4–4.1, uniform bound for all graph sizes and frequency cutoffs | Integration by parts, finite Fourier orthogonality and Plancherel | Written proof only. No asymptotic is inferred from sample sizes. |
| §4.1, all jumps | `_bit_jumps`, `bit_energy` | At size 12 the 15 interior jumps have 3 left and 8 right endpoint jumps. The exact limiting slope is 13/3. The second script checks three floating-point energy values including cross terms. |
| §5, transforms and the critical line | Riemann sum, paired series, analytic continuation and geometric series | Written proof only. The fractional signal also uses the known continuous scale. |
| §5.1, conditional meetings | `meeting_histogram`, `_check_histograms` | Exact label masses, cell endpoints and normalization on 62 graphs. The bound on the mismatch set, convergence of both norms and the uniform Fourier bound are written proofs. |
| §5.2, cancellation | `root_transform`, `occupied_cells` | The second script checks merged cells against direct integration, the closed form at size 12 and the five rounded values at a supplied frequency. Strict positivity of the row sum is proved in the paper. |
| §6, two numerical enclosures | `_partition`, `_formula`, `_bounds`, `jump_bounds` | Six rational dilations. Compare the rational part and all logarithm multiplicities before enclosing each logarithm. Reject the omitted cross term and the false extension from 10 to 11 at one tenth. These enclosures end at K. |
| §7, two cases of the carry identity | `_check_rescaled_tail` | 430 rational test points. The Bernoulli primitive, integer endpoint cancellation and uniform estimates are written proofs. |
| §8, sharp two-term mean square | Fourier inversion, beta integral and positive smooth bounds | Written proof only. The general smoothing lemma and its application are proved in §§8.1–8.2. |
| §9, correction to v2 | Expansion of the defining square and [Proposition 98, p. 44](https://arxiv.org/pdf/math/0306251v1#page=44) | The two derivations give $-3/4$ at positive increments. The earlier comparison in v2 used the negative branch. |
| §9.1, normalized residual | `autocorrelation`, `coefficient` in the third script | Both $A(1)$ and $A(1+d)$ include the infinite tail. Rational intervals for $d=1/10,1/100,1/1000$ check finite values. The proof of the limit and the remainder is analytic. |
| §9.2, probability tail | Pitman’s Theorem 5 | Separate comparison for the leading asymptotic. Section 8 does not depend on it. |

## Which verifier ran?

The [snapshot cited by v1](https://github.com/kummahiih/Probability-root-prime-sieve/blob/19b1a7071dc4aa542197787511c8ec9dc003402d/verify_sieve_mean_square.py) and the [journal replay of v1](https://github.com/kummahiih/Probability-root-prime-sieve/blob/836aa8ec2e570f52679bc5c7260406986146afca/verify_sieve_mean_square.py) contain byte-identical copies of the verifier. Their SHA-256 digest is `3152e5c09ee82169b8a9a4de4b3d9c3dd17c209cf4092dac3c1eecf1eb954faf`.

The extended verifier in this revision has SHA-256 digest `161f23b85f83d3c0acafd40dbee2965a01cfd427fe057fd9ae0d25c433d6a5af`. The verification archive records every included file in `SHA256SUMS`.

The manuscript makes no claim to locate unknown zeros, prove the Riemann hypothesis or improve the known zeta error term.
