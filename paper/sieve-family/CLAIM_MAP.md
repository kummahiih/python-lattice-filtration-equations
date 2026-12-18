# What the evidence establishes

[Manuscript](sieve-family.pdf) · [Lean sources](../../lean/LatticeFiltration/Sieve/) · [Verifier](../../verify_sieve_family.py) · [Library tests](../../tests/test_sieve_family.py)

The theorem numbers refer to the 18 December 2026 preprint. The Lean
modules use the project's finite positive-integer sums. Names below are
in `Sieve.Prune` unless stated otherwise. The cutoff in `RowAt` is the
last prime value processed. The manuscript indexes stages by prime count.

| Manuscript | Evidence | Scope and remaining argument |
| --- | --- | --- |
| Sections 1–2 and Theorem 1 | [Stages](../../lean/LatticeFiltration/Sieve/Stages.lean) proves `cofactor`, `outgoing`, `sieve_at_every_stage`, `uncut`, `moment_chain` and `final_edges`. [Collision](../../lean/LatticeFiltration/Sieve/Collision.lean) proves `root_count` and `counted`. | Exact row decomposition, unchanged test, endpoint degrees and finite monotonicity at integer exponents. The interpretation of the coordinate filtration, probability law, strict decrease of limiting functions and limit exchanges are written arguments. |
| Section 4, equations (6)–(8) | [Collision](../../lean/LatticeFiltration/Sieve/Collision.lean) proves `pruned_sum` and `pruned_moment`. The verifier counts the first seven prime weights over 510,510 integers. | Lean proves the finite numerator for integer powers. The paper derives the real-power series, limiting conditional distribution and large-exponent bound. |
| Theorem 2 | Section 5 uses the Euler product and Mertens' estimates. The verifier checks the table entries for the second moment. | The meromorphic finite stages, logarithmic behavior, entropy interpretation and change of scale are analytic deductions. No claim about the location of Riemann zeros. |
| Theorem 3 | [Filters](../../lean/LatticeFiltration/Sieve/Filters.lean), [Packing](../../lean/LatticeFiltration/Sieve/Packing.lean) and [Equation](../../lean/LatticeFiltration/Sieve/Equation.lean) prove `by_rank`, `by_flag`, `lower_frame`, `framed_realized`, `frame_ports`, `costs` and `optimize_frame`. | Positive expressions count binary products. The framed lower bound takes a prime above the square root through the cutoff. The existence argument uses Bertrand's postulate. The degree ordering result assumes at least 56 labels. |
| Theorem 4 | [Loads](../../lean/LatticeFiltration/Sieve/Loads.lean) proves `majorization` given an ordered pairing and an initial prime segment. [Collision](../../lean/LatticeFiltration/Sieve/Collision.lean) proves `power_sum` for sorted lists and integral exponents. | The paper supplies the sorting argument, real convexity, density-zero fallback and continuum construction. |
| Theorem 5 | `assigned_le_covered` in Loads and [Capacity](../../lean/LatticeFiltration/Sieve/Capacity.lean) with `hall_rows` and `block_slack`. The independent check compares 84 feasible quota vectors with all 1,728 candidates. | Lean checks the finite coverage bound, slot reduction and scaled slack inequality. The classical marriage theorem, residue counts, block construction and diagonal subsequence are used in prose. |
| Theorem 6 | `cap_moment`, `low_certificate`, `high_certificate` in Collision. The verifier recomputes both positive-excess sign patterns and strictly separates their distance intervals. | Lean assumes the prefix, numerator and size hypotheses. Section 9 applies these to the two events, including the transfer feasibility and optimum in the stated class. |
| Theorem 7 | The verifier encloses the root by bisection and bounds the tail of the prime sum. | The limiting lower bound, attainment and convergence of optimizers are written proofs. |
| Section 10, waits | [Holding](../../lean/LatticeFiltration/Sieve/Holding.lean) proves `balanced`, `snapshots` and `same_rank_step`. Collision proves `reciprocal_flow` for a common multiple of the labels. | Integer symmetric flows give the desired stationary masses after normalization. At a fixed observation time, the conditional distribution follows by taking powers of these masses and normalizing. |

The Python checks are independent of Lean. They compare finite lattice
and category calculations with direct enumeration and give numerical
evidence for the stated formulas. Their execution is not formally verified.
