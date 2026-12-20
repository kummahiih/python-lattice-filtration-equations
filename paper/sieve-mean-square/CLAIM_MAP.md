# What the replay checks

The section numbers refer to the second draft of *Moving sieve boundaries and the mean square of the Riemann zeta function*. Both analytic proofs are written out in the paper. A successful replay establishes the finite statements listed here within their stated ranges.

| Manuscript claim | Evidence | Scope |
| --- | --- | --- |
| §2, table and root identity | `_graph`, `_counts`, `_check_histories` | All 992 selected rows for graph sizes 3 through 64. Construct the strict arrows and prune their targets directly. Check pair masses using original degrees and compare with row arithmetic. Removing the hub reverses the bit. |
| §2, finite and infinite digit formulas | `_check_digits`, `_check_windows` | 310 observed doubling prefixes and 1,615 rational prefix tests. Halving uses observed bits to recover integer parts in each tested window. The infinite limit is proved by telescoping in the paper. |
| §§3.1–3.3, the two illustrated rows | `_check_worked_example` | Enumerate sizes 12 through 23. Arrival 3 changes at 15, 18 and 21. Arrival 5 changes at 15 and 20. Check the two lists of origin counts, their mixed sums and all three frequency cutoffs in the table. |
| §3.3, diagonal and mixed jump table | `jump_gram`, `_check_windows` | Compare counts from strict integer endpoints with both graph differences and reconstructed fractional jumps on 145 parameter pairs. These counts omit endpoint terms, drift and off-diagonal integrals. |
| §4, uniform bound for all graph sizes and frequency cutoffs | Integration by parts, finite Fourier orthogonality and Plancherel | Written proof only. No asymptotic is inferred from sample sizes. |
| §5, transforms and the critical line | Riemann sum, paired series, analytic continuation and geometric series | Written proof only. The fractional signal also uses the known continuous scale. |
| §6, two numerical enclosures | `_partition`, `_formula`, `_bounds`, `jump_bounds` | Six rational dilations. Compare the rational part and all logarithm multiplicities before enclosing each logarithm. Reject the omitted cross term and the false extension from 10 to 11 at one tenth. These enclosures end at K. |
| §7, two cases of the carry identity | `_check_rescaled_tail` | 430 rational test points. The Bernoulli primitive, integer endpoint cancellation and uniform estimates are written proofs. |
| §8, sharp two-term mean square | Fourier inversion, beta integral and positive smooth bounds | Written proof only. The replay does not estimate zeta values. |

## Lean scope

The namespace `Sieve.MeanSquare` contains three arithmetic results. `row_excess` identifies the difference between the two cofactor counts with the low bit. `half_row` interchanges integer division by two and by the label. `unpack_eq` proves that successive bits reconstruct a natural number below the stated power of two. There are no assumptions about a probability space or a Fourier transform in these declarations.

The graph selection rule and the identification of those counts with walker reports are mathematical arguments in §2. Lean and Python run independently. Neither checks the other. The manuscript makes no claim that the mean square locates individual zeros, proves the Riemann hypothesis, or improves the known zeta error term.
