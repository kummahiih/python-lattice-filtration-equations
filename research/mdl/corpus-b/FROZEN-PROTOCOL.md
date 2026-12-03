# Corpus B pilot protocol v1

The independently selected additions are structural 11.1–11.6 and the
abstract Proposition 11.8. The common analytic background extends A
by only the necessary unshifted Poisson deduction, the positive-rank
smoothing endpoint, first minimum bound and Hadamard comparison.
No operational construction, benchmark or proof selected in response
to measured A lengths is included.

Use the [same encoding and typography policy as the A pilot](../corpus-a/FROZEN-PROTOCOL.md):
proof-record-v2, Unicode 15.0.0, ASCII mathematical transliteration,
one first-occurrence UTF-8 token dictionary and unsigned LEB128
record framing. Original layout and nondeductive historical remarks
do not count. Keep the four accepted A proof packets unchanged as
logical prefixes of their corresponding B packets. Append common
B inputs symmetrically, then their source or rewritten proofs.
Every new proof, logical premise, imported fact and category rule
required for the result is charged. The candidate hybrid, decided
without B scores, uses the cleaned conventional records.

The primary metric is total encoded bits. In addition report B−A
bits **within each version** and compare category versus cleaned
conventional on both totals and these added costs. The difference
includes effects of the longer target register, dictionary and frame.
A lower percentage gap alone is not evidence that added category
proofs were shorter if the absolute gap does not narrow. Compare
proof-body and total record tokens as diagnostics; no whole-corpus
Lean size is available for four equivalent formalizations.

Only a strictly lower total than the equally cleaned conventional
packet supports the compression hypothesis for B in this protocol;
a lower marginal cost may separately support amortization even if
the total still loses. Preserve the A result and the C scope
regardless of outcome. Note that mathematical review remains a
self-review with scoped executable/Lean validation, not an external
referee or a complete formal proof.

A separate accepted freeze locks both A's accepted ancestor and B's
proof data and code before any B score. Run from a clean checkout of
that preregistration, with the exact source PDF supplied locally:

    python research/mdl/corpus-b/run_pilot.py --paper /path/to/pinned-paper.pdf
