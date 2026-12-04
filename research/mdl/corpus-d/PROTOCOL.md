# Corpus D: local deductions from factored lattices

This is a separate, non-nested workload. It is not a continuation of
the source-paper translation and is not included in C. The question is
whether a graph equation can supply local lattice facts while remaining
factored, at lower total description length than an equally factored
conventional proof. Either lane may use named blocks, a symbolic
repeat, coordinate selection, exact inner products and local Schur
complements. Neither must expand a dense matrix or restate a known
factorization in a second notation.

## Mathematical domain and declared inputs

Rows label the given integral basis; columns are named features in
an auxiliary Euclidean space. For integer factor A and rational
rho > 0, the rank-r lattice has basis Gram G = A A^T + rho I.
It has positive definite form because the diagonal regularizer
contributes rho times the squared row-coordinate norm. A partition
of these basis labels gives an orthogonal direct sum exactly when
its cross Gram entries vanish. This does not classify splittings
after arbitrary changes of integral basis. Coordinate sublattices
are saturated. Quotients here use the orthogonal-projection metric.

Use every overlapping or disjoint case in the following registered
family (n >= 2). Rows are a_i,b_i for i from 0 to n-1.

- F: one private feature x_i per block, shared by a_i and b_i at
  coefficient 1. Its repeated two-row block is the separation test.
- B: F plus a single feature z incident with b_0 and a_1, both at
  coefficient 1. It is a same-partition control changing exactly
  the two touched diagonals and their cross entry.
- S: two private features x_i,y_i per block. Row a_i is (1,1);
  row b_i is (1,t) on these features for t in {-1,1}. Both signs
  have exactly the same support. One cancels and the other couples.

The same factored declarations, labels and coefficients enter all
lanes. A *weighted* graph side cannot infer a signed inner product
from support alone. No unrelated lattice family or operational
cryptographic procedure is part of this workload.

## Complete target inventory

| Target | Required judgment |
| --- | --- |
| d01-entry | For all factors in the domain, exact local Gram query by two rows, with diagonal regularizer. Disjoint supports imply a zero cross entry; the converse is not required. |
| d02-block | For F, the named blocks split orthogonally; extract the Gram of any one block without forming the others. |
| d03-bridge | For B, identify the finest orthogonal partition of these basis rows and the exact changed Gram entries; show both the touched and untouched block behavior. |
| d04-signed | For S, prove both sign cases, show which splits follow and why identical support does not determine the answer. |
| d05-quotient | Derive the projected metric for elimination of one basis row from any positive definite block; no saturation or Schur assumption skipped. Specialize to F, B and both signs of S by eliminating b_0. |
| d06-query | Extract exactly the restriction of that quotient to a_0 and a_1 for every declared family and sign. Justify omission of all other blocks and include the bridge-induced off-diagonal term and the zero correction in the cancellation case. |

All six judgments and all four family/sign cases are mandatory in
the measured comparison. The untreated lattice, a merely provided
set of block names, and a dense reference used only in tests are
not alternative scored inputs. The block extraction and the
quotient restriction concern their specified coordinate sublattices;
nothing is asserted about canonical filtration for arbitrary lattices.

## Accounting and negative controls

The primary result is bits from the same canonical proof-record-v2
encoder as A–C. Count the complete declaration once per presentation,
shared prerequisites, presentation-specific interfaces, proofs and any
necessary certificates. The fixed query family inputs must not be
encoded as free constructor calls unless their semantics and indices
are declared in the packet. Do not count diagnostic fixture or test
oracle code as deductive evidence; results that depend on a fixture
must also carry a proof or a charged certificate. The default comparison
is factored conventional, factored category equation, and a hybrid
whose choices are fixed before scoring. The Anthropic-source column
is N/A because no such source proof is part of D. No source score
is silently replaced by a deliberately dense baseline.

Secondary diagnostics: all-record and proof-body tokens; separately,
distinct unordered scalar Gram entries actually demanded by the
reference evaluators for the same quotient request, fresh per
instance, at n = 2, 8, 32 and rho = 1. Count demanded zeros as
well as nonzeros. Compare the graph evaluator against the factored
conventional evaluator; the full upper triangle is only a scale
reference, not the conventional algorithm. Record whether the
underlying adjacency or coefficient table is materialized; the
reference harness may use a dense oracle for exact validation only.
This is a materialization diagnostic, not execution-time complexity
or a universal lower bound on either method.

Before encoding, check every target against all of its obligations.
Controls must reject the false original split with a bridge,
detect both cancellation and noncancellation on the same support,
distinguish a principal restriction from a projected quotient,
and reject a bridge quotient with the wrong off-diagonal sign.
Use exact Python examples and tests, explicit scoped Lean checks,
and a separate accepted packet freeze before scoring. Verify
two clean runs with the separate byte encoder. Report D in the
comparison chart as its own workload, with no D-minus-C marginal
comparison.
