# Corpus D pre-score proof review

This self-review covers **every target in the previously registered
scope**, with no encoding or score used to select a proof. A and B on
this page are factor and family labels, not the earlier MDL corpora.
Both packets receive the same parametric declaration once and neither
receives a dense matrix or the resulting partition as a premise.

| Target | Proof check |
| --- | --- |
| d01-entry | Disjoint restricted supports suffice for a zero off-diagonal; a nonempty support intersection does not suffice for nonzero. Positive regularizer acts only on the diagonal. |
| d02-block | The two private rows share a unit feature; across copies labels are disjoint. Both proofs derive the same local diagonal and cross value without requesting any other copy. |
| d03-bridge | The added feature is new, so there is no cancellation or collision with a private feature. It changes two diagonals and one unordered off-diagonal. Each base pair is still internally linked; only blocks zero and one join. This is finest in the supplied basis, not a basis-independent classification. |
| d04-signed | Both row norms use the square of the sign. Off-diagonal products are 1 and t on identical support. All singleton coordinates are valid at negative sign, and the original pairs survive at positive sign. |
| d05-quotient | Coordinate span is saturated, the pivot is positive, and orthogonal projection produces the subtraction with a minus sign. The bridge's eliminated row meets both query rows. The other families supply the actual row weights before shrinking the scope. |
| d06-query | The surviving rows have zero original cross entry even in the bridge family. Eliminating the touched row induces -1/k, not zero or +1/k. The shared final formula is counted once, not repeated in each proof body. Each reference evaluator requests only the same six unordered Gram entries; the six are not required as an abstract lower bound. |

The conventional lane uses symbolic direct sums and a rank-one update.
The category lane uses weighted rectangle restriction, not dense graph
expansion followed by decomposition. The hybrid is fixed before scoring:
use only the graph bridge argument, and charge its enabling rules;
otherwise use the factored conventional proofs. Signed weights and
the geometric projection deduction are not inferred from support or
given a free pass as category notation.

The Python oracle expands the tiny explicit reference factor only in
tests and computes the quotient by independently pairing projected
vectors. Actual category rectangles are evaluated only for small
equivalence controls; the measured reference evaluator uses the
factored row interpretation, not the library's expanded operation set.
Lean verifies selected disjointness and signed/correction arithmetic;
it does not formalize the geometry or prove whole-corpus equivalence.
