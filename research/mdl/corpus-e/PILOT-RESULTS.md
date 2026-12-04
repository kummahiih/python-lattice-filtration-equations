# Corpus E: matched optimized proof comparison

The graph-from-D packet is 3,664 bits longer than optimized conventional.

The two packets cover all eleven registered judgments: the six D
questions and five uses of their factored operations. Both start
from the same inputs and conclusions, and both are optimized under
the same declared budget. A–D are unchanged. E is not an
incremental E-minus-D score, since even the shared obligations can
be rewritten.

| Presentation | Total bits | Record-body tokens | Deduction tokens |
| --- | ---: | ---: | ---: |
| Optimized conventional | 51,088 | 2,008 | 987 |
| Optimized graph-from-D | 54,752 | 2,152 | 959 |

Graph minus conventional: **+3,664 (+7.17%)**. Deduction tokens count only
records of kind "proof", not the setup rules or named lemmas.
The graph interface uses 178 rule-body tokens.
These are token counts by role, not an additive allocation of
encoded bit differences.

The [operation map](OPERATION-MAP.md) traces the registered operations.
The shared locality idea is to verify the orthogonal components and
retain untouched copies. The graph presentation uses the already
computed two-stage local quotient to obtain the affected determinant.
The conventional presentation can use a rank-one update directly.
Both reuse geometric projection and determinant identities, and
neither assumes that unweighted support gives metric equality.

This is evidence about the measured packets and the fixed rewrite
budget, not a global optimum, nor a runtime or full formal proof-size
comparison. There is no source-paper or hybrid score for this pair.

## Reproduction

Review commit: `617ced1d124a240ce9c01f097ff9f7ea541fcc95`. Accepted freeze merge: `3be7d1fbe1647ca25eb0dfff184aaeb43e294965`.
Two clean pinned Python 3.12 environments agreed on the complete
[raw JSON](results.json), and a separate byte encoder verified both
payloads under the prescribed lexer. From the exact accepted merge,
install the pinned project and run:

    python research/mdl/corpus-e/run_corpus_e.py

The [review](REVIEW.md) is a documented self-review. Exact Python
controls and scoped Lean checks do not constitute independent
refereeing or formal equivalence of the full packets.
