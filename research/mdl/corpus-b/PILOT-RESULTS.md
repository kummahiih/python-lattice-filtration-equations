# Corpus B pilot v1: structural determinant extension

The category-equation packet is **larger and does not support compression** against the
equally cleaned conventional baseline. It uses **215,904 bits**
versus **196,560 bits**, a difference of **+19,344 bits (+9.84%)**.

| Presentation | Corpus B total bits | B minus A bits | Difference vs. conventional B | B proof-body tokens | B all-record tokens |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original Anthropic proof | 220,432 | 59,216 | +23,872 | 10,943 | 11,538 |
| Cleaned conventional | 196,560 | 45,736 | +0 | 8,902 | 9,390 |
| Cleaned category equations | 215,904 | 46,720 | +19,344 | 9,715 | 10,225 |
| Hybrid | 196,560 | 45,736 | +0 | 8,902 | 9,390 |

The added category proof was also longer, so the absolute gap grew. The category minus conventional difference was
+18,360 bits in Corpus A and is +19,344 bits in Corpus B; the
marginal difference is +984 bits. The relative difference
changed from +12.17% to +9.84%. The category packet is now smaller
than the original, but the equally cleaned conventional packet is the
criterion. The 984-bit added difference is about 2.15% of the
conventional addition, so relative overhead is lower while absolute
compression still does not occur. A smaller percentage
alone would not establish better marginal reuse when the common
denominator grows. Marginal costs are total-bit differences in
the fixed packet encoding; they include framing and the full
dictionary's response to the extension.

The hybrid still uses the conventional packet by the pre-score
selection and has exactly its payload digest. The category
packet reuses charged graph support and typed composition from A;
the threshold, Poisson and determinant deductions themselves
remain mathematical proof records.

## Reproduction and limits

The [Corpus B preregistration](freeze.json) merged at
\`202ab679db6506e5250adbe166319f7814db8df6\`, after the review snapshot
\`eeb4eda03fc0b871335ec006adbfabf4d5611360\` and before any B score. The source PDF
blob is unchanged from A, and each accepted A proof stream is an
exact logical prefix of its extended B stream. The [raw JSON](results/pilot-v1.json)
contains the component costs and hashes. Two clean checkouts and
a [separate encoder](results/verify_encoding.py) reproduced all
four measurements under the [fixed protocol](FROZEN-PROTOCOL.md).

For byte-identical result JSON, use the exact preregistration
checkout above, install the pinned project, and run:

    python research/mdl/corpus-b/run_pilot.py --paper /path/to/pinned-paper.pdf

This is a pre-score mathematical self-review, not an external
referee's approval. The scientific comparison is one exact coding
of the reviewed source and rewrites. A full comparable formal proof
size is unavailable for all three distinct proof presentations;
scoped Lean and exact controls are not substituted for that metric.
The selected structural scope and decoder are not changed in
response to these results. The prespecified C extension remains next.
