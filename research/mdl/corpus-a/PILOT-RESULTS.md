# Corpus A pilot v1: no compression against the cleaned baseline

For the reviewed Section 10 lattice-filtration proof packets, the
category-equation version used **169,184 bits**, versus **150,824 bits**
for the equally cleaned conventional version. That is **18,360 bits
more (+12.17%)**. Under the preregistered encoding and these four
presentations, the compression hypothesis for Corpus A is not supported.
This is a negative result for the tested comparison, not a claim that
no category-equation formulation can compress any mathematical theory.

| Presentation | Total bits | Difference vs. conventional | Proof-body tokens | All framed tokens |
| --- | ---: | ---: | ---: | ---: |
| Original Anthropic proof | 161,216 | +10,392 (+6.89%) | 7,891 | 8,299 |
| Cleaned conventional proof | 150,824 | 0 | 6,560 | 6,915 |
| Cleaned category-equation proof | 169,184 | +18,360 (+12.17%) | 7,305 | 7,680 |
| Hybrid proof | 150,824 | 0 | 6,560 | 6,915 |

The hybrid is deliberately the **same packet** as cleaned conventional
in this pilot. The pre-score review found useful routing and order
computations but no replacement for a required metric or arithmetic
deduction in these proofs. Adding graph notation just to make a
different fourth number would not be a hybrid benefit. The two
identical payload digests confirm that equality.

Of the category packet's extra 18,360 bits, 7,912 came from dictionary
payload, 10,400 from token references and 48 from framing. These are
format-level differences, not a claim that any single rule or theorem
caused the entire overhead. The comparison charges graph rules,
definitions, common mathematics and necessary proof records, not just
a short expression evaluated by an uncounted explanation.

## Reproduction and limits

The [protocol](FROZEN-PROTOCOL.md) and [review evidence](FINAL-REVIEW.md)
were fixed in reviewed snapshot `c4a9804c3237d0985bef7664196a59b43c4901fd`.
The [preregistration](freeze.json) merged at
`d18306a526bb446e08e2c464c66dc2753449600c` **before** the first
measurement. The original paper is verified by Git PDF blob
`7923d429bb02cff07f82cf4959090bba23b36d74`. The [raw results](results/pilot-v1.json)
include both counts, exact components and every payload SHA-256.
Two clean checkouts of that preregistration gave identical result JSON.
A [separate encoder](results/verify_encoding.py), using the same fixed
lexer, reproduced all payload hashes and bit-accounting components
from the second checkout.

To reproduce the raw JSON, check out that preregistration commit
specifically, install the pinned project as documented, and run:

```sh
python research/mdl/corpus-a/run_pilot.py --paper /path/to/pinned-paper.pdf
```

This is one encoding and one set of reviewed presentations. The
pre-score equivalence check is a documented mathematical self-review,
not external referee approval or a full Lean formalization. Lean and
the exact negative controls check scoped consequences. No comparable
whole-corpus Lean size is reported because four matched formal proofs
are not available. These qualifications do not change the measured
negative result.

Continue with independently selected Corpus B and C to test whether
shared rules amortize across the larger structural theory. Preserve
this snapshot and do not select new proofs or optimize a protocol
by their apparent contribution to these scores.
