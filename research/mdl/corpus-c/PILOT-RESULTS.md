# Corpus C pilot v1: structural Weyl, tensor and slope theory

The category-equation packet is **23,784 bits (6.56%) larger** than
the equally cleaned conventional packet: **386,376 versus 362,592
bits**. The hybrid ties conventional and has the identical encoded
payload. Under this fixed protocol, neither category nor hybrid
supports the compression hypothesis for C.

| Presentation | C total bits | C minus B bits | Difference vs. conventional C | C proof-body tokens | C all-record tokens |
| --- | ---: | ---: | ---: | ---: | ---: |
| Source-normalized Anthropic proof | 554,624 | 334,192 | +192,032 | 30,294 | 31,204 |
| Cleaned conventional | 362,592 | 166,032 | 0 | 16,568 | 17,371 |
| Cleaned category equations | 386,376 | 170,472 | +23,784 | 17,685 | 18,518 |
| Hybrid | 362,592 | 166,032 | 0 | 16,568 | 17,371 |

## Does the notation cost amortize across the corpora?

| Corpus | Source-normalized bits | Conventional bits | Category bits | Hybrid bits | Category excess |
| --- | ---: | ---: | ---: | ---: | ---: |
| [A](../corpus-a/PILOT-RESULTS.md) | 161,216 | 150,824 | 169,184 | 150,824 | +18,360 (+12.17%) |
| [B](../corpus-b/PILOT-RESULTS.md) | 220,432 | 196,560 | 215,904 | 196,560 | +19,344 (+9.84%) |
| C | 554,624 | 362,592 | 386,376 | 362,592 | +23,784 (+6.56%) |

The relative excess fell, but the absolute excess increased at
both extensions: by **984 bits** from A to B and **4,440 bits**
from B to C. C adds 170,472 bits in the category lane and
166,032 in the conventional lane, so the C extension was itself
2.67% larger. The measured reuse did not recover the initial
overhead. Marginal costs are differences of complete encodings and
include how the extension changes the dictionary and framing.

The category C excess consists of 7,520 dictionary bits,
16,192 reference bits, and 72 framing bits. There are also 1,117
more proof-body tokens. These ledger differences describe where
the encoder spent bits, not a causal decomposition into notation
and mathematical deductions.

C's category packet pays for the later-component rule and reuses
the occurrence selector; the ordinary proof still needs the
typed map, integral comparison, wedge signs and metric estimates.
The [pre-score deduction ledger](DEDUCTION-LEDGER.md) and
[review](FINAL-REVIEW.md) explain why C's hybrid extension retains
the cleaned conventional records. The category lane is shorter
than the source-normalized baseline in B and C, but that is not
the declared comparison; the cleaned conventional lane is shorter
still. The result rejects the realized compression hypothesis for
these corpora and this protocol, not every possible formalism.

## Reproduction and limits

The [scope and source crosswalk](SOURCE-CROSSWALK.md) reference the
pinned source and identify the structural obligations and exclusions.
Source-normalized means the selected proof records, not verbatim
PDF bytes. The exact B record streams are preserved as lane prefixes.
The [accepted freeze](freeze.json) merged at
`cd333a06c9747604d5be7a09b219ee1c478b2099` after the reviewed snapshot
`cda9685988f93a0de3085c152ce276fc1287a871` and before any C measurement.

Two clean checkouts with separate pinned Python environments
produced byte-identical [raw reports](results/pilot-v1.json).
A [separate encoder](verify_encoding.py) reproduced all payload
SHA-256 digests and size ledger fields using the same fixed lexer.
Compare bytes from the accepted freeze commit, not this later report
commit. With Python 3.12 and Unicode 15.0.0, install the pinned project
and use the exact source PDF and a report destination outside the checkout:

    python research/mdl/corpus-c/run_pilot.py --paper /path/to/pinned-paper.pdf > /tmp/c-pilot-v1.json
    python research/mdl/corpus-c/verify_encoding.py --paper /path/to/pinned-paper.pdf --report /tmp/c-pilot-v1.json

This was a documented mathematical self-review, not independent
refereeing or a theorem-level Lean equivalence check. The executable
negative controls and local Lean slices check selected reasoning;
a matched whole-corpus formal proof-size comparison is unavailable.
