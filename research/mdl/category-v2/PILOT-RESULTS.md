# Category substitution v2: results

The revised category presentation does not beat cleaned conventional on any measured corpus.

| Corpus | Source-normalized bits | Cleaned conventional bits | Category v1 bits | Category v2 bits | Hybrid bits | v2 savings vs. v1 | v2 gap vs. conventional |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 161,216 | 150,824 | 169,184 | 157,208 | 150,824 | 11,976 | +6,384 (+4.23%) |
| B | 220,432 | 196,560 | 215,904 | 202,792 | 196,560 | 13,112 | +6,232 (+3.17%) |
| C | 554,624 | 362,592 | 386,376 | 370,552 | 362,592 | 15,824 | +7,960 (+2.20%) |

## Incremental comparison

| Extension | Conventional added bits | Category v2 added bits | Change in category gap |
| --- | ---: | ---: | ---: |
| A to B | 45,736 | 45,584 | -152 |
| B to C | 166,032 | 167,760 | +1,728 |

The A-to-B extension costs 152 fewer bits in category v2 than in
conventional, so it recovers a small amount of overhead locally.
The B-to-C extension adds 1,728 bits of category excess, leaving the
C gap 1,576 bits wider than A. The smaller percentage across A, B,
and C therefore does not show overall amortization. In C the revision
closes 15,824 of the 23,784-bit v1 gap (66.5%); 7,960 bits remain.

The comparison uses total packet differences, including dictionary and
framing. A falling percentage is not itself a narrowing absolute gap.
The hybrid and source-normalized lanes are byte-identical to their v1
counterparts. V2 changes both the category rules and the thirteen
category proof bodies, so the total savings are not attributable to
only one of those changes. The accepted v1 reports remain unchanged.

## Why the revision differs

In the v1 quotient proof, the graph recipe and the expanded composite
were both recorded. V2 names the shortcut directly and uses its
typed payload. The norm, vanishing and kernel arguments are still
stated. Other overrides use the same policy for supported occurrences,
products, rank-neighbor sums and ordered kernels. The setup rules
still count. This was a targeted presentation revision after seeing
v1, not a new independent or score-blind baseline search.

## Reproduction

Review commit: `fa75d33b69674c6dc3644036195babbdbf4f6abd`. Accepted freeze merge: `c1812cc2f3c15cc64827e0aad602f6c028a8e4aa`.
Two clean checkouts and separate pinned Python environments produced
byte-identical [raw JSON](results-v2.json). Both runs also checked each
ledger and payload SHA-256 using the separate byte encoder with the same
fixed lexer. Use the accepted freeze commit, Python 3.12 with Unicode
15.0.0, and the same pinned source PDF:

    python research/mdl/category-v2/run_followup.py --paper /path/to/pinned-paper.pdf

The [review](README.md) is a mathematical self-review, not independent
review or a whole-corpus Lean equivalence check. Reported bit counts
compare these particular presentations; they do not prove an optimal
description length or measure human or machine checking effort.
