# MDL comparison: revised A–C, factored D, and optimized E

The revised category presentation does not beat cleaned conventional within A–C. D and E are separate matched comparisons.

| Corpus | Source-normalized bits | Cleaned conventional bits | Category equations | Hybrid bits | Category gap vs. conventional |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 161,216 | 150,824 | 157,208 | 150,824 | +6,384 (+4.23%) |
| B | 220,432 | 196,560 | 202,792 | 196,560 | +6,232 (+3.17%) |
| C | 554,624 | 362,592 | 370,552 | 362,592 | +7,960 (+2.20%) |
| [D (separate)](../corpus-d/PILOT-RESULTS.md) | N/A | 27,928 | 32,040 | 33,008 | +4,112 (+14.72%) |
| [E (optimized pair)](../corpus-e/PILOT-RESULTS.md) | N/A | 51,088 | 54,752 | N/A | +3,664 (+7.17%) |

D is a separate factored-input workload, not an extension of C. The
source-paper lane has no counterpart in D. E is a new pair on an expanded, matched workload derived from D;
it has no separate hybrid lane. The incremental comparison below
applies only to A–C.

## Corpus D follow-up

The [shortcut-only D variant](../corpus-d/SHORTCUT-ONLY.md) keeps the same
six judgments and restores the conventional signed-cancellation proof.
It scores 32,368 bits, 328 more than the frozen graph packet and 4,440
more than factored conventional. This post-hoc measurement does not
replace the frozen row above.

## Corpus E follow-up

The [shortcut-only E variant](../corpus-e/SHORTCUT-ONLY.md) keeps all
eleven judgments and reuses the already computed quotient for the
determinant without graph notation. It scores 50,408 bits, 4,344 less
than frozen graph-from-D and 680 less than frozen optimized conventional.
This post-hoc measurement does not replace the frozen row above.

## Incremental comparison

| Extension | Conventional added bits | Category v2 added bits | Change in category gap |
| --- | ---: | ---: | ---: |
| A to B | 45,736 | 45,584 | -152 |
| B to C | 166,032 | 167,760 | +1,728 |

The A-to-B extension costs 152 fewer bits in category v2 than in
conventional, so it recovers a small amount of overhead locally.
The B-to-C extension adds 1,728 bits of category excess, leaving the
C gap 1,576 bits wider than A. The smaller percentage across A, B,
and C therefore does not show overall amortization.

The comparison uses total packet differences, including dictionary and
framing. A falling percentage is not itself a narrowing absolute gap.
The hybrid is byte-identical to the cleaned conventional lane. The
revised category rules, references and proof bodies are all charged.

## Why the revision differs

The superseded presentation described graph steps alongside
ordinary statements of the same deduction. The revised quotient proof
names the shortcut directly and uses its typed payload. The norm, vanishing and kernel arguments are still
stated. Other overrides use the same policy for supported occurrences,
products, rank-neighbor sums and ordered kernels. The setup rules
still count. This is a post-hoc correction to the presentation, not
an independent baseline search.

## Reproduction

Review commit: `fa75d33b69674c6dc3644036195babbdbf4f6abd`. Accepted freeze merge: `c1812cc2f3c15cc64827e0aad602f6c028a8e4aa`.
Two clean checkouts and separate pinned Python environments produced
byte-identical [raw JSON](results-v2.json). Both runs also checked each
ledger and payload SHA-256 using the separate byte encoder with the same
fixed lexer. Run from the exact accepted freeze commit stated above,
not the current documentation checkout. This retains the exact inputs
needed by the historical reproduction script. Use Python 3.12 with
Unicode 15.0.0 and the pinned source PDF:

    python research/mdl/category-v2/run_followup.py --paper /path/to/pinned-paper.pdf

The [review](README.md) is a mathematical self-review, not independent
review or a whole-corpus Lean equivalence check. Reported bit counts
compare these particular presentations; they do not prove an optimal
description length or measure human or machine checking effort.
