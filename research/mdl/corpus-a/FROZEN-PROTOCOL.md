# Corpus A pilot protocol v1

The next preregistration commit locks this reviewed snapshot, the
already-selected Section 10 target inventory, and the proof packet
digests **before any measurement**. This document fixes the conventions
for that preregistration, not for unreviewed alternate packets.

## What goes into a packet

- The original retains source order and deductive prose, including
  printed labels and logical citations, with ASCII mathematical
  transliteration. The rewritten streams are allowed to simplify.
  The source snapshot, omitted historical remarks and nonessential
  example/fixture policy are in the packet documentation. The same
  required common material, including arithmetic volume and the
  introductory determinant bridge, is charged once in each lane.
- Typographic variants do not change meaning: inequalities and arrows
  use ASCII `<=`, `>=`, `!=`, `->`; `mu`, `tensor` and
  `wedge` are written explicitly; primes remain primes and compound
  subscripts use parentheses. Calligraphic families keep distinct
  names, for example `calW` versus individual `W`. No post-score
  renaming or editing is performed. Original labels in the proof text
  are retained, not used as a special cheaper code.
- Record names, kinds, dependency references, proof text, shared
  background, added rules and necessary certificates all count.
  Editorial notes, test fixtures and fixed reader/decoder code common
  to all lanes do not enter a packet. Charged category rules are
  explicit, and the hybrid policy currently chooses ordinary proof
  bodies throughout A, making its packet identical to conventional.

## Measurement

Use record protocol `proof-record-v2` and the Unicode 15.0.0 database
(the pilot runtime is CPython 3.12.16). Tokenize NFC proof text with
the same documented lexer, including atomic comparison and arrow
spellings. Use one canonical UTF-8 token dictionary per entire packet
in first-occurrence order; encode record frame lengths and references
with unsigned LEB128. The primary metric is file bytes times eight,
including dictionary bytes, framing and every reference. Verify full
lossless decoding to the same normalized token records. Report proof
body and all-record token counts as separate diagnostics. No comparable
whole-corpus Lean size is reported because the verified formal scopes
do not establish four complete equivalent formal proofs.

A category packet must strictly beat the equally cleaned conventional
packet on total bits to support compression for A. A tie or loss does
not support the compression claim under this protocol; beating only
the original is insufficient. Report the exact deltas, the identity
of the hybrid if it applies, and the limits of the self-review and
the single encoding. The B and C selection cannot change in response
to this measurement. Do not silently optimize the encoding on the
results. A changed experiment requires a new preregistration.

## Reproduce after the acceptance commit

From an otherwise clean checkout containing both the preregistration
and its reviewed ancestor, install the pinned project as documented.
Obtain the exact pinned PDF (the runner verifies its Git blob hash):

```sh
python research/mdl/corpus-a/run_pilot.py --paper /path/to/pinned-paper.pdf
```

Use a full clone or fetch sufficient history; the runner verifies that
the measured paths are unchanged from the accepted reviewed ancestor.
It refuses to run on a working draft or an uncommitted acceptance.
