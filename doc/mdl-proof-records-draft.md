# Corpus A proof records and review gates (working draft)

The [corpus manifest](mdl-corpus-manifest.md) fixes the targets and
the linked audits inventory the obligations. This draft specifies
how to prepare proof streams before any scorer exists. It is not
a freeze, an equivalence certificate or a corpus measurement.

## The record boundary

Prepare four independently readable, ordered proof streams with
stable target IDs. Each record has a kind (import, definition,
notation, rule, statement, lemma, proof, certificate), an ID, an
ordered list of dependencies, and a nonempty body. Encode the
logical metadata as tokens, including the target list. A dependency
must be declared earlier in that stream. Its body or import
hypotheses must be readable by the reviewer; a reference to a
lattice theorem does not prove it without matching the hypotheses.
Lane-specific rules, automation and certificates are charged.
Preserve the printed deduction order in the original lane;
make provenance and editorial transcription notes accessible
as metadata, and exclude pedagogical examples from every lane
unless used to discharge an obligation.

Use the same lexical convention for all lanes: Unicode NFC, ASCII
layout discarded outside quoted strings, runs of letters and marks
with following digits, independent runs of decimal digits, and a
backslash plus ASCII letters as a command token. The proposed ASCII
compound operators are matched longest-first; other signs and punctuation
are individual Unicode scalars. Double-quoted
spans have explicit delimiters and escape rules and preserve internal
spacing. No variable renaming, semantic synonym substitution, or
moving proof text into free metadata. Lock the Unicode database
version for any real run. Do not equate normalization with changing
strictness, names, dependency structure or mathematical types.

The candidate reader rejects duplicate or forward dependencies,
unsupported record kinds, undeclared targets, missing target
statement records, unsupported invisible controls and ambiguous
strings. It does not interpret mathematical text and cannot check
that a proof uses precisely its listed assumptions or that every
statement follows. Review those connections before freezing or
scoring. Its tests use only synthetic text.

## Two review passes

1. **Before scoring:** Calibrate the three edited streams with the
   same opportunity to simplify and abstract. Check the original
   transcription against the pinned source. For each stable target,
   review all four proofs with no length results available, checking
   equivalent hypotheses and conclusions, declared dependencies, and
   the actual deduction. Record reviewed commit, clause and evidence.
   Especially check strict slope cutoffs, quotient norms, proper
   saturation, proof of attainment, and the move from polygon point
   to unique lattice term. Re-run the exact negative controls. Label
   the locally verified Lean hypotheses and conclusions separately,
   and record whether a review is independent or a second self-check.
2. **After scoring:** From a clean checkout reproduce normalized
   proof streams, decoding, exact bit counts and the cost ledger. Audit
   common background equality and charges for extra notation, rules
   and certificates. Recheck that diagrams or Lean size comparisons
   cover like-for-like obligations. Compare the write-up against the
   actual outcomes: pure category win, hybrid-only win, tie, loss, or
   inconclusive because equivalence was not established. Any substantive
   correction produces a new version and reruns the affected lanes.

The [draft score gate](mdl-score-gate-draft.md) provides separate draft
assembly and synthetic-only measurement tests. It does not create
an accepted freeze for the working proofs.

Do not expose real-lane bit counts until the data, code and equivalence
review are frozen. Do not wait for B or C to conduct the A pilot.
