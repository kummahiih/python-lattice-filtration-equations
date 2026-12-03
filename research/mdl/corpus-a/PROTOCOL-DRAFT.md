# Corpus A encoding/acceptance proposal (not frozen)

Keep the math review separate from seeing data length. Commit all four
full packets, a proof obligation map, exact source revision and
normalization notes, common background and measurement rules together
before any real score is computed or displayed. The pre-score reviewer
checks the records and the rendered mathematical readings, not token
or byte counts. Record any outstanding proof obligation rather than
accepting the packet merely because it parses.

## Presentation text and syntax

1. Preserve the paper's original statement and argument order. Editorial
   source header, publication names and citation data that do not enter
   a deduction belong in provenance; existing safe normalization is by
   a fixed rule, not by whether the line costs bits. Charge named
   mathematical references and statements consistently in every packet.
2. Adopt one editable mathematical dialect used in every Math field:
   ASCII operator spellings >=, <=, !=, ->, and explicit parentheses
   surrounding compound subscripts and exponents. Transcribe the
   corresponding paper glyphs without changing strictness, precedence,
   signs, significance or argument order. Do not equate ASCII Latin
   symbols that happen to be visually similar to Greek symbols; retain
   calligraphic families distinct from ordinary member variables (e.g.
   calW versus W). Any
   mapping of notation such as mu or wedge must be one-to-one and
   documented for the domain. No alpha-renaming by optimization.
   Keep record IDs syntax separate from mathematical variable names.
3. Unicode NFC, ASCII layout outside quoted strings, same documented
   lexer before all four. The candidate treats a fixed list of
   multi-character ASCII operators as indivisible by longest match,
   with all other signs as individual scalars. The lexer consumes the
   final canonical transcription, not
   the raw PDF/layout. Use synthetic fixtures to check strict vs weak
   signs, prime/subscript retention, quoted label spacing, one-time
   headers, malformed packets, and lossless decoding. Record the
   scoring runtime Unicode database version and exact decoder commit.
4. Common and lane-specific records are charged in the same frame.
   Common bridge proofs remain logically ordered after required
   definitions. Text references to a future proof (as in 10.4 or the
   printed statement of 10.1) are not permission to assume its
   result before use. Verify acyclic deduction, not merely file order.

## Primary and diagnostics

Encode one packet per lane with one first-use ordered UTF-8 token
dictionary for that entire corpus, unsigned LEB128 lengths/references
and fixed framing. Total bits equal eight times the length in bytes
of the canonical encoded packet, including magic/version, preambles,
count fields, dictionary bytes, record headers, proof references,
definitions, rule bodies and certificates. Common definitions,
graph rules and witnesses needed to prove an assertion are not free.
Metadata not needed by a deduction, examples used only as diagnostics,
and the fixed common reader (identical for all lanes) are excluded.
A lane that adds a rule or interpreter must include its semantics and
any indispensable verification in charged records. Decode and verify the
exact normalized logical record stream before accepting a result.

Separate ledger is for diagnosis: frame/header bytes, dictionary
bytes, and ordered record references. Attribute dictionary token
cost by a predeclared rule (e.g. first-use section) and state that
alternative accounting does not change totals. Report mathematical
record-token counts with the same lexer; do not combine bit/token
metrics into a composite. Formal sizes count only spans with
matching Lean claims, scope and stated premises, and must explicitly
say which portions of the original proofs are not fully formalized.

For negative controls, compare exact weak and strict boundaries;
identical graph support with wrong map or degree; graph proof whose
helper rule is missing; and suspected theorem citation disguising
an omitted premise. Use synthetic packets during tooling development
until mathematical review, normalization and charging are frozen.

## Interpretation

Let the cleaned conventional lane be the primary baseline.
A strictly smaller score by a genuinely deductively equivalent
category packet supports the category hypothesis for this corpus.
A hybrid-only win supports selective usefulness, not the pure
category hypothesis. Tie or loss rejects the compression claim
for the tested chosen presentations and corpus; it is not an
impossibility theorem for all encodings. Identical hybrid proof
content (if no category contribution is warranted) yields the
same representation and bits; do not charge a cosmetic lane
label. If any equivalence question remains, mark the result
inconclusive rather than presenting a small partial packet as
success. Preserve results regardless of outcome and keep B/C
subject membership independent of A's results.
