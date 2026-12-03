# Corpus A score gate (draft)

The checked-in proof packets are still in mathematical review.
The assembly code reads their ordered records without tokenizing or
measuring them. It preserves the original statement/proof order,
applies explicit category overrides only to listed records, shares
common proof and background records, and retains the conventional
and hybrid packet identity recorded in the current draft. These
are framing operations, not a proof-equality algorithm.

The optional measurement entry point has no default reviewed input
and no CLI that scores the working records. It accepts a manually
approved freeze object that must identify the full target list,
protocol and Unicode version, source and review revisions, common
record order, and the digest of each of the four ordered packets.
For each target it requires a source span and an explicit reviewer
and evidence entry for every lane. The test only checks whether
evidence is declared; evaluating it is the mathematical review.
Do not create a real accepted manifest while substantive obligations
remain open.

Validation occurs before tokenization: changed digests, missing
or unresolved proofs, different common records, incomplete reviews,
or a draft status stop the process. After a successful gate, every
packet is tokenized with the same versioned reader, canonically
encoded, and checked by decoding against that token stream. The
audit splits exact bits into framing fields, dictionary payload
and token references; total is the canonical file length times
eight. Report proof-text and total record token counts separately.
A lane label is not passed to the encoder. Formal proof sizes can
only be compared where the formal claims and preconditions match.

Using the code is not an entitlement to present measurements as
results; require the [mathematical and protocol review](../research/mdl/corpus-a/PROTOCOL-DRAFT.md)
and an accepted packet version first. Pin the real scoring checkout
and immutable source before scoring, then reproduce from an
independent clean checkout. Tests for the measurement pipeline use
synthetic packets and have not run it on the corpus.
