# Corpus A thresholds: A04–A08 proof packet draft

These records extend the [foundations packet](../foundations/README.md)
without changing the common background or A01–A03 targets.
The conventional and category sequences append the A04–A05 and
A06–A08 records after the corresponding foundations records.
The category lane replaces the quotient-landing and descent
records with the named overrides. It reuses the typed series rule
declared before A01, rather than charging a second definition of it.
The [hybrid draft](hybrid-selection.md) keeps the conventional proofs
in this block; that choice is based on the actual deductions, not
size.

The original lane inserts the statement of 10.1 before Definitions
10.3–10.4 (after the common preamble) and appends the remaining
original files after Lemma 10.6. This preserves the source's early
statement and later proof; it does not let earlier results depend
on the unproved statement. The raw source preamble on printed
p. 53 is checked separately in the remaining polygon block. No
record substitutes the alternate upstream Lean proof for the print
proof or treats finite certificates as a full proof.

## Original transcription and license

The original records transcribe the deductive passages of
*Galactic quasi-polynomial quantum algorithms for integral and module
lattices*, Anthropic, November 2026, printed pp. 53 and 56–59
(Theorem 10.1, Theorem 10.7, Corollary 10.8 and Definition 10.9).
Use the [pinned source and license notice](../foundations/README.md#original-transcription-and-license).
Copyright 2026 Anthropic, PBC; [Apache-2.0](../foundations/APACHE-2.0.txt).
Changes: split into records, removed page layout and nondeductive
historical comments, and transcribed displayed math into editable ASCII.
These are working transcriptions that still need a clause-by-clause
check and a shared final glyph convention.

## Mathematical control points

- Finiteness applies to saturated score candidates at each rank;
  Index makes nonsaturated ones strictly worse. A score tie does
  not give a unique maximizer without the largest-term argument.
- Orthogonal projection is contracting. Typed edge completion
  does not establish a numeric norm, and surjectivity (not just
  a zero map) trivializes the target in the lower chain bound.
- The threshold interval is open on the low side, closed on the
  high side. The rightmost exposed point is used in the vertex
  proof. Equal rank of arbitrary sublattices does not give equality;
  inclusion plus saturation is needed.
- The Euclidean module argument uses an isometry and then the
  generated field to identify the terms; it does not turn every
  primitive Euclidean sublattice into a module sublattice.

The structural checks verify matched target IDs, source proof links,
and that definitions and references are in order. They do not
establish deductive equivalence. There are no MDL scores. A09–A11
must be assembled and reviewed before any evaluation of Corpus A.
