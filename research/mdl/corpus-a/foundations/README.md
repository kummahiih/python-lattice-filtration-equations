# Corpus A foundations: working proof packets

These are draft **proof records for A01–A03 only**. No packet has
been tokenized or measured. These files are not preregistered or
endorsed as deductively equivalent. Continue with A04–A11 before
estimating the length of Corpus A.

Use these ordered inputs (do not duplicate common records):

| Presentation | Record order |
| --- | --- |
| Original | common, A01 original, common bridge, A02 original, A03 original |
| Clean conventional | common, A01 clean, common bridge, A02 clean, A03 clean |
| Clean category equations | common, category rules, A01 clean with named overrides, common bridge, A02 clean with named overrides, A03 clean |
| Hybrid | conventional for this block, as explained in [the selection note](hybrid-selection.md) |

Here “common bridge” is the same proof record in all four lanes. Its
place after A01 makes its reference to (10.2) backward rather than
assuming the conversion in the common preamble. The original cites
Grayson; the matching bridge is charged as common background, not
presented as Anthropic's text. In 10.4 the printed pointer forward
to Finiteness and Additivity is a declaration of where attainment is
established, not authorization to use its result before the proof.
The statement/proof links and imported references still need review.

## Original transcription and license

The files ending in `-original.json` transcribe the deductive passages
of *Galactic quasi-polynomial quantum algorithms for integral and module
lattices*, Anthropic, November 2026, printed pp. 54–56, Definitions
10.3–10.4 and Lemmas 10.5–10.6. Source revision
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`, PDF Git blob
`7923d429bb02cff07f82cf4959090bba23b36d74`.
The [pinned PDF](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
is authoritative. Copyright 2026 Anthropic, PBC. The pinned project
[NOTICE](UPSTREAM-NOTICE) includes these papers under the
[Apache License, Version 2.0](APACHE-2.0.txt).

Changes for this transcription: split into records, remove page
numbers and layout, render mathematical typography as editable ASCII,
and omit nondeductive bibliographic remarks and the Figure 10.1
fixture. The language and order of the retained source passages are
preserved as closely as possible. The transcription still needs a
second pass against the PDF and the final shared glyph/identifier
policy. Body text, stable ID vocabulary, and presentation metadata
are distinct: this readme, provenance, license and tests are not
proof records. The other files are new candidate rewrites, not quotes.

## Where the graph earns a place

The category packet supplies two named rules, frozen support
selection and typed series completion, and references them from three
overrides. The fixed rectangle subtraction produces an actual
incidence or its residual shortcut; the arithmetic and metric
statements are still independently justified. In the exterior proof,
both coefficient-ideal and Gram products read the same incidence.
The conventional lane already shares the subset count, so it is not
penalized by requiring a duplicate argument. A support operation does
not infer a new norm inequality. For A03 the category route reuses
the proved Images and Index consequences: it does not charge a
second image-factorization proof merely to make vanishing look
different. Hybrid choices are made on deductive grounds before any
length results.

Run the structural test from the project root:

```sh
python -m unittest discover -s tests -p test_mdl_foundation_drafts.py
```

It checks target identity, declared reference ordering, explicit
source proofs, and which category records changed. It never invokes
the lexer or performs measurement, and it cannot prove that a
mathematical statement is correct or equivalent across lanes.
