# Archived MDL experiments (2026-12-04)

Status: preliminary experimental evidence. The experimental phase is
closed at the user's request. This is an archive index, not a new
experiment or a remeasurement. Files are retained in place so frozen
packet hashes, runners, links and historical reproduction procedures
remain valid. Unit tests, doctests and Lean checks stay active.

## Original research objective and closure policy

The research question is whether category equations reduce the total
description length of a mathematical theory while preserving its
deductive content. The completed experimental phase studied the
filtration-related mathematics of Anthropic's paper and two separate
factored-lattice workloads.

**Status: archived preliminary experiments, not a final verdict.**
The measured category presentations were longer than their conventional
counterparts. However, repeated user interventions identified redundant
definitions, duplicate deductions and missed shortcuts. Reproducing the
bit counts does not establish that the competing descriptions were
adequately optimized. The experiments do not establish that the notation
cannot achieve compression.

See the [experimental records below](#experimental-records) for the frozen
results, methodology, revisions, known limitations and reproduction
instructions. All proof packets, translations, executable examples,
regression tests and Lean checks remain available at their original
paths. The [source proof index](../../doc/source-proof-index.md) records
mathematical coverage; the [continuation prompt](../../doc/continuation-prompt.md)
is the current research checkpoint.

The previous experiments are closed. Do not resume translation or
run more MDL comparisons automatically. Any future comparison must
first validate a simplification procedure that can replace rather than
duplicate deductions, eliminate unused definitions, and choose graph
notation selectively under the same optimization rules for all methods.

## Experimental records

- [Corpus manifest and scope](../../doc/mdl-corpus-manifest.md)
- [A original frozen protocol](corpus-a/FROZEN-PROTOCOL.md)
- [A–C revised comparison and raw data links](category-v2/PILOT-RESULTS.md)
- [A–C revision self-review](category-v2/README.md)
- [D factored-lattice comparison](corpus-d/PILOT-RESULTS.md)
- [D shortcut-only follow-up](corpus-d/SHORTCUT-ONLY.md)
- [E matched optimized comparison](corpus-e/PILOT-RESULTS.md)
- [E operation map and optimization budget](corpus-e/OPERATION-MAP.md)
- [E shortcut-only follow-up](corpus-e/SHORTCUT-ONLY.md)
- [Full historical continuation prompt](https://github.com/kummahiih/python-lattice-filtration-equations/blob/3bae676950be036fbff3e9892cf992c6ff838fef/doc/continuation-prompt.md)
- [Pre-archive repository snapshot](https://github.com/kummahiih/python-lattice-filtration-equations/tree/3bae676950be036fbff3e9892cf992c6ff838fef)
- [Pre-archive CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47324757100)

## Recorded measurements

| Corpus | Conventional bits | Category bits | Hybrid bits |
| --- | ---: | ---: | ---: |
| A (revised) | 150,824 | 157,208 | 150,824 |
| B (revised) | 196,560 | 202,792 | 196,560 |
| C (revised) | 362,592 | 370,552 | 362,592 |
| D | 27,928 | 32,040 | 33,008 |
| E | 51,088 | 54,752 | N/A |

D and E are separate workloads, not further nested extensions of C.
D's post-hoc shortcut-only packet is 32,368 bits; E's is 50,408 bits.
The latter improvement uses a staged determinant shortcut that works
without graph notation. The historical reports retain their precise
freeze pins and reproduction instructions.

## Why these are preliminary

The user identified failures in the optimization process: introducing
graph definitions without removing superseded original definitions,
duplicating deductions, missing shortcuts and difficulty retaining
graph notation only where it actually replaces reasoning. Revisions
addressed some examples but do not establish that all opportunities
were found. The A–C hybrid was identical to conventional; E's
optimization budget was limited. Reproducible bit counts and successful
tests do not establish equivalent globally optimized descriptions or
an independent mathematical review. Do not infer a final verdict on
the usefulness of category equations from these measurements.

A future experiment would need independently validated simplification,
positive and negative controls, dependency-aware removal of redundant
definitions and a comparable global search over verified alternative
deductions. Such work is not an active task. See the
[current continuation prompt](../../doc/continuation-prompt.md).
