# Research continuation prompt

Checkpoint: 2026-12-04. The MDL experimental phase is archived at
user request. No further MDL experiment, proof translation, or preprint
publication is currently authorized by this prompt.
The user subsequently requested a library application of lazy category
metrics. See [LXXX](lazy-lattice.md) and its use in
[XXXII](degree-laws-translation.md); this does not reopen the archive.

## LXXXI research increment

[Lazy category products](symbolic-group-lattice.md) adds an explicit symbolic
namespace for generator groups, interprets upstream directed block connections
without expansion, and proves the complete bipartite Gram determinant,
primitive signed quotient determinant, and both shortest squared norms.
The real zero-sum/constant split has an integral gluing index; a separate
concavity argument reduces general connected bipartite block cuts to
singletons and whole-group unions. The general enumeration is exponential
in group count, not in expanded rank. Conventional symbolic block and
Laplacian formulations are equally strong; no description-length victory
is established. The upstream pin and archived work remain untouched.

Verification checkpoint: initial candidate fd08213a6d26bc01c07b6f6949768ce1822623c7,
[push run 47375338977](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47375338977): Lean build passed (21 jobs, including the Cartesian aggregation proof), Python dependency audits passed; Python 3.12 unit suite failed due to a keyword-only math.prod argument and a forbidden Markdown spacing command. Both issues are corrected without changing tests or pins. Independent local exact controls passed on 48 complete bipartite parameter cases and 1000 weighted cut objectives. The corrected implementation commit is
`1d2aa92a0767d5a61d1dfcb59cafd7d1057a8aa7`;
[exact-head push run 47375692247](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47375692247)
completed successfully: Python 3.10 and 3.12 each ran 400 unit tests
(including all five Markdown checks and five new symbolic-group methods),
1464 doctests across 98 documents, and 80 executable example modules.
Both pip checks, pinned-source checks and both audit commands succeeded;
no known vulnerabilities were reported for audited packages. The two
non-PyPI project packages could not be audited by the advisory service,
so the upstream source pin and existing coverage limitations remain.
Lean built 21 jobs, including the Cartesian aggregation proof (finite
integer lists, not Euclidean determinant or quotient geometry). The
million-group example reported two stored groups, one directed block,
one weighted block, two diagonal scalars, no expanded generators,
features or full Gram entries, four determinant factors and 32
explicit arithmetic operations for the two-singleton cross query.
Traced peak Python allocation was 49854 bytes (3.10) and 16770 bytes
(3.12); this is not process RSS or a universal bound. GitHub-rendered
math was unavailable for browser inspection; source checks passed.
The final documentation checkpoint requires its own exact-head run
before integration; record the final ref and post-push checks in the
integration report. No PR is authorized. The temporary branch named
research/lxxxi-symbolic-generator-groups was concurrently advanced by
another actor; it was not overwritten. The implementation is on
research/lxxxi-group-cut-factorization.

### Concurrent implementation reconciliation

A second independently implemented LXXXI candidate,
[3f28ae6490353314d1e89076e671d403176b963e](https://github.com/kummahiih/python-lattice-filtration-equations/commit/3f28ae6490353314d1e89076e671d403176b963e),
passed [exact-head CI 47376841860](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47376841860).
Main concurrently advanced to
[6b5b7589ac1fb292bd4fabf265ce9f712575d19d](https://github.com/kummahiih/python-lattice-filtration-equations/commit/6b5b7589ac1fb292bd4fabf265ce9f712575d19d),
whose single symbolic-group implementation had already passed its own
[exact-head branch CI 47376828856](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47376828856).
Both independently obtained the same complete bipartite identities and
whole-group cut theorem. Keep the integrated GroupVector/range-restriction
implementation, not a second API or chapter. Reconcile only the additional
proved integer constant-value determinant and cut-chord identities in
SymbolicGroupLattice.lean, together with their proof scope. The complementary
identities passed the independent candidate's Lean build. The new
reconciliation head requires its own Python, documentation, example,
audit and Lean verification before a lease-checked fast-forward to main.
No dependency pins, existing assertions or archived experiments change.
Use the [main push runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions/workflows/tests.yml?query=branch%3Amain)
to verify the final head rather than assuming these historical runs cover it.

## Established work

The repository contains chapters I–LXXXI, mathematical translations,
exact Python examples, graph and typed-map certificates, and scoped
Lean proofs. The original paper's canonical filtration section and
selected related structural proofs are documented in the
[source proof index](source-proof-index.md). The corpus selection and
coverage are in the [MDL manifest](mdl-corpus-manifest.md).

The completed A–E comparison experiments, original and revised proof
packets, and raw measurements are indexed in the
[MDL archive](../research/mdl/README.md). Preserve their files, immutable
freeze commits, and reproduction commands. Keep regression tests and
CI enabled; archiving experiments does not mean deleting tests.

## Interpretation

The measured category-equation presentations did not beat the matched
conventional presentations under the declared encoder. These are
preliminary measurements of particular proof packets, not proof of
minimal description length or a definitive rejection of the notation.
User review exposed duplicate definitions and deductions, missed
shortcuts, and difficulty choosing graph notation only when useful.
The optimization process has not been independently validated.
The E shortcut-only variant improves the conventional packet by a
deduction that does not require the graph interface.

## Possible next phase, only if requested

Validate the simplification procedure before evaluating the notation
again. Establish a positive control with a provable compression
opportunity and a negative control where graph notation is redundant.
Generate equivalent candidate deductions, track the obligations and
definitions each replaces, remove unused rules through dependency
analysis, and search for globally economical combinations of ordinary
and graph expressions. Account for shared rules once, references,
necessary certificates and notation overhead. Apply comparable
search effort to conventional and hybrid lanes. Verify deductive
equivalence before scoring; freeze scope and encoding first. Preserve
all negative findings. Do not treat this section as an active task.

## Repository discipline

Read live main and current CI before making changes. Preserve original
category-algebra semantics, exposed interfaces, typed-map equality,
metric/isometry and order obligations. Keep the upstream dependency pin
and security audits; do not weaken tests or introduce admitted Lean
proofs. Keep the existing Python 3.10/3.12 unit tests, doctests,
examples, dependency audit and Lean build. Work on a branch and verify
the exact head before integration. Follow AGENTS.md unless the user
explicitly directs a different integration workflow. No publication
without user approval.

## Historical provenance

The [complete previous continuation prompt](https://github.com/kummahiih/python-lattice-filtration-equations/blob/3bae676950be036fbff3e9892cf992c6ff838fef/doc/continuation-prompt.md)
is preserved at the immutable pre-archive checkpoint. All earlier
instructions and research checkpoints in that history are historical,
not active next tasks.
