# Research continuation prompt

Checkpoint: 2026-12-04. The MDL experimental phase is archived at
user request. No further MDL experiment, proof translation, or preprint
publication is currently authorized by this prompt.
The user subsequently requested a library application of lazy category
metrics. See [LXXX](lazy-lattice.md) and its use in
[XXXII](degree-laws-translation.md); this does not reopen the archive.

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

## LXXXI checkpoint (temporary branch)

[Symbolic generator groups](symbolic-lattice.md) extend the pair-feature
interpretation without expanding generators or pairs. Uniform complete
bipartite blow-ups admit factored Gram/quotient determinants and exact
shortest squared norms, including singleton groups. Constant-value operators
give general block determinants; the integral decomposition has a product
of group sizes as its index. Directed edge union remains upstream semantics.
For connected bipartite blow-ups, separate concavity of cut energy
reduces the exact shortest norms to singleton and whole-group cuts,
with bounded exponential enumeration in the number of groups.
No universal compression advantage, general fast cut solver, or general reduction
algorithm is claimed. Partial overlaps require disjoint partitioning.
The verification status is pending exact-head CI; do not integrate before
Python 3.10/3.12, docs, examples, audits and Lean checks all succeed.
