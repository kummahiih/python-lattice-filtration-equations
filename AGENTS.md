# Repository instructions for coding agents

Before changing this repository, read:

- [Research continuation prompt](doc/continuation-prompt.md) — mathematical context, established results, open research problems and verification workflow. Its checkpoint is historical; inspect the current main branch and subsequent PRs before relying on counts or proposed next tasks.
- [Dependency vulnerability assessment](doc/vulnerability-assessment.md) — dependency inventory, known advisories, integrity controls, residual risks and security review procedure.
- [Parametric families](doc/parametric-families.md) and [Lean proof scope](lean/README.md) for current mathematical results and limits.

Preserve the distinction between graph equality, exact typed-map equality, geometric isometry, canonical-filtration certificates and Lean proofs. Do not remove executable documentation or weaken test assertions. Do not claim generality, proof coverage or a performance improvement without evidence.

Verify every new or updated dependency against its actual upstream metadata and advisory sources. Do not introduce untrusted symbolic parsing or execute user-provided strings. Keep the existing immutable upstream commit pin unless a reviewed change is necessary. Update the checked PyPI wheel hashes and the assessment when dependencies change; do not bypass the audit to make CI pass.

Work on a branch and open a PR. Run the existing Python 3.10/3.12 unit tests, documentation doctests, example modules, dependency audit and Lean build. Merge only after all required checks for the exact PR head are successful. Do not publish packages unless explicitly requested.
