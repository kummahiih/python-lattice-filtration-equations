# Repository instructions for coding agents

Before changing this repository, read:

- [Research neighbors](neighbors.md) — collected primary references, how they relate to this project, and the limits of novelty claims.

- [Research continuation prompt](doc/continuation-prompt.md) — mathematical context, established results, open research problems and verification workflow. Its checkpoint is historical; inspect the current main branch and subsequent PRs before relying on counts or proposed next tasks.
- [Dependency vulnerability assessment](doc/vulnerability-assessment.md) — dependency inventory, known advisories, integrity controls, residual risks and security review procedure.
- [Parametric families](doc/parametric-families.md) and [Lean proof scope](lean/README.md) for current mathematical results and limits.

Preserve the distinction between graph equality, exact typed-map equality, geometric isometry, canonical-filtration certificates and Lean proofs. Do not remove executable documentation or weaken test assertions. Do not claim generality, proof coverage or a performance improvement without evidence.

Verify every new or updated dependency against its actual upstream metadata and advisory sources. Do not introduce untrusted symbolic parsing or execute user-provided strings. Keep the existing immutable upstream commit pin unless a reviewed change is necessary. Update the checked PyPI wheel hashes and the assessment when dependencies change; do not bypass the audit to make CI pass.

Keep the README research and worked examples for human reasoning in two
subsections: library application examples and ML-KEM paper examples.
Preserve the historical chapter numbers and append new increments to the
appropriate subsection, with links to human-readable executable documentation
and the runnable example module.

## Markdown mathematics

For math in Markdown: use `$...$` for inline and `$$...$$` for display so GitHub MathJax renders it.

This applies to README, research documentation and GitHub Wiki pages. Put display delimiters on their own unindented lines with blank lines around the display. Keep executable doctests, Python snippets and literal category-equation output as code, not math. In Markdown tables use `\lvert` and `\rvert` rather than literal vertical bars inside formulas. GitHub restricts LaTeX macros: never use `\operatorname`; use `\mathrm{...}` instead (add explicit spacing before a variable if needed). Avoid `\tag`, `\hbox` and plain-TeX font switches. For matrix rows on one source line use `\cr` rather than doubled backslashes, which Markdown can consume. Use `\lbrace` and `\rbrace` for literal set braces. When inline math overlaps Markdown syntax, use GitHub's protected inline form ``$`...`$``. See [GitHub mathematical expressions](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions) and [the documented macro restriction](https://github.com/github/markup/issues/1688). Run the Markdown compatibility test and documentation doctests; inspect the rendered GitHub view where available. Passing source checks is not proof of browser rendering.

Work on a branch and open a PR. Run the existing Python 3.10/3.12 unit tests, documentation doctests, example modules, dependency audit and Lean build. Merge only after all required checks for the exact PR head are successful. Do not publish packages unless explicitly requested.
