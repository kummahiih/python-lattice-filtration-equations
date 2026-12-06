# Repository instructions for coding agents

Before changing this repository, read:

- [Research neighbors](neighbors.md) — collected primary references, how they relate to this project, and the limits of novelty claims.

- [Research continuation prompt](doc/continuation-prompt.md) — optional research checkpoint. Inspect the current main branch and subsequent PRs before relying on historical counts or proposed next tasks.
- [Dependency vulnerability assessment](doc/vulnerability-assessment.md) — dependency inventory, known advisories, integrity controls, residual risks and security review procedure.
- [Parametric families](doc/parametric-families.md) and [Lean proof scope](lean/README.md) for current mathematical results and limits.

Keep the lattice as the central mathematical object. Add geometric or probabilistic tools only when they serve a stated lattice-theoretic calculation, certificate or example. Do not expand into a general-purpose geometry library.

Preserve the distinction between graph equality, exact typed-map equality, geometric isometry, canonical-filtration certificates and Lean proofs. Do not remove executable documentation or weaken test assertions. Do not claim generality, proof coverage or a performance improvement without evidence.

Verify every new or updated dependency against its actual upstream metadata and advisory sources. Do not introduce untrusted symbolic parsing or execute user-provided strings. Keep the existing immutable upstream commit pin unless a reviewed change is necessary. Update the checked PyPI wheel hashes and the assessment when dependencies change; do not bypass the audit to make CI pass.

Keep the README research and worked examples for human reasoning in two
subsections: library application examples and ML-KEM paper examples.
Keep the main README short by linking to topical index pages under
`doc/examples/`. Preserve the historical chapter numbers and append
new increments to the appropriate topic index, with links to human-readable
executable documentation and the runnable example module.

Use Lean as a mathematical design tool when integrating new mathematics: prove reusable invariants and soundness conditions before finalizing the Python design. State proof assumptions and limits explicitly. Keep Python independent of Lean; no bridge, code generation or runtime dependency. Validate Python separately with exact arithmetic, independently checked certificates, reference calculations and counterexample tests. A Lean proof of a model is not a proof of Python correctness.

## Markdown mathematics

Use GitHub-compatible Markdown mathematics in README files, research documentation and GitHub Wiki pages.

- Use $...$ for ordinary inline math. When inline math overlaps Markdown syntax, use GitHub's protected inline form ``$`...`$``.
- Prefer fenced display math blocks (three backticks followed by `math`); existing $$...$$ display blocks are also supported. Put fences or display delimiters on their own unindented lines with blank lines outside the block. Do not mix the two display syntaxes.
- Never put a literal less-than sign inside a math expression: use `\lt` (and use `\gt` for greater-than signs). Raw angle brackets can interact with GitHub's HTML/Markdown processing even inside fenced math blocks, producing misleading brace errors. For example, write `\sum_{i\lt j}`, not `\sum_{i<j}`. Use `\le`, `\ge`, `\subsetneq` and other appropriate commands for the corresponding relations.
- In Markdown tables use `\lvert` and `\rvert` rather than literal vertical bars inside formulas. GitHub restricts LaTeX macros: never use `\operatorname`; use `\mathrm{...}` instead (add explicit spacing before a variable if needed). Avoid `\tag`, `\hbox` and plain-TeX font switches. For matrix rows on one source line use `\cr` rather than doubled backslashes, which Markdown can consume. Use `\lbrace` and `\rbrace` for literal set braces.
- Keep executable doctests, Python snippets and literal category-equation output as code, not math. Prefer fenced `pycon` for interactive Python examples, `python` for Python source and `bash` for shell commands. Leave a blank line after the final expected doctest output and before the closing fence so Python's doctest parser does not treat the fence as expected output. Preserve prompts, expected outputs and mathematical semantics when reformatting.

Regression example from [LXXX, Section 4](doc/lazy-lattice.md):

```math
Q(y)=\sum_{ij\in H}w_{ij}(y_i-y_j)^2+
\frac{r}{n}\sum_{i\lt j}(y_i-y_j)^2.
```

See [GitHub mathematical expressions](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions) and [the documented macro restriction](https://github.com/github/markup/issues/1688).

Before submitting Markdown changes:

1. Check all changed math expressions (including existing expressions in edited sections) for raw angle brackets, balanced braces and matching delimiters, unsupported macros and Markdown-sensitive characters. Exclude ordinary code blocks from math-only checks.
2. Run the existing Markdown compatibility test and documentation doctests, including `python -m doctest -v doc/lazy-lattice.md` when changing that chapter.
3. Inspect the actual GitHub-rendered view of the changed file or PR where available. Confirm that each changed equation renders without errors and the code examples remain readable. Changing display delimiters alone is not a fix for unsafe LaTeX tokens.
4. Passing source checks is not proof of browser rendering. If the rendered GitHub view or any required tests are unavailable, explicitly report what was not verified rather than claiming success.

Work on a branch and open a PR. Run the existing Python 3.10/3.12 unit tests, documentation doctests, example modules, dependency audit and Lean build. Merge only after all required checks for the exact PR head are successful. Do not publish packages unless explicitly requested.
