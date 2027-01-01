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

## Preparing a certXiv submission

Check the current [submission form](https://certxiv.org/submit) and [developer guide](https://certxiv.org/developers) before each edition. The following workflow applies to papers prepared for certXiv.

**Keep the research repository out of submissions and references.** Use the dedicated public verification repository for the proof or code URL, downloadable files and evidence. Exclude the research repository from the manuscript, BibTeX, claim links, form fields and verification archive. Check TeX comments, PDF links and ZIP contents for stray links and dependencies on the research checkout. Preserve required copyright and licence notices. Leave published editions intact.

### Manuscript and references

- Prepare matching TeX, PDF and BibTeX for the same edition. Date the first page. Compile from the submitted source and inspect the PDF (25 MB maximum, preferably under 5 MB). Supply copyable title, author details, subject, abstract, requested tier, short plain-language summary, keywords, tools and an accurate account of the author's contribution.
- Read the primary source for each result used. Check the exact edition, theorem or page, hypotheses and corrections. Match authors, title, year and DOI or versioned arXiv ID to the original record. For certXiv papers use the cited edition's BibTeX. Prefer a published paper or a versioned archival DOI for software. Never invent an identifier or substitute a nearby title.
- Supply the `.bib` separately. certXiv checks the supplied bibliography and manuscript source and misses PDF-only references. Resolve duplicate keys, missing citations and unused entries. Check the rendered bibliography and run the [citation checker](https://certxiv.org/audit). On the new submission form, importing a bibliography appends entries. Check for an earlier draft first.
- Fix nonexistent identifiers and title mismatches before submission. Retry lookup failures. Manually check and disclose unresolved entries. A failed title search alone does not block publication. A registry match alone cannot establish that the source proves a claim.

### Publication files in a child verification repository

Put each paper's submission files in the dedicated public child repository
under `publication/`. Use the child's repository name and edition as the
common download stem. For example, the first edition of
[`guarded-lattice-pruning-lean`](https://github.com/kummahiih/guarded-lattice-pruning-lean)
uses the following files.

- `guarded-lattice-pruning-lean-v1.tex`, `guarded-lattice-pruning-lean-v1.bib` and `guarded-lattice-pruning-lean-v1.pdf`
- `guarded-lattice-pruning-lean-v1-claims.json`
- `guarded-lattice-pruning-lean-v1-zenodo.zip` and `guarded-lattice-pruning-lean-v1-SHA256SUMS.txt`

Name the bibliography inside the TeX source with the same stem. Include
the definitions, assumptions, pseudocode for algorithms and arguments a
reader needs in the manuscript. Build the PDF from the downloadable
sources in a clean directory. Check the author-approved byline, date,
references, pseudocode, tables, links and page breaks.

The Zenodo ZIP should unpack into one versioned directory with the
paper, claims, proof project, replay settings, licenses and reproduction
instructions, including any supporting inputs needed for the checks.
Omit caches, credentials, nested archives and generated build directories.
Compare its contents with the released files, hash the downloads, then
build and replay both an extracted copy and a fresh public checkout.
Check the default Lean replay command as well as named declarations.
Keep the child README's download links together. Link the child project
and pinned edition from the paper index, paper guide and research chapter.
Packaging a ZIP does not authorize depositing it or publishing the paper.

### Claims in one paste

For each new edition, prepare the optional mappings in the verification repository as `publication/REPOSITORY-vN-claims.json`, replacing `REPOSITORY` with the child repository name and `N` with the edition number. Preserve earlier files and their links, including older `certxiv-vN-claims.json` names. Give the author a direct raw link pinned to the release commit. On a phone, paste the **whole JSON array** into **Your claims as JSON** and select **Fill in the claims**. For the API, use that array as `claim_mappings`.

- Validate against the [claim schema](https://certxiv.org/api/openapi.json). Use at most 64 distinct stable keys. Each object needs `key`, `statement` (up to 4096 UTF-8 bytes), `quote` and `dependencies`. Use `[]` for no prerequisites. Reject missing keys and cycles.
- Match each decoded quote exactly against the final source outside TeX comments (up to 1024 UTF-8 bytes). Escape backslashes in JSON. Set one-based `occurrence` for repeated passages.
- List `assumptions` where needed. Check `references` (support) and `background` (context) against BibTeX keys. Give the fully qualified Lean `declaration` only for the precise formal result. Leave offsets, digests and verification outcomes to certXiv. Recheck and resubmit every mapping to retain in each revision.

### Which repository to submit

Keep research notes here. For forced stages, use [the verification project](https://github.com/kummahiih/forced-lattice-stages-lean). See its [v1 claims](https://raw.githubusercontent.com/kummahiih/forced-lattice-stages-lean/19861543b5d62e126016d1eae1be91f22d27f166/publication/certxiv-v1-claims.json) for the import format. For a new edition, review each use of the v1 `main` citation. Cite a published source that supports the statement, supply a self-contained proof, or remove unsupported provenance claims. Update the surrounding text and remove obsolete links and keys.

Give certXiv the verification repository root URL. The ZIP is for archiving. Keep the public checkout under 300 MB and independent of submodules. For TCB-0, build and replay every claimed Lean module and audit its axioms. For TCB-2, have a runnable verifier recompute the reported result and fail on disagreement. All checks selected by certXiv must pass. The root `certxiv.json` configures replay and is separate from the claims array.

### Revision and publication

- Use the existing article ID for revisions. Review the current edition and feedback, summarize changes, and supply the full 40-character verification commit SHA. For the API, preview with the reviewed `base_version` and `source_commit_sha`. A linked revision needs a passing certXiv replay of that commit. Preview again if the edition changes.
- Show the author the exact draft, PDF and claim matches. Obtain explicit approval before permanent publication. Later editions retain the licence. Use secure authentication and keep private links, tokens and email codes out of chat, Git, logs and public materials.
- Report the declared tier, actual replay outcome and individually checked claims separately. A local build, source scan or queued job cannot establish certification. A new article can display TCB-3 pending replay. The declared tier caps the award.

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
