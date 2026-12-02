# Continuation prompt: translate the Anthropic proof into category equations

Checkpoint: 2026-12-02. This is the active research plan for
python-lattice-filtration-equations. The user has explicitly redirected
**all remaining research in this repository to the translation of
Anthropic's paper**. This supersedes every earlier proposed next task.

## Mission

Develop a continuous, source-grounded translation of the mathematical
proofs in *Galactic quasi-polynomial quantum algorithms for integral
and module lattices* into the original category-equation notation.
The long-term target is the whole paper's proof structure, not merely
Theorem 10.1 or a few favorable examples. Work incrementally, theorem
by theorem and dependency by dependency. Concentrate on mathematical
understanding and proof explanation, not implementation of a
cryptographic attack or the paper's quantum algorithm.

The question is whether category equations can make difficult
mathematical arguments easier to discover, derive, communicate and
verify. A correct translation is useful even if no simplification
emerges; report that result honestly. Seek substantial symbolic
calculations, recurring deduction patterns, elimination of cases,
and connections between distant proofs. Do not select only examples
that make the notation look good.

Do not resume the old standalone research agenda (variable-target
equation compiler, square closure, other categorical completions,
general lattice discovery or performance optimization). Chapters
I–XXX and their tooling remain available as supporting infrastructure.
Extend or repair that infrastructure only when an actual proof
translation requires it, and explain which proof obligation motivates
the change. Keep earlier working results, tests and documentation.

## Starting point and verified checkpoint

- Repository: https://github.com/kummahiih/python-lattice-filtration-equations
- Original category algebra: https://github.com/kummahiih/python-category-equations
- Paper and formalization: https://github.com/anthropics/formal-math/tree/main/lattices
- [Chapter XXX: canonical-filtration proof translation](slope-proof-translation.md)
- Python: src/lattice_filtration_equations/slope_proof.py
- Lean: lean/SlopeProof.lean
- Tests: tests/test_slope_proof.py

PR [#51](https://github.com/kummahiih/python-lattice-filtration-equations/pull/51)
merged at a395de5aca9344675c88785265358e4660bd8eaf after exact head
2a144feba034a5a04ed1ecb573d1217d66fb56aa passed
[push CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46969273680)
and [PR CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46969284624).
Both Python versions passed 213 unit tests, 1027 doctests, examples
and audits; Lean passed. The post-merge
[workflow 46969761208](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46969761208)
reported success. Recheck live main and current workflows each session.

XXX reconstructs the canonical-filtration theorem using a score
H_t(A)=degree(A)-t*rank(A), supermodular degree, maximal-rank optimizers,
high/low order cuts, and the graph rectangle residual. Exact finite
powerset examples check 72 admissible two-axis degree tables; an
independent model checked 612 threshold cases. A graph residual
recovers an upper cone, not necessarily the numerical low family.
Optional factors compress a transitive inclusion chain syntactically,
not its materialized edge count. These are useful distinctions, not
evidence of a speedup or a better proof of all lattice geometry.

The existing Lean results are conditional integer/order/graph
lemmas, not the full original real/module-lattice theorem. The
source mapping to Lemma 10.6, Theorem 10.7, Corollary 10.8,
Lemma 10.10 and Theorem 10.1 follows the earlier reading; the PDF
could not be retrieved again during XXX. The mapping and hypotheses
need a fresh audit against the actual paper and original Lean proofs.

## Next increment (XXXI): source audit and translation roadmap

1. Retrieve the actual paper and original Lean project. Record exact
   paper version/date, source URL and original repository commit.
   Read definitions, numbered results, full proof bodies, and relevant
   dependencies, not just abstracts or theorem titles. If a source
   cannot be accessed, mark it blocked; never invent theorem statements,
   declaration names, page numbers or citations.
2. Build a durable proof-translation index in doc/ with the paper's
   section and theorem numbers, dependency links, exact Lean paths
   and declaration names where verified, translation locations, and
   progress status. Distinguish source-read, translated, executable
   finite example, conditional Lean result, full formal result and
   pending/blocked. Track the whole paper so gaps cannot be hidden.
3. Audit XXX step by step: the exact definitions and sign convention,
   vanishing argument, threshold characterization, degree inequality,
   chain and quotient arguments, polygon, duality and module claims.
   Check source attribution and logic, especially which results are
   upstream premises and which are our alternative proof. Correct
   any discrepancies, omissions or circular dependencies. Do not
   silently upgrade a conditional Lean theorem to the full theorem.
4. Choose the next complete proof or coherent dependency block
   from the verified source roadmap. Translate it in full, including
   the difficult steps and not merely its diagram. Prefer a block
   whose repeated operations might admit a meaningful algebraic
   calculation. If XXX depends on an untranslated lemma, prioritize
   that dependency. Record why the next block was chosen.
5. Keep expanding the roadmap across the paper in subsequent sessions.
   Do not stop because one example is small or a translation yields
   a negative result. Do not claim whole-paper completion until every
   relevant proof is accounted for, with any unsupported parts explicit.

## Method for each proof

Present the original mathematical statement and hypotheses in your
own words with precise source references. Then give the category
equations and a complete readable derivation, followed by a
step-by-step correspondence to the source proof. Label alternative
arguments separately from faithful translations. Preserve the exact
meaning of the paper's mathematical objects.

Use the real C, I, O, +, *, - operators wherever meaningful. A category
equation should do calculational work where possible. Do not rename
arbitrary mathematical assertions as C labels and claim that the
graph notation proves them. Identify which obligations are graph
equivalence, typed-map equality, metric/isometry, order/score
arithmetic, or an external theorem. Retain all exposed interfaces
and connector/literal dispatch for contextual equality. Distinguish
ordinary C(), literal O, typed zero maps and the adjoined formal zero.
No unrestricted associativity or unproved algebraic law.

For each proof block, include a small understandable worked example
before general formalism, exact arithmetic or symbolic checks where
appropriate, a negative control where the proposed deduction fails,
and a comparison against the ordinary mathematical proof. Explain
what is actually easier, what has not changed, and what becomes
harder. Record missing prerequisites; never disguise them as solved.
Explore competing equivalent formulations and choose on clarity and
mathematical substance, not merely expression length.

Keep human-readable Markdown with runnable doctests, example modules,
regression tests, and Lean statements with proofs and explicit
hypotheses. Extend the existing Lean model where it can genuinely
establish a step; document the boundary to the source's full metric
formalization. No sorry/admitted proofs. Do not import extra axioms
or change toolchain/dependency/security pins merely to make a proof
pass. Reuse typed maps, exact Gram/quotient checks, category residuals
and prior infrastructure only as needed for the translation.

## Repository and verification discipline

Maintain the continuous numbered README research collection (I–XXX
and subsequent translation increments), plus the dedicated source
proof index. Each increment should have a concrete readable chapter,
runnable examples, tests and an accurate Lean scope entry. Preserve
prior material and keep the original algebra dependency pinned to
77fe468c8b05159eb74de25540d649afc9f26395 unless a separately justified
and reviewed change is necessary. Work on a branch; verify exact-head
Python 3.10, Python 3.12, doctests, examples, dependency audits and
Lean. Merge only after all required exact-head checks pass. Record
actual CI links, counts, failures and limitations; check post-merge CI.
Update this active prompt and source roadmap after every increment.

The intended eventual Zenodo preprint should be a simple, concrete
account of what the complete translation reveals, supported by
executable examples and exact proofs. Do not publish without user
approval and authorship/licensing review. Avoid unsupported novelty,
efficiency, cryptographic or pedagogical claims. The translation
itself and its mathematical lessons are the research deliverable.

## Historical checkpoint (reference only)

The complete earlier continuation history, including the deferred
standalone research agenda and verification records for I–XXX, is
preserved in Git at
[the pre-redirection prompt](https://github.com/kummahiih/python-lattice-filtration-equations/blob/a395de5aca9344675c88785265358e4660bd8eaf/doc/continuation-prompt.md).
It is historical reference, **not an active task list**. If it
conflicts with this prompt, this prompt takes precedence.
