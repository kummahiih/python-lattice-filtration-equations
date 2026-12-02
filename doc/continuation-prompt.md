# Continuation prompt: category-equations-first symbolic research

Checkpoint: 2026-12-02. Read this file as the current research handoff,
not as an append-only session log. Recheck live repository heads and CI
before changing anything. Continue autonomously within the scope below.

## 1. Objective and repositories

- Research: [python-lattice-filtration-equations](https://github.com/kummahiih/python-lattice-filtration-equations), main.
- Upstream: [python-category-equations](https://github.com/kummahiih/python-category-equations), master.
- The original category-equation algebra is the primary mathematical
  subject. Develop a symbolic calculus for human reasoning, discovery,
  manipulation and derivation of complex structures.
- Geometry, lattice filtration and typed maps are supporting instruments,
  not substitutes for category-equation research. Prefer new intrinsic
  algebraic insights, constructive proofs and counterexamples over
  merely encoding a result computed elsewhere.
- Use the loop: actual category expression -> structural interpretation
  -> mathematical discovery -> proposed expression -> contextual
  verification -> human-readable derivation. Optimization is secondary;
  claim efficiency only with measured, matched controls.

## 2. Current checkpoint

XXVIII was merged as [PR #48](https://github.com/kummahiih/python-lattice-filtration-equations/pull/48)
at `a0c0861560f527dbc9b574747651f99f755ac84a`.
Exact head `f9f0741a98e23cad248cdc8b147c1e2465c9c0b9` passed
[CI 46952627984](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46952627984)
and [CI 46952665842](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46952665842).
Both latter Python jobs passed 203 unit tests, 995 doctests, all
examples and dependency audits; Lean passed. The post-merge
[CI 46953346991](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46953346991)
was queued at this checkpoint; check its current conclusion.

Upstream master was `89b692af5b861c19be0add210ed5a9253811ea1e`;
the research dependency remains pinned to
`77fe468c8b05159eb74de25540d649afc9f26395`.
Do not change these pins or upstream without a demonstrated need and
review. No package release is requested.

### Mathematical state

The [continuous I–XXVIII collection](../README.md) is the authoritative
index of results, executable examples and documentation. Recent work:

- [XXII: Categorical foundations](categorical-foundations.md),
  [XXIII: Idempotents](categorical-completion.md), and
  [XXIV: Passing categories](passing-categories.md) establish the
  balanced ordinary ordered monoid, typed Karoubi category, idempotent
  and hom characterizations, cospan comparison, passing/nonpassing
  ideal and partial reflection/coreflection domains.
- [XXV: Hom enrichment](hom-enrichment.md) represents each typed hom
  as a finite distributive dependency-ideal lattice. Addition and
  difference realize joins and meets; composition preserves nonempty
  joins, not necessarily meets or the ordinary least arrow. Freely
  adjoining formal zero gives a quantaloid. Rees and flag quotients
  are different constructions.
- [XXVI: Residuation](residuation.md) derives the greatest compatible
  typed factor directly from output bits. Constant-output failure
  is the only obstruction to ordinary feasibility; otherwise the
  allowed bits already form a dependency ideal. Exact factors are
  characterized by output covers.
- [XXVII: Simultaneous inequalities](simultaneous-equations.md) proves
  lower-tuple feasibility, greatest-coordinate projection criterion,
  and one increasing sweep to a maximal (not necessarily greatest)
  solution for distinct unknowns. Principal-pair conflicts and covers
  retain a PRESENT generator distinguishing ordinary from formal zero.
- [XXVIII: Exact equations](exact-equations.md) extends the Boolean
  reduction to repeated variables, fixed operands and exact products
  with fixed targets. Implications, conflicts and output covers give
  a sound and complete finite reduction; bounded search is explicitly
  marked incomplete when truncated. Upper-only positive observations
  decide feasibility by least closure; greedy extension is maximal.
  A shared exact system has five solutions, two incomparable minima
  and a greatest tuple.

For an ordinary endomorphism x=(S,T,E,p), squaring is the closure
(S,T,E union T times S,p). A typed target h is a square iff idempotent.
For h=(S,T,E,p) at object e=(J,K,G,t), the least square root has edges
(E minus T times S) union G union (K times S) union (T times J).
All roots form the interval between this arrow and h. Formal zero
has only itself as a root. The actual singleton control reports
70 queries, 570 candidates, 245 upper-feasible candidates, 70 roots,
68 targets with roots, 2 with multiple roots and 2 multiple-maxima
targets. A two-label example has 16 square roots. Lean proves square
inequality, idempotence, interval implication and repeated-product
laws, not the full Python solver correspondence.

## 3. Next mathematical task — XXIX

Investigate square closure and exact systems with variable targets.
Choose the most mathematically productive direction; do not assume
that either investigation must yield a positive theorem.

**Square closure.** Derive necessary and sufficient conditions for
square closure to commute with addition and multiplication. Identify
natural closed domains or subcategories where it is a nucleus, or
give explicit minimal counterexamples. Analyze closure of a join via
cross rectangles, and whether roots of a fixed idempotent admit a
canonical quotient or category of root choices. Respect the earlier
counterexample to a monoidal nucleus in XXIV.

**Variable-target equations.** Extend the finite signed generator
formula to a*b=c with typed unknown targets, including repeated
variables and shared equations. Derive equality of output bits in
both directions, not only upper constraints. Investigate propagation
of prerequisites, conflicts, support choices and contradictions.
Preserve PRESENT/formal zero, distinguish greatest, maximal, minimal
and least-expression-cost solutions, and state search limits.

For the selected direction, give a human-readable proof or obstruction,
actual upstream term examples, independent exhaustive small-frame
controls (empty, singleton, selected two-label), regression tests,
executable Markdown, and typed Lean laws where feasible. Prove the
scope of any claimed equivalence. Do not claim general polynomial
complexity, optimality or speedup without proof or measurements.

## 4. Invariants and acceptance

- Preserve original C, I, O, +, *, - semantics, literal dispatch,
  connector identity, both exposed interfaces and edge sets.
  Graph equality alone is not always a congruence: use contextual
  equality where appropriate. Keep graph equality, typed linear-map
  equality and geometric isometry separate. Never identify original
  graph + with linear sum, * with matrix composition, literal I/O
  with typed identity/zero, or formal zero with ordinary C().
- Respect typing and the balanced finite-frame assumptions. In
  `f.then(g)`, f is executed first; for typed linear maps the
  matrix product is GF. Completion of missing observations is
  not an equality rewrite. Unknown observations are not absent bits.
- Preserve all previous proofs, tests, security pins and toolchain.
  Prefer changes in the research repo; upstream changes require a
  demonstrated generic deficiency. No new dependencies without review.
  See [dependency assessment](vulnerability-assessment.md).
- Start from actual category terms; independently check predictions,
  equality/reconstruction and both boundaries. Explain structural
  alternatives and negative controls. Distinguish finite evidence
  from theorem, incomplete search from impossibility, and minimality
  from optimal syntax cost. Failed geometric search is not proof of
  semistability. Joint Gram search and standalone lattice
  classification remain deferred until a specific equation needs them.
- Use existing code and exact arithmetic; avoid unnecessary
  duplication. Add one continuous numbered README entry only for
  genuinely new mathematics, with executable documentation, runnable
  example module, regression and CI integration. Lean proofs must
  state assumptions explicitly, use the pinned toolchain and avoid
  sorry; distinguish formal theorems from Python correspondence.
- Run the available local checks and record limitations honestly.
  Research checks: `python -m pip install .`,
  `python -m unittest discover -s tests -v`,
  `python -m doctest -v doc/*.md`, runnable examples, and `lake build`.
  Upstream checks if changed: `python -m unittest -v test_regressions`
  and `python tests.py`.
- Open a PR and verify Python 3.10, Python 3.12 and Lean CI on the
  exact PR head before merging; do not merge on stale successful
  runs or ignore failed checks. Check default-branch CI after merge.
  When local tools are unavailable, rely on actual CI logs rather
  than reporting unrun tests as successful.
- At the end, replace the current checkpoint and next-task sections
  with the verified outcome and remaining question. Keep this prompt
  concise; detailed derivations belong in their chapters, and old
  session logs belong in Git history. Do not append another copy
  of the complete prior checkpoint.

## 5. Historical references

Earlier geometric and symbolic tools remain available through
[the README collection](../README.md),
[research design](structure-aware-symbolic-solver.md),
[equality saturation](equality-saturation.md),
[certified transformation](certified-transformation.md),
and [Lean scope](../lean/README.md).
The [full pre-cleanup continuation history](https://github.com/kummahiih/python-lattice-filtration-equations/blob/a0c0861560f527dbc9b574747651f99f755ac84a/doc/continuation-prompt.md)
is preserved at an immutable commit, including older experiments,
CI counts, failures, repairs and deferred questions. Consult it
only when historical detail is needed.
