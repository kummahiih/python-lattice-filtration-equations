# Continuation prompt: symbolic lattice filtration research

Checkpoint: 2026-12-02. Use this file as the prompt for the next research
session. Re-read the current repository and CI before changing anything;
the commit IDs and counts below describe the checkpoint, not a promise
about future repository state.

## Subsequent research

The historical baseline below predates the parametric implementation
and security hardening. Read the current
[parametric families](parametric-families.md),
[complete equal-family classification](equal-family-classification.md)
and [vulnerability assessment](vulnerability-assessment.md). The
weak-coupling rank-four region is now proved semistable by the
swap/rotation symmetry argument, not by unsuccessful discovery.
The [unequal-component classification](unequal-family-classification.md)
now covers all positive binary component Grams. The
[larger A2 blocks](a2-larger-blocks.md) certify supplied flags with
rank-two/four tensor quotients, including a collective rank-six family
and equal-slope extensions. Open directions include exact discovery of
adapted bases in larger component dimensions and certificates for
semistable blocks beyond these tensor families. Recheck CI and dependencies before changes.

## Objective

Continue the research in `kummahiih/python-lattice-filtration-equations`
(main), using `kummahiih/python-category-equations` (master). Inspired by
canonical lattice filtration in Anthropic's lattice research, our goal is
a classical symbolic calculus that helps humans understand, manipulate
and derive complex lattice structures. Computational optimization is a
secondary, independently tested goal. Do not equate shorter expressions
with mathematical insight or claim a speedup without measurements.
The original category-equation algebra must remain intact.

## Verified baseline

- Upstream 1.1.0, master `89b692af5b861c19be0add210ed5a9253811ea1e`;
  lattice dependency pinned to upstream PR #4 head
  `77fe468c8b05159eb74de25540d649afc9f26395`.
  [Post-merge CI](https://github.com/kummahiih/python-category-equations/actions/runs/46786816099):
  11 unit tests and 312 doctests on each Python 3.10/3.12; standalone
  upstream Lean is not configured in CI. Opt-in
  `EquationMap(I,O,C,structural=True)` / `Equal.factor_diagram`
  reconstructs simple paths and optional-middle diamonds, retaining
  the default elementary rules and documentation traces.
- Research 0.8.0, main `585b44f4fcbdc676d7a99698044fbe75b5c8aacf`
  (merged PR #13). [Post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46789986937):
  73 unit/integration tests, 439 documentation doctests, eight executable
  collections per Python version, five Lean modules built. All passed.
  No PyPI release was made in these sessions.

## Existing implementation and semantics

Read the README, source, tests and linked executable documentation:
 
- [Graph-to-lattice research design](structure-aware-symbolic-solver.md),
  [equality saturation](equality-saturation.md) and
  [certified transformation](certified-transformation.md): binary
  adjacency embedding $G=AA^T+rI$; exact rank-two difference certificates
  propose shared-neighborhood factorizations; direct intersection and
  plain search are controls. Geometry proposes, actual contextual
  equivalence checks. Bounded e-graph, not complete e-matching.
- [I: worked inclusions](worked-lattice-examples.md),
  [II: summands and quotients](advanced-lattice-examples.md),
  [III: duality](dual-lattice-examples.md),
  [IV: coupled components](coupled-lattice-examples.md),
  [V: automatic discovery](automatic-discovery.md),
  [VI: collective relations](collective-relations.md),
  [VII: typed maps](transformation-calculus.md),
  [VIII: symbolic transformations](symbolic-transformations.md).
- `filtration.py`: exact arbitrary diagonal and rank-two integer Gram
  filtration. Slope convention $\log(\mathrm{covol})/\mathrm{rank}$, increasing. Rank-r
  squared quotient covolume d gives slope $\log(d)/(2r)$.
  `coupled_examples.certify_flag` verifies a supplied unimodular basis
  and rank-one/two semistable quotient blocks with strictly increasing
  slopes using exact projected Grams. `discovery.py` and `collective.py`
  search bounded signed combinations of paired blocks or individual
  coordinates; inconclusive failure is not proof of semistability.
- `transformations.py`: named positive-rank lattices, exact integral
  coefficient-column maps, unimodular basis isometries, projected
  quotient metrics and rational orthogonal lifts, duality (transpose
  in dual bases), pointwise sums, and typed diagrams with one map per
  directed endpoint pair. DAG commutativity via dynamic programming.
- `symbolic_maps.py`, `transformation_rules.py`,
  `transformation_egraph.py`, `metric_derivation.py`,
  `symbolic_examples.py`: immutable typed MapExpr, 18 rewrite rules,
  exact typed-matrix semantic classes, bounded representative matching,
  compact/factored positive-cost extraction, checked equality witnesses,
  and diagonal/cross-term pullback derivations. Exact matrices are
  evaluated on enode insertion; not yet a parametric symbolic solver.
  Witnesses are individual checked equalities, not a linear proof.
  Inverse admissibility is conservative; L and Ldd are distinct named
  types without explicit bidual isomorphism. Direct quotient alternatives
  are supplied, not automatically invented.
- Lean: original CategoryEquations, GraphAlgebra, LatticeFiltration,
  CertifiedTransformation, TransformationAlgebra. Proved function-level
  algebra, graph boundary repair/factoring and rank-two certificate
  bridge, not full Python correspondence, general shortest-vector
  optimality or general canonical filtration.

Keep graph equality, map equality and geometric isometry separate.
Upstream C is a generator; + unions edges AND exposed ports, * creates
connections, - subtracts edges AND ports; literal I/O dispatch matters.
Graph equality alone is not always congruent (I == I+I but contexts can
differ). Use context_equal including connector, both interfaces, edges
and literal kind. Do not identify graph + with linear/lattice sum, graph
I with typed identity, graph O with zero map, or * with matrix
composition. Boundary repair uses C(S)*O + O*C(T). A graph factorization
does not prove commutativity: 2 then 3 differs from direct 5.
For map composition, f.then(g) means first f then g, hence matrix GF.
Use $f^TGf$ for pullback, not an ambiguous dual/adjoint notation.

## Historical task: parametric lattice families (implemented in IX–XII)

Build worked examples and reusable exact symbolic derivations of
conditions on coupling parameters for a whole family to have a given
canonical filtration, not just numerical samples. Start with a manageable
family, for example $G=K\otimes H$ with $`H=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$ and
$`K=\begin{pmatrix}a&b\cr b&a\end{pmatrix}`$, $a>0$, $|b|<a$. Coordinate component metric aH,
difference/sum stage metric $2(a-|b|)H$ (choose sign according to b);
projected complementary Gram is $((a+|b|)/2)H$.
Derive the exact strict slope condition for the proposed mixed
rank-two flag (for this equal-component family, $|b|>3a/5$).
At equality, the two semistable quotient slopes tie and the
whole lattice is semistable by the extension property; justify this
mathematical step rather than inferring it from a failed search.
Below that threshold, do not assert the mixed flag is canonical or
the entire lattice semistable without a separate proof.

Then explore the three-component example from VI/VIII:
$`K=\begin{pmatrix}16&-5&-11\cr -5&5&1\cr -11&1&10\end{pmatrix}`$, $G=K\otimes H$.
The mixed block $`W=\mathrm{span}_{\mathbb Z}(e_1+e_3+e_5,e_2+e_4+e_6)`$ has metric
$31H-30H=H$. Pairwise candidate search fails (54 evaluations);
collective search succeeds (18 evaluations). The certified quotient
squared covolumes are 3,48,4563/16. Introduce symbolic parameters
in the adapted block basis or the coupling coefficients and derive
positivity, semistability and strict slope inequalities. Preserve
the actual symbolic cancellation and quotient derivation. Cross-check
rational specializations, threshold equality, sign changes and
invalid parameter regions using existing exact certifiers. The
unpaired rank-three example $`G=\begin{pmatrix}12&-6&-6\cr -6&5&2\cr -6&2&4\end{pmatrix}`$
discovers $`\mathbb Z(e_1+e_2+e_3)`$ with quotient squared covolumes 1,12.
A natural further goal is larger semistable block certification.

Use a small auditable rational polynomial/expression representation
or a justified symbolic library; document dependencies, assumptions
and domain constraints. Prefer verified algebraic identities and
explicit conditions over floating-point samples. If general symbolic
inequality solving is infeasible, implement a restricted sound
certificate and state its scope. Add symbolic parameter cases to the
typed map/metric layer without confusing pointwise matrix equality
with universal symbolic identity. Lean proofs should state assumptions
explicitly, use the existing pinned toolchain, avoid sorry, and
distinguish what is proved from what Python tests establish.

## Workflow and acceptance

- Inspect both repos first; prefer extending the research repo, tune
  upstream only for demonstrated generic solver deficiencies. Preserve
  existing docs, intermediate expressions, I/O semantics and doctests.
- Every mathematical example should be executable Markdown
  documentation plus regression/unit tests, with exact metrics and
  actual category-equation expressions. Add a runnable example module,
  README links, CI execution if useful, and Lean identities where
  appropriate. Compare human forms and automatic solver outputs under
  matched budgets; record negative results too.
- Run `python -m pip install .`, `python -m unittest discover -s tests -v`,
  `python -m doctest -v doc/*.md`, and `lake build` in the research repo
  (Python 3.10/3.12 CI). In upstream, run
  `python -m unittest -v test_regressions` and `python tests.py`.
- Use a PR; merge only after CI passes for the exact PR head, then verify
  the default-branch CI if available. Report links, test counts, scope
  and remaining limitations honestly. Do not publish packages unless
  explicitly requested.

## Next research session

Recheck main and the CI state of [PR #22](https://github.com/kummahiih/python-lattice-filtration-equations/pull/22)
before relying on the new implementation. The exact-head verification
and merge are not implied by this checkpoint.

- Read XII and the new a2_blocks.py before extending the certifier.
  Its input is a supplied unimodular component row basis and component
  ranks with increments one or two. Output ranks are doubled; the
  unrestricted certify_flag API remains unchanged. The collective
  family has a canonical (0,2,6) flag exactly when the binary tail B
  is semistable and the first scale satisfies p^2 < det B; equality
  merges by the extension theorem. A decreasing or unstable proposed
  flag is inconclusive, not proof of semistability.
- Investigate full rank-six tensor classification via common rotation
  and duality: proper invariant canonical stages have rank two or four,
  and a rank-four first stage corresponds to a rank-two annihilator in
  the dual flag. Derive and check exact primal/dual minimum bounds,
  including the scaling in the dual A2 Gram. This is a proposed
  research direction, not a result established by XII.
- Develop auditable exact rank-three component minimum certificates
  and adapted-basis discovery (including nonunit coefficients), using
  the supplied-flag certificate as an independent check where supported.
  Record negative controls and keep all proof/implementation boundaries
  explicit. Do not equate failed discovery with a semistability proof.

Start by inspecting the current CI and repository rather than repeating
completed examples or relying on historical test counts.
