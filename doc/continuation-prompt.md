# Continuation prompt: category-equations-first symbolic research

Checkpoint: 2026-12-02. Use this file as the prompt for the next research
session. Re-read the current repository and CI before changing anything;
the commit IDs and counts below describe the checkpoint, not a promise
about future repository state.

## XXX — canonical-filtration proof translation

Base 421d5c6fa320581b9397a56c6520e80769479645, post-merge
CI 46956628968 passed both Python versions (207 unit tests and
1010 doctests each) and Lean. The user prioritized a full theorem-level
translation over isolated diagram compression. See
[slope-proof-translation.md](slope-proof-translation.md).
The score-cut argument is conditional on geometric premises; the
finite powerset model is not a general lattice solver. Check exact
head CI, then extend the translation theorem by theorem, comparing
ordinary order/optimization reasoning with category residuals.
Prior variable-target compiler task remains open (below); no speedup
or full paper formalization is claimed.

## XXIX proposed mathematical increment — square closure and safe substitution

Live main at session start: a0c0861560f527dbc9b574747651f99f755ac84a.
Upstream master unchanged 89b692af5b861c19be0add210ed5a9253811ea1e;
the pinned dependency is unchanged. XXVIII exact-head workflow 46940022136
reported successful Python 3.10, 3.12 and Lean jobs; live main workflows
46953393716 and 46953346991 reported success.

[XXIX](square-closure.md) derives the exact two-cross-rectangle join
defect and multiplicative defect of square closure. In each passing
object endomorphism quantale the unique greatest nucleus subquantale
containing all passing arrows includes formal zero and the nonpassing
arrows whose complement rectangle (V minus T) times (V minus S)
is contained in E. A typed passing witness exposes each excluded
edge, in either product order. For nonpassing objects the closure
is identity. The domain is join/product closed; square fibers give
a canonical quotient with closed joins and products, not a graph
equality rewrite. Membership is constant on root intervals.
Raw join/product preservation fails even with small examples;
C(x)*O and O*C(x) have the same framed Gram but the join square
creates a loop. The Gram squared covolume changes from 1 to 2,
so square-root equivalence is not isometry.

Independent singleton Boolean enumeration predicts
(70,69,1,570,4,8,8,537) arrows/domain/excluded/pairs/nucleus
failures/raw join failures/raw product failures/domain pairs.
Actual-term regressions and doctests reproduce those counts,
with two-label typed exclusion and empty-frame controls.
PR [#50](https://github.com/kummahiih/python-lattice-filtration-equations/pull/50)
first complete head 7f1e97e62f3d1f32b7a632ce0e5b128b7e245475 passed
[push CI 46955543420](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46955543420)
and [PR CI 46955577192](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46955577192).
Both Python versions ran 207 unit tests, 1010 doctests, all
examples and dependency audits; Lean passed the new cross-rectangle
and complement nucleus graph laws. The independent two-label
unit-endomorphism Boolean model also checked 513 arrows, 418
domain members, 263169 ordered pairs, 174724 domain pairs,
15228 nucleus failures overall, 30328 raw join failures and
29376 raw product failures overall; every excluded arrow had a
passing counterwitness. These two-label totals are independent
model calculations, not exhaustive actual-term regressions.
Local GitHub DNS and Lean unavailable. This is a documentation-only
checkpoint amendment; recheck the newest exact PR head before
merge and verify main CI. No dependency or upstream changes,
runtime claims or whole-category closure asserted.

**Next mathematical task (XXX), after XXIX is verified:** develop
the variable-target exact system a*b=c with signed generator
constraints, including repeated variables and equality of all
typed output bits. Output presence must be equivalent to at least
one support pair; an ordinary forced output bit is guarded by
PRESENT, not automatically true. Derive forward and backward
propagation and both directions of the finite formula, check
against exhaustive actual small hom assignments including formal
zero and repeated targets. Explore whether observations can force
a unique output/operand without enumeration, retaining provenance,
and how nucleus-domain substitution can aid derivation without
conflating graph equality with the quotient. Investigate other
maximal nucleus domains only if they reveal new useful equations.
Preserve existing tests, Lean and security pins, continuous
I–XXIX collection and human-readable examples; no efficiency
claim without measurements.

## XXVIII proposed mathematical increment — repeated and exact equations

XXVII merged as [PR #47](https://github.com/kummahiih/python-lattice-filtration-equations/pull/47)
at ed3c5c34c0178bc16a7986ceea4652cc04c5f66e.
Exact head a73dbab7efcb42fb092eef8ae794fb8933b90f84
passed [46940022136](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46940022136)
and [46939933747](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46939933747).
Both Python jobs ran 197 unit tests and 976 doctests. Actual singleton
counts (9338,159902,103329,3087,6251,8082,6251,17080,3240,4981,7280).
Different failed commits had an ordinary-state comparison against
None in the table top calculation; corrected head excludes formal
zero from ordinary extrema. Main [46949093784](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46949093784)
passed all three jobs. Upstream master unchanged
89b692af5b861c19be0add210ed5a9253811ea1e.

[XXVIII](exact-equations.md) proves ordinary typed square inequalities
are x<=h plus the cross-port rectangle inclusion. Square roots exist
exactly for idempotent targets; all are one interval [m,h], with
boundaries and passage fixed and least frozen edges
(E minus T times S) union object edges union typed boundary rectangles.
For formal zero the only root is formal zero. The two-label full
rectangle example has 16 roots and a least one. A singleton cap
with both boundaries but no loop has two incomparable upper maxima
and no exact square root.

The lifted generator compiler of XXVII extends to repeated variables
by identifying atoms from the two occurrences. Diagonal conflicts
are forbidden singleton atoms, off-diagonal conflicts prohibit pairs.
Fixed generators substitute truth. Exact targets add positive cover
clauses (disjunctions of supports of size at most two). Implications,
conflicts, required atoms and covers are equivalent in both directions
to the typed product system. Propagation records originating clauses
and required/excluded bits. For upper-only systems least positive
closure decides feasibility and greedy closed addition gives a
maximal solution, relative to observations. Bounded complete branching
enumerates all solutions; partial results cannot certify global
extrema. A three-variable exact union example has 5 solutions,
2 incomparable minima, and a greatest tuple. Minimal is not least
expression cost. No general complexity or speedup claim.

Independent singleton model predicts 70 queries, 570 candidates,
245 upper-feasible candidates, 70 exact roots, 68 targets with roots,
2 targets with multiple roots and 2 multiple-maxima targets.
Actual-table regression checks every candidate against the root
formula, Boolean search and upper maxima; separate controls check
two-label roots, shared exact alternatives, empty frame and budget.
Lean extends square inequality, typed square idempotence/interval
and repeated four-product laws. Full typed least-root and solver
correspondence not formalized. Recheck exact head CI; merge only
if Python and Lean all pass, then verify main CI.

**Next mathematical task (XXIX), after XXVIII is verified:** study
the structure of square closure and exact systems under multiplication
and addition. Derive when square closure commutes with joins or
composition, and characterize the maximal closed subcategories
or domains where it is a nucleus, with actual counterexamples
elsewhere. Explore whether the closure of a join can be described
by only cross terms of its two root rectangles, and whether roots
of a fixed idempotent yield a canonical quotient or category of
root choices. Independently investigate exact systems with a
variable right-hand target: derive the finite signed generator
formula for a*b=c, including repeated variables and equality of
typed output bits; preserve formal-zero distinction and certify
both directions with small actual controls. Choose the most
mathematically productive direction, no premature general
complexity/optimization claim. Preserve original operations,
all prior tests/security pins and continuous I–XXVIII collection.

## Prior XXVII mathematical increment (verified above)

XXVI merged as [PR #46](https://github.com/kummahiih/python-lattice-filtration-equations/pull/46)
at cc7b8f9ef1a84034c2f7091fa5be827368f1e153.
All Python and Lean jobs passed on exact head
c303f1a16acbd65465395fd0caf49b049f7c03bb
in [46935493488](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46935493488)
and [46936859196](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46936859196).
Both latter Python logs confirm 191 unit tests, 960 doctests, all
examples and audits, including actual singleton residual counts
(71598,319804,48212,23386,39284,32314,10198).
Post-merge [46938745856](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46938745856)
and [46938479087](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46938479087)
passed all six reported checks on the exact merge commit.
Upstream master unchanged at 89b692af5b861c19be0add210ed5a9253811ea1e.

[XXVII](simultaneous-equations.md) handles finite fixed-target upper
product inequalities over typed unknown intervals in the free-zero
quantaloid. Unary fixed-factor constraints reduce to intersection
of explicit residual caps, retaining their missing/blocked-bit
certificates. Feasibility of a system is equivalent to feasibility
of its lower tuple by monotonicity. For distinct unknowns in a
coupled product, each greatest attainable coordinate is the
intersection of its unary cap and the residuals with other unknowns
held at their lower bounds. A greatest simultaneous solution exists
iff the tuple of these individually attainable projections fits.
One increasing sweep from ANY feasible seed yields a maximal
solution: later increases cannot enlarge an earlier residual cap,
and the earlier choice remains feasible. This is not a greatest
solution algorithm or enumeration of all maxima.

The empty frame already has two incomparable ordinary maximal
pairs for x*y <= C(), with at least one passing flag absent.
A triangle has three maximal solutions. The actual two-label
rectangle example has nine feasible ordinary pairs, four maxima,
and no exact factorization of the diagonal target: two off-diagonal
conflicts prevent simultaneously covering both required edges.
Compile coupled products by the principal generator products of
the two lifted hom ideals. A new PRESENT generator distinguishes
ordinary least from formal zero. Record each forbidden pair with
its missing output bits; exact solutions must also cover every
target bit by a supporting generator pair. The compiler does not
enumerate all maxima or solve general simultaneous equalities.

Independent model predicts 9338 singleton typed bound queries,
159902 candidate pairs, 103329 feasible pairs, 3087 greatest
queries, 6251 multiple-maxima queries, 8082 queries with an exact
factorization, 6251 differing opposite sweeps, 17080 maximal pairs;
with ordinary lower bounds, 3240 infeasible queries, 4981 greatest
queries and 7280 maximal pairs. Actual-table regressions check
these counts; separate actual expression tests exercise shared
unary constraints, triangle, rectangle and generator coverage.
Lean adds lifted order/monotonicity, typed two-variable projection
and coordinate maximality criteria, and a four-product conflict law.
No full solver correspondence, geometry or efficiency claim.
New exact-head CI must pass before merge; verify default-branch CI.

**Next mathematical task (XXVIII), after XXVII is verified:** solve
repeated-variable products and study exact coupled systems with
fixed targets using the lifted dependency-generator representation.
For x*x <= h, derive diagonal and off-diagonal generator conflicts;
test whether arbitrary maximal solutions can be recovered by
dependency-closed conflict search and whether the least positive
observations decide feasibility. For x*x=h and shared exact
constraints x_i*x_j=h, derive required supporting pairs and
show how choosing a pair propagates prerequisites, forbids conflicts,
or produces a contradiction. Seek explicit small equations with
incomparable minimal exact solutions and distinguish greatest,
maximal, minimal and least-expression-cost solutions. Compare
against exhaustive actual small hom controls under stated budgets.
If a useful finite reduction to Boolean implication/conflict/cover
formulas exists, prove equivalence in both directions and retain
human-readable witnesses; no general polynomial complexity or
speedup claim. Consider typed Lean proofs for repeated-variable
distributive products and exact-cover conditions. Preserve original
algebra, formal zero distinction, existing proofs/tests/security
pins and continuous I–XXVII list. Append XXVIII only for new
mathematical insight.

## Prior XXVI mathematical increment (verified above)

Live main at session start: 22687e5586443a70403bb336018777553f497e7c
(PR #45). Upstream master unchanged at 89b692af5b861c19be0add210ed5a9253811ea1e.
XXV exact-head CI [46934678022](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46934678022)
passed on 6fbb641b4a4da3516ee63bba4cb11da179292d47 before merge.
Post-merge [46934871715](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46934871715)
passed all three jobs. Both Python logs confirm 185 unit tests,
946 doctests and the actual singleton control
(196, 471, 1911, 191282, 7808); Lean passed. No source or pin change
upstream.

[XXVI](residuation.md) derives both typed residuals by comparing the
output bits of the original balanced multiplication. For a fixed left
arrow (S,T,E,p) and bound (U,W,F,q), the constant tests are S contained
in U and E contained in F. The unknown left bits must have their entire
T-rectangle in F, and must lie in U if p; right bits lie in W, edges
in F, and pass is allowed iff T contained in W and (not p or q).
Dual formulas hold for a fixed right factor. For properly typed
ordinary arrows the constants are the ONLY obstruction to ordinary
feasibility: the fixed-point conditions imply that all forced bits fit
and the allowed optional bits are already a dependency ideal, without
iterative pruning. If constants fail, or an ordinary fixed arrow has
formal-zero bound, the residual is formal zero. A formal-zero fixed
arrow instead has top residual.

Exact factorization is possible iff the greatest residual attains the
bound. All ordinary exact factors inside the residual cap are precisely
the ideals hitting each missing-output-bit clause. Two-label actual
terms produce two independent binary clauses, hence 9 exact ordinary
factors among 16 feasible ordinary factors, with 4 minimal choices.
A separate typed diamond and reversal exercise different endpoints.
Singleton counterexamples distinguish formal-zero infeasibility and
strict residuals; principal ideal decomposition must retain cross
pairs as well as ordinary least components. No new upstream operation,
metric premise or efficiency claim.

An independent Boolean-state calculation predicts 71598 residual
queries, 319804 candidate adjunction checks, 48212 ordinary and 23386
formal-zero residuals, 39284 exact and 32314 strict queries, 10198
ordinary constant failures. Actual-term exhaustive regression asserts
these counts and checks output-cover clauses; selected two-label and
empty-frame controls use actual expressions. Lean proves the raw cap
equivalences and typed versions, plus the conditional exactness
criterion. The general typed cap closure is a mathematical proof,
not a Lean/Python correspondence theorem. Local dependencies and
Lean unavailable; do not claim new CI verification until exact-head
jobs finish. Merge only after all three pass, and check main CI.

**Next mathematical task (XXVII), after XXVI is verified:** investigate
systems of compositional inequalities with shared unknown typed factors.
Use residuals as constraint propagation and prove the exact greatest
solution criterion for finite systems where each unknown occurs on only
one side of each product and all other factors are fixed. Then study
inequalities with two unknown factors: identify when alternating
residual updates preserve feasibility, whether maximal pairs are
unique, and explicit minimal counterexamples to greatest simultaneous
solutions. Compare with exhaustive small typed homs; derive human-readable
certificates of missing constant bits, forced exclusions and alternative
minimal exact covers. Consider a finite dependency-ideal cover solver
only if it exposes structural alternatives; distinguish maximal
solutions, greatest solutions and least term-cost solutions. Preserve
formal-zero vs ordinary-bottom distinctions, actual expression checks,
existing tests and proofs, no metric or performance claim without
evidence. Extend the continuous I–XXVI collection only for new mathematics.

## Prior XXV mathematical increment (verified above)

Live main at session start: 4d84b3e3ad81c7e762c9e3dbcad7b56326e12fef
(PR #44); upstream master unchanged at 89b692af5b861c19be0add210ed5a9253811ea1e.
XXIV PR #43's three jobs were rechecked as successful; workflow search
did not return post-merge runs for #43 or #44. The local runtime could
not resolve GitHub, and neither the pinned Python package nor Lean was
installed. No local integration or Lean build is claimed.

[XXV](hom-enrichment.md) derives the least typed arrow and all hom
states as order ideals of an explicit acyclic dependency poset,
with forced/forbidden bits removed. The poset is the canonical
join-irreducible poset by principal-ideal generation. Actual addition
and difference intersection realize the lattice operations; actual
multiplication distributes over nonempty joins but fails meet
preservation and least-arrow absorption in a singleton frame.
The distinct formal bottom extension is a quantaloid with the
universal nonempty-join functor extension property; every hom needs
a new zero for faithful completion in a nonempty frame. The Rees
quotient by the nonpassing ideal is a category with zero morphisms
but is not join preserving in general. Imposing join preservation
as well forces the flag-only quotient. These constructions are
distinct from literal O, C(), and geometric or typed-map equality.

New runnable example, exhaustive singleton control, selected two-label
and empty-frame tests, zero/quotient tests, and typed Lean join and
formal-zero laws are proposed on the XXV branch. Recheck exact PR
head CI, record real test counts and failures, and merge only after
both Python versions and Lean pass. Verify default-branch CI after
merge. An independent Boolean-state control predicts 196 homs, 471 arrows,
1911 parallel pairs, 191282 distributivity checks, 7808 meet failures
and 2440 least-arrow absorption failures on each side. The actual
upstream term table regression asserts the first five counts; the
flag quotient and least requested-bit completion are also exercised.
No runtime improvement or upstream CI counts are claimed yet;
no changes to dependencies, security pins or upstream.

**Next mathematical task (XXVI), after XXV is verified:** investigate
residuation in the free-zero quantaloid. For fixed arrows, derive
explicit greatest compatible left and right factors whose product
is below a specified typed target; use dependency ideals and forced
bits to explain infeasibility and when the result is the new zero.
Derive a human-readable residual rule from the actual graph product,
compare with independent exhaustive hom enumeration, and examine when
an inequality solution becomes an exact factorization. Explore
composition of principal ideals as a compact human proof calculus.
Prove the adjoint inequalities and universal maximality, check
singleton, empty and two-label examples, and formalize key typed
laws in Lean where feasible. Preserve category semantics and all
previous controls. Do not equate order residuals with the original
category subtraction or claim a speedup without measurements.
Keep the continuous I–XXV list; append XXVI only for new mathematics.

## Prior verified mathematical checkpoint XXIV and original task XXV

XXIV merged as [PR #43](https://github.com/kummahiih/python-lattice-filtration-equations/pull/43)
at `a2ea2e426d37c533f1cfb36d972a2e41bd7c587e`.
[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46932675264)
passed for `10a0cea5129f5454ee0c43dd8978cd8ff985eb46`:
both Python versions 179 unit tests, 917 doctests, all executable
collections and dependency audits; six Lean modules built.
The first head's Lean build failed only because an unqualified
composition name was a reserved keyword in simp. Qualifying KHom.then
fixed it without changing the theorems; both first-head Python jobs
also passed. Post-merge CI was not yet visible; recheck it and live main.
XXIII mathematical main CI 46932006446 passed at
ba8f964c67406cde1dece8db96397e24c1af939d; documentation PR #42
merged at f82a2d157bb92db6b3af20a33c56191995f3e622 after its
exact-head CI 46932168986. Upstream master unchanged at
89b692af5b861c19be0add210ed5a9253811ea1e; no dependency changes.

**Research priority:** intrinsic category theory of the actual
category algebra. The user reiterated that it should not merely be
notation for geometry. Joint Gram search remains deferred.

[XXIV](passing-categories.md) solves all Karoubi hom-sets as
admissible flag and boundary choices plus arbitrary supersets of
the required edge set, with exact finite counting formula.
The nonpassing arrows are a two-sided composition ideal and
precisely the arrows factoring through a canonical nonpassing
idempotent with the same edge set and empty boundaries. An arrow
into a passing midpoint and out of it can add a new cross-port
rectangle even if both edge apexes are empty. This rules out a
naive edge-forgetting functor on the full category.
A passing object has a reflection into the nonpassing full
subcategory iff its left boundary is the full frame; coreflection
iff its right boundary is full. Every nonpassing object has both.
Necessity follows from hom counts to/from the terminal/initial
full-edge nonpassing object; sufficiency from unique explicit
universal factors and their naturality. On each maximal full
subcategory of eligible objects, the corresponding adjoint
maps objects to their canonical nonpassing edge object and
arrows to their edge apex, with union composition. In a nonempty
frame the entire nonpassing subcategory is neither reflective nor
coreflective. The full category has a contravariant involutive
reversal of boundaries AND edges, not the apex-preserving cospan
dagger. Raw product of idempotents need not be idempotent and
square closure is not a monoidal nucleus; both have singleton
actual-expression counterexamples. These obstructions do not
refute the independently defined cospan union tensor.

Both Python jobs reproduced the singleton table: 14 idempotents,
471 arrows (98 passing, 373 nonpassing factorizations), 10
reflectable and 10 coreflectable objects, 70 hom bijections
in each direction, 19287 composable pairs, 2432 checked
compositions of each adjoint. Empty and two-label controls
confirm boundary conditions and actual universal factors.
Lean now defines typed KObj/KHom with actual graph-product
composition and proves identities, associativity, ideal flag
laws and full-boundary composition edge union. No Mathlib
category instance, formal full adjunction proof or Python
correspondence theorem is claimed.

**Next mathematical task (XXV):** investigate enrichment and
universal completion of the full Karoubi category. For every
hom-set prove or refute that componentwise meet and join
are closed and form a finite distributive lattice. Solve the
fixed-point conditions as unary implications between variable
boundary, edge and pass-through bits, separating forced bits;
derive a canonical poset of dependencies whose order ideals
represent the hom lattice (if valid), and verify an exact
bijection on all small hom-sets. Analyze how actual categorical
composition acts on these lattices: nonempty join preservation,
whether meets are preserved, and whether the least morphism
is absorbing for composition. Use explicit minimal actual
category terms for any counterexample. If ordinary least
morphisms are not absorbing, investigate freely adjoining a
distinct formal zero morphism below every hom lattice to
obtain a quantaloid (category enriched in complete join
semilattices, composition preserving even empty joins).
Prove the categorical laws and the universal extension
property for functors preserving nonempty joins; keep the
adjoined zero distinct from C(), the literal O and ordinary
least arrows. If a smaller natural completion exists, identify
its premises and limits. Also consider the quotient by the
nonpassing factorization ideal, with zero morphisms, and
whether it has a useful universal property distinct from
zero-adjunction. Do not equate these two constructions.
Formalize key typed category and enrichment laws in Lean
where feasible, with actual upstream expression realization
and independent finite checks. No geometry needed unless
it yields a precise categorical theorem. Compare with
standard enriched/category completion constructions before
claiming novelty.

Maintain the continuous [research and worked examples](../README.md#research-and-worked-examples-for-human-reasoning)
I–XXIV list; append XXV only for a mathematical increment.
Preserve existing regression coverage, proof obligations and security
pins. Work on a PR, merge only after exact-head CI, and verify
default-branch CI.

## Prior verified mathematical checkpoint XXIII and original task XXIV

XXIII merged as [PR #41](https://github.com/kummahiih/python-lattice-filtration-equations/pull/41)
at `ba8f964c67406cde1dece8db96397e24c1af939d`.
[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46931723960)
passed on `d426d974eb3e60a36f05ee9591e329bbf0f0c153`:
both Python versions 174 unit tests, 886 doctests, all executable
collections and dependency audits; all six Lean modules built.
[Post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46932006446)
was queued; recheck it and the live main head.
XXII merged as PR #40 at b05842846511c9ed8cd373b62557aed716ed7a27;
its [main CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46930934265)
passed (167 unit tests, 857 doctests per Python version, Lean).
Upstream master rechecked at 89b692af5b861c19be0add210ed5a9253811ea1e;
no upstream or dependency changes.

**Research priority:** the user explicitly requests development of
the category-theoretic interpretation itself, not treating category
equations merely as notation for geometric computations. Joint
Gram-overlap research remains deferred.

[XXIII](categorical-completion.md) classifies all balanced idempotents:
a=(S,T,E,p) is idempotent iff T times S is contained in E.
The actual square adds that rectangle, is itself idempotent, and
is the least idempotent above a. Squaring is an extensive monotone
idempotent closure, left adjoint to the idempotent-subposet inclusion.
The full Karoubi hom characterization follows from the two
fixed-point equations e*m=m=m*f. Two idempotents are isomorphic
iff their edge sets and pass flags agree, and for passing objects
their boundaries also agree. Nonpassing objects with equal edge
sets have explicit inverse arrows and a canonical empty-boundary
representative. Every idempotent Karoubi endomorphism splits at
its own state. In the XXII clique-boundary category, every endomorphism
is idempotent but splits iff its edge set is a complete clique
B squared, in which case the splitting object B is uniquely
determined by the diagonal. Non-clique counterexample H={(a,a),(a,b)}
has no splitting there, but splits after Karoubi completion.

The typed boundary category embeds fully faithfully into Cospan(L)
on the clique objects A squared, where L is the Boolean lattice
of edge sets, ordered by inclusion. This is not a vertex-network
cospan construction. The nonpassing full subcategory of the balanced
monoid's Karoubi envelope is equivalent to Cospan(L) via edge sets;
the Karoubi completion of the typed boundary category has the
same equivalence. Actual multiplication on composable nonpassing
arrows becomes pushout composition (apex union). Passing idempotents
are not covered by this equivalence. Cospan(L) has a strict symmetric
union tensor, dagger reversal, self-dual cups/caps and snake laws;
this tensor is not the upstream multiplication, and the clique
subcategory is not closed under it. A binary categorical product
exists iff the two objects' union covers the full edge universe.
When it exists its object is their intersection, projections have
the original object apexes, mediator has the intersection of cone
apexes. Necessity follows from hom cardinalities at the empty
test object and a singleton missing from both. The full edge set
is a zero object, whereas the tensor unit is empty.

Both Python jobs reproduced singleton controls: 16 states, 14
idempotents, 471 Karoubi arrows, 32 isomorphic ordered object pairs
and 54 split idempotent endomorphisms. Two-label controls checked
all 512 states (322 idempotents), all ordered pairs of 16 edge
objects for the product criterion, and snake identities on all
16 objects. General proofs are in the docs; Lean proves graph-level
idempotence, square closure, nonpassing hom criterion and pointwise
union splitting/product laws. Full categorical Lean instances
and Python correspondence remain open.

**Next mathematical task (XXIV):** study the passing part of the
full balanced Karoubi envelope and its interaction with nonpassing
objects. Characterize every hom-set with edge/boundary inclusion
conditions and construct explicit descriptions of composition,
possibly as a category of cospans with additional boundary data.
Determine whether the nonpassing cospan category is reflective,
coreflective, an ideal, or neither in the full envelope. Do not
infer an adjunction from object-level closure alone: derive
natural hom bijections or rigorous counterexamples. Investigate
the relation of the original term multiplication to a categorical
tensor on the Karoubi completion: the tensor of idempotents is
not necessarily idempotent in a noncommutative monoid, so find
conditions or counterexamples and compare with the separately
proved union tensor on edge cospans. In particular explore whether
the least-idempotent square closure is a monoidal nucleus (test
a squared times b squared below (a times b) squared, with a
minimal actual category-term counterexample if it fails).
If meaningful, formalize the new categorical laws with Lean
structures for objects, morphisms and composition rather than
only pointwise identities, maintaining the existing graph-model
bridge. Preserve actual upstream semantics, explicit types and
the distinction between categorical isomorphism, contextual
equality, refinement and geometric isometry. Geometry is
secondary; introduce it only for a precise categorical theorem.
No claim of general novelty without comparison to established
category theory.

Maintain the continuous [research and worked examples](../README.md#research-and-worked-examples-for-human-reasoning)
I–XXIII list; append XXIV only for a mathematical increment.
Preserve existing regression coverage, proof obligations and security
pins. Work on a PR, merge only after exact-head CI, and verify
default-branch CI.

## Prior verified mathematical checkpoint XXII

User-directed priority change: establish category-theoretic semantics
before further joint Gram search. Live main rechecked at
`e89f438c386645c7e85730c10295d92b80e585b1` (PR #39);
[post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46919564906)
passed (161 unit tests, 825 doctests per Python version, Lean).
Upstream master and dependency pin unchanged.
[XXII](categorical-foundations.md) identifies an actual unrestricted
associativity obstruction, the balanced ordinary ordered monoid and
strict monoidal refinement category with universal joins/meets, a
typed category on boundary clique idempotents as a full Karoubi
subcategory, and a covariant exact Gram functor on the label
relabeling groupoid. Arbitrary refinement is not Loewner monotone.
Verified completion becomes a strict refinement arrow, not equality.
Lean proves key graph-model laws; no full Python correspondence or
Mathlib category instance is claimed. Initial push Lean passed; Python
failed on the old deliberately asymmetric XIX fixture. The new
categorical example balances its I source without changing its
frozen edges or observations, leaving the old fixture unchanged.
Verify exact-head CI before
merge; record results and next categorical task. The previous
joint-overlap task is deferred, not discarded.

## Prior verified mathematical checkpoint XXI and original joint-overlap task

XXI merged as [PR #38](https://github.com/kummahiih/python-lattice-filtration-equations/pull/38)
at `afffd3b206c7c4e2d9a1e4de9b0c857d858704dd`.
[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46918621301)
passed for `a8c69a0244bbe36cbcf9be854f456e82118d67a6` on attempt 1:
Python 3.10/3.12 each passed 161 unit tests, 825 doctests, all executable
collections and dependency audits; Lean built all six modules.
The first head's Lean proof failed on simp recursion in the positive
suffix lemma; a direct product-one proof corrected it. The parallel
first-head push also encountered an HTTP 403 at Lean toolchain install.
[Post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46918977287)
was started; recheck it and the live main head.
XX final documentation CI 46915152903 passed on
7b629902364028fb61c337c3acc191a09a0fee13.
Upstream master rechecked at 89b692af5b861c19be0add210ed5a9253811ea1e;
no upstream or dependency changes.

[Projected overlap deductions](projection-deduction.md) adds an opt-in
projected mode to XX. For each pair and column, enumerate each certified
kernel support separately under observed bits and retained products.
Intersect the prior product domain with its exact projected sets.
Over-budget support enumeration preserves the prior domain, not an
empty domain. Singleton projections can force products before saturation;
exact overlap lower/upper sums then force remaining products at a bound.
Every accepted step carries relation indices, support, observations,
prior product facts, complete local choice sets or skipped markers,
and prior/projected domains. Replay checks these, category syntax,
actual frozen edges and original interfaces. Positive formulas use
the projected exclusion or necessarily-one class, re-rooted as a
category difference, not a hidden reference output. Kernel consensus
already detects singleton bit projections at a stable prefix with
the same support and budget, so a separate diagonal projection pass
would be redundant; joint-support projection is not implemented.
The independent oracle now checks every inferred bit and product
against ALL small full-Gram realizations even for stalled prefixes.
Lean proves two weighted product exclusions, positive suffix and
projected-region edge equivalence. General projection soundness is
argued mathematically, not a formal scheduler or Python proof.

Both Python jobs reproduced the six-column weighted positive example:
the old off/bits/relational modes all know 19/30 bits; projected knows
21/30, with a(s)=e(s)=1 proved in all three full-Gram realizations.
Ordinary kernel pattern tests 74/74/108/236; additional projection
tests 0/0/0/796; diagonal checks 5/5/10/25; pair scans 0/10/15/25;
formula cells 2/2/2/4; retained products 0/0/1/6.
The independent oracle examined 32768 assignments. All modes
still stall rather than exposing an unjustified complete graph.
Cap-one relational/projected both know 17 bits and four products;
projection adds ten tests without a gain. The previous collective
example remains at 15 known bits and seven products in both modes,
with 757 additional projection tests. The maximal-overlap control
verifies the same graph with cost 41 instead of 34 because the
generic projected region formula is less compact. Disjoint and
both-full costs unchanged (33 and 49). Preserve these negative
results; no performance or full-Gram completeness claim.

**Next mathematical task (XXII):** derive certified joint overlap
linear forms, e.g. a sum of two or more Gram entries, using the local
category incidence constraints. A local product projection can lose
correlation: if two products cannot both be one, the upper bound of
their sum is smaller than the sum of their individual upper bounds.
Find an explicit small signed weighted relation and partial category
term with independently specified Gram where saturation of a joint
overlap sum forces a new positive incidence or a product relation
not derivable by XXI. Enumerate only a bounded local support, prove
sound lower/upper bounds on integer linear forms of products, and
retain a reproducible certificate of the coefficient vector, local
assignments, per-column extrema and exact target sum. A saturated
joint extremum filters local patterns; derive genuine category
formulas from named observation/constraint classes, not hidden
output labels. If this fails to improve inference on a tested family,
record the negative result rather than claim success. Compare with
XXI under matched per-support caps and explicit separate joint-form
and pattern budgets. Investigate when a previously proved algebraic
formula (e.g. restricted overlap-difference) can be reused instead
of a more expensive generic projected formula; keep actual tree
cost and deductive reach separate. Preserve the existing all-solution
oracle check for incomplete prefixes, full Gram and independent
typed metric checks on complete witnesses, actual graph semantics,
both boundaries, and explicit budget fallbacks. Consider Lean
finite arithmetic identities for joint extrema and relevant
category-expression edges. Do not equate the approach with
unrestricted global Gram reconstruction or claim speedup.

Maintain the continuous [research and worked examples](../README.md#research-and-worked-examples-for-human-reasoning)
I–XXI list; append XXII only for a mathematical increment.
Preserve existing regression coverage, proof obligations and security
pins. Work on a PR, merge only after exact-head CI, and verify
default-branch CI.

## Prior verified mathematical checkpoint XX and original task XXI

XX merged as [PR #36](https://github.com/kummahiih/python-lattice-filtration-equations/pull/36)
at `f27e88642b16ceb1155984d64e781da98c7250c9`.
[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46914232348)
passed for `89779a05cfb163227301536b88bf2f1b10863652` on attempt 1:
Python 3.10/3.12 each passed 156 unit tests, 802 doctests, all executable
collections and dependency audits; Lean built all six modules.
[Post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46914563741)
was started; recheck it and the live main head. XIX final
documentation CI 46911721891 passed on 2fc8aa3a682ae4d8aa3e6b9aec64fdbaef51a19e.
Upstream master rechecked at 89b692af5b861c19be0add210ed5a9253811ea1e;
no upstream or dependency changes.

[Off-diagonal overlap deductions](overlap-deduction.md) adds active
pairwise Gram premises. Per-column conservative product domains
are calculated from the observed bits and retained same-pair facts.
Their lower/upper sums bound the target overlap. Equality to either
bound forces every individual product to the corresponding extremum.
A forced product one forces both bits; product zero with a known
positive partner forces the other absent. Product zero with neither
bit known is a relational premise, not two zero bits. Retained
products filter subsequent kernel patterns when both endpoints
are in the relation support. The scheduler does not yet project
all kernel and product constraints into the overlap bounds.
Three modes off/bits/relational retain identical kernel caps and
diagonal settings, and mode off is checked against XIX.
Actual category differences, upper-saturation formulas and
product-augmented signature cells are synthesized only from
prior known domains, positives and certified product classes.
Replay checks all prefixes, actual edges and boundary repair;
a complete graph must match the independent full Gram and
typed pair inclusion, plus the independent kernel inclusion
when nonempty. The small global oracle is strictly a control.
Lean proves two-column saturation, product implications,
weighted carry with a product premise and re-rooted intersection
frozen-edge equivalence. General finite-sum saturation is proved
mathematically in the docs, not formalized. The complete scheduler
and Python correspondence are not Lean theorems.

Both Python jobs reproduced the results: disjoint and maximal
overlap examples (kernel rank zero) stall without overlaps and
verify in both active modes, with final tree costs 33 and 34.
An intermediate overlap leaves two full-Gram realizations and
all modes stall. An incompatible positive overlap is rejected
by the active modes; the original stalls. In the 25-incidence
weighted collective example, four full-Gram realizations exist.
The off/bits/relational modes all stall, but know 13/14/15
incidences respectively; the relational mode retains seven
product facts. Local pattern tests are 121/154/245, diagonal
checks 10/15/25, pair scans 0/11/25, formula cells 3/3/3.
The local cap-one case knows 11/14/14 incidences and gains
no additional bit from retained products over bit-only.
No runtime improvement or full-Gram completeness is claimed.
A positive gain specifically attributable to product-filtered
kernel inference has not yet been established in the collective
experiment; its strict gain is a negative bit.

**Next mathematical task (XXI):** project the consequences
of certified local kernel relations and already retained
product facts into overlap and diagonal bounds. Start with
the actual category relation a+b=d+e+2f and derive the exact
set of possible products within an enumerated column support.
Unlike XX, the projected domains may exclude a product even
when neither endpoint is individually known. Intersect only
sound projected domains; with insufficient pattern budget use
the conservative prior domain, not an empty set. Compare
against XX off/bits/relational controls with matched budgets.
Investigate whether projected pair bounds or a small certified
joint sum of overlap entries can force previously unresolved
positive incidences, and construct corresponding category
formulas from named observation and constraint classes.
Prefer a minimal explicit example with independently specified
Gram and a proof-level derivation. Include cases where the
stronger projection still stalls, full-Gram ambiguity remains,
or a false target is rejected. Test all claimed bits and
product facts against the exhaustive small full-Gram oracle
where feasible, including incomplete prefixes, and measure
pattern work, pair probes, formula cells and actual expression
cost separately. Consider proof provenance for projected
products (relation index, support, retained facts, column
choice set or reproducible certificate). Keep kernel and
product constraints as mathematical premises for category
deduction, not an unrestricted brute-force Gram solver.
Explore Lean lemmas about projection and saturation and
preserve existing formal scope. No upstream change absent a
demonstrated category-algebra deficiency.

Maintain the continuous [research and worked examples](../README.md#research-and-worked-examples-for-human-reasoning)
I–XX list; append XXI only for a mathematical increment.
Preserve existing regression coverage, proof obligations and security
pins. Work on a PR, merge only after exact-head CI, and verify
default-branch CI.

## Prior verified mathematical checkpoint XIX and original task XX

XIX merged as [PR #34](https://github.com/kummahiih/python-lattice-filtration-equations/pull/34)
at `e78e04cd898f75de4938dc46b05d4deb7d19a965`.
[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46910920415)
passed for `ac87b611349fb80501facd9d087951f7a2c9c613` on attempt 1:
Python 3.10/3.12 each passed 151 unit tests, 780 doctests, all executable
collections and dependency audits; Lean built all six modules. The
first two heads passed the unit tests and Lean but failed a doctest
due to Fraction printing and then a positional example lookup after
extending the batch. Both were corrected. The parallel push workflow
46910898891 had a Lean bootstrap HTTP 403 while both Python jobs passed;
the PR workflow passed all jobs on the same head. [Post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46911221615)
was started; recheck it and live main. XVIII final documentation CI
46908392330 passed on 890599f0bb1889107a47c90a81476bd9908a88d3.
Upstream master rechecked at 89b692af5b861c19be0add210ed5a9253811ea1e;
no upstream or dependency changes.

[Partially observed category equations](masked-deduction.md) adds an
external finite observation domain, with known positive, known zero,
and unknown incidences. Existing frozen graph edges are all observed
positive inside the frame; no graph semantics are changed. Kernel
consensus propagates individual bits even when some local assignments
remain ambiguous. Exact Gram diagonal saturation couples columns and
can force missing bits that the kernel alone cannot determine.
Restricted differences, ternary signature cells and cardinality
complements construct actual category terms from prior observed domains
and positives; negative deductions change the mask without changing
edges. Replay verifies each prefix, syntax and boundary repair, then
the entire Gram and typed independent kernel basis. An independent
simultaneous kernel count and small exhaustive full-Gram oracle
distinguish genuine ambiguity from incomplete local inference.
Exhaustive regression covers all 81 ternary observation assignments
to the four split incidences. Lean proves observed split implications,
two-position cardinality saturation, masked two-column reconstruction
and restricted difference frozen-edge equivalence; the prior contextual
repair theorem remains separate. No formalization of the full scheduler,
general cardinality saturation or Python correspondence.

Observed results: unmasked split has four kernel and two full-Gram
solutions, stalls after eight local pattern tests. One observed positive
or negative bit leaves two kernel but one full-Gram solutions;
diagonal-enabled local deduction verifies the graph in each case
(16 pattern tests, five diagonal checks, one/two formula cells,
final tree cost 32/41). Positive observation without diagonal stalls
after 11 tests. Weighted seven-column case a+b=d+e+2f forces both
carry bits absent despite ambiguity in those columns (four kernel,
two full-Gram solutions, 34 pattern tests); one observed bit
resolves the full graph (two kernel, one full-Gram solution,
42 pattern tests, eight diagonal checks, one signature cell,
tree cost 184). Contradiction, incorrect overlap, rank-zero kernel
cardinality-only and width-limited controls retain distinct outcomes.
See executable documentation for all counts. No runtime/memory or
general completeness claim.

**Next mathematical task (XX):** use off-diagonal Gram entries as
active deductive premises rather than only final checks. For rows
i,j and each column, derive the feasible product set from the current
ternary observations and any already certified local constraints.
Its minimum/maximum contribute to exact lower/upper bounds on
the target overlap Gij. If Gij equals one bound, every column must
attain that extremum. A forced product one forces both bits one;
a forced product zero and a known positive partner forces the other
bit zero. When both bits remain unknown, a forced product zero
is a relational constraint, not two forced zeros. Investigate
retaining these column constraints as proof premises and feeding
them into the local kernel decoder; compare a simpler bit-only
baseline. Start with a kernel-free example where diagonals alone
stall but an independently known overlap forces a nontrivial
category intersection or difference. Include zero-overlap,
maximal-overlap, intermediate non-saturating, inconsistent and
budget-limited controls, plus a case where product constraints
and a collective kernel relation cooperate. Derive human-readable
category expressions restricted to observed domains, verify
all observations and complete Gram independently, and test against
the small exhaustive full-Gram oracle. Preserve the distinction
between a contradiction certificate, stalled inference and true
multiple realizations. Count pair probes, pattern tests, and formula
work separately; no performance claim without measurements.
Explore relevant Lean implications and preserve existing proof scope.
Do not implement arbitrary Gram reconstruction as a replacement
for category deductions.

Maintain the continuous [research and worked examples](../README.md#research-and-worked-examples-for-human-reasoning)
I–XIX list; append XX only for a mathematical increment.
Preserve existing regression coverage, proof obligations and security
pins. Work on a PR, merge only after exact-head CI, and verify
default-branch CI.

## Prior verified mathematical checkpoint XVIII and original task XIX

XVIII merged as [PR #32](https://github.com/kummahiih/python-lattice-filtration-equations/pull/32)
at `34a05c73c6ce85da1422ebdeecd405965cfff290`.
[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46907531636)
passed for `79a1e805437801428c99c710d932c72afe8dccf1` on attempt 1:
Python 3.10/3.12 each passed 144 unit tests, 739 doctests, all executable
collections and dependency audits; Lean built all six modules. The
[post-merge workflow](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46907816757)
was started; recheck it and the live main head. XVII documentation
post-merge CI 46905907070 passed on main at 6e164dc2dec7b159b0fce8ab8bf898f092ec5e62.
Upstream master rechecked at 89b692af5b861c19be0add210ed5a9253811ea1e;
no upstream or dependency changes.

[Signed category formula synthesis](formula-synthesis.md) adds opt-in
`compact=True` construction from observed stars and signed binary
premises, including scaled nested difference, complement relative to a
finite frame, named signed residual update and bounded union/difference
grammar. Target masks come from arithmetic decoding, not hidden output
edges. Only re-rooted known stars, explicit universe, empty star and
named residual classes are leaves. Mask equality is not contextual
equality; only addition and subtraction are used in this grammar.
The actual repaired append is scored and independently replayed.
Full Gram and typed independent-basis certificate remain distinct.
Lean proves binary difference necessity/sufficiency, frozen edges and
repaired contextual identity with explicit complete-edge premise,
complement and signed residual implications. The mask search, cost
heuristics and general Python correspondence are not formalized.

Both Python jobs reproduced the signed-example final costs (old/new):
54/40 nested difference, 33/33 complement, 51/34 residual update,
66/40 nonunit intersection. Invalid nesting returned a certified
contradiction. With identical fixed kernel pool and local width,
competing-formula cost 62/48 (eight pattern tests in both, 32 new
formula pairs); cycle cost 91/44 (90 pattern tests in both, 267 formula
pairs); adders 177/177, four-input chain 343/343. Stalled and inconsistent
controls remained unchanged. This improves expression synthesis, not
deductive reachability or measured runtime. Bounded eight-order cycle
rollout cost 91 vs fixed 91 and adaptive 103 without compact synthesis,
and 44 vs fixed 44 and adaptive 45 with it. Both rollouts used 600
binary pattern tests, compact additionally 2091 formula pairs. No
improvement over the single fixed-order proof; preserve this negative
result. All counts exclude specified extra construction/verification
work; do not infer a runtime or memory benefit.

**Next mathematical task (XIX):** explore genuinely partial
observation of category incidences, not just whole unknown rows.
Distinguish observed positive edges, observed absence and unobserved
bits by an explicit finite mask, without changing upstream graph
semantics. Start with the nonempty-kernel ambiguity control a=d+e:
one independently observed bit can distinguish two otherwise
indistinguishable full-Gram realizations. Derive and verify the
columnwise restricted binary choices using known incidences and
certified premises. Consider whether partial observations can propagate
forced individual bits before whole rows are known and produce
human-readable category formulas restricted to known column classes.
Only infer a complete graph when justified; do not confuse unobserved
edges with zero. Preserve unrelated residual edges, literal I/O
dispatch, connector and exposed interfaces. Independently check all
observations, full target Gram, integer provenance and typed map.
Compare masked and unmasked controls, include ambiguous/infeasible
and inconsistent full-Gram examples, and count both arithmetic and
formula work. Add executable tests/docs and relevant Lean identities.
The bounded formula grammar forgets interface variants; do not claim
global minimality or use its masks for arbitrary multiplication.
Investigate fuller interface-aware formula extraction only where a
concrete counterexample justifies it.

Maintain the continuous [research and worked examples](../README.md#research-and-worked-examples-for-human-reasoning)
I–XVIII list; append XIX only for a mathematical increment.
Preserve existing regression coverage, proof obligations and security
pins. Work on a PR, merge only after exact-head CI, and verify
default-branch CI.

## Prior verified mathematical checkpoint XVII and original task XVIII

XVII was merged as [PR #30](https://github.com/kummahiih/python-lattice-filtration-equations/pull/30)
at `fade7bdcdcdf31cb159d34defddc1ec24150fc27`.
[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46905039695)
passed for `37962d5a220feb93214cd0d9337a86a5e78ec73c` on attempt 2:
Python 3.10/3.12 each passed 138 unit tests, 720 doctests, all executable
collections and the dependency audit; Lean built all six modules. The
first head failed the new Lean lemma due to simplifier recursion; the
revised head's PR workflow hit HTTP 403 at Lean bootstrap, then passed
without further source changes. The independent
[exact-head push workflow](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46905024664)
also passed all three jobs. [Post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46905411810)
was started; recheck it and the live main head. Upstream master was
rechecked at `89b692af5b861c19be0add210ed5a9253811ea1e`; retain the
immutable dependency pin. No upstream or dependency changes.

[Adaptive premise selection](adaptive-deduction.md) retains the fixed
certified kernel pool and ranks locally unique category deductions by
incremental actual tree cost (including boundary repair) per inferred
row. Replay, integer provenance, full Gram and independent typed basis
checks remain separate. The signed two-bit injectivity lemma is proved
in Lean. A mathematical argument (not yet formalized in Lean) shows
consistent fixed-pool local closure is order-independent under full
rescanning and fixed width without elimination or a global probe budget.
Adaptive ordering can improve the proof, not enlarge that closure.

The four original controls gave no final-expression improvement over
the fixed pool. Pattern counts (fixed/adaptive/simultaneous):
112/1392/256 for the adder, 112/1264/256 for its permutation,
90/480/24 for the cycle, 192/3136/1024 for the four-input chain.
Final costs fixed/adaptive: 177/177, 177/177, 91/103, 343/343.
The cycle uses two steps instead of three but a worse final expression.
The competing-formula control has equally short a-b=d and c+e=d
premises; the adaptive solver chooses a disjoint union rather than
a generic signature cell (star cost 7 vs 25, final cost 48 vs 62,
pattern tests 56 vs 8). Raw basis also reaches cost 48. A nonempty
kernel with a=d+e leaves two genuinely distinct full-Gram realizations.
No runtime or memory gain established. Record these negative results
and retain the fixed pool and simultaneous controls.

**Next mathematical task (XVIII):** improve actual category-equation
formula synthesis rather than indiscriminately probe more premises.
Start from the competing-formula control, in which the generic
signature construction for a=b+d should be replaceable by the
re-rooted category expression X-Y under the verified binary premise.
Derive necessity and sufficiency, retain the original graph and
boundary semantics, check all inferred edges independently, and
prove the Boolean and repaired graph lemma in Lean where feasible.
Compare against generic signature and disjoint union, and investigate
other compact formulas exposed by certified signed relations, including
nonunit weights, complements or named residuals where justified.
Do not treat arbitrary integer addition as category addition.
Explore whether bounded proof-level lookahead avoids the cycle's
greedy cost regression; use measured pattern counts and actual
expression costs under explicit matched budgets. Partial observation
masks remain open, not an assumed capability. If no further benefit
is found, record the counterexamples. Keep category equations as the
primary subject and lattice geometry as a source of premises.

Maintain the continuous [research and worked examples](../README.md#research-and-worked-examples-for-human-reasoning)
I–XVII list; append XVIII only for a mathematical increment.
Preserve executable docs, tests, proof obligations and security pins.
Use a PR, merge only after exact-head CI, and verify default-branch CI.

## Prior verified checkpoint and original task XVII

Start from main at `a0f8dac18a9d087ec0e558a4571facf8129c018f`
(PR #28, documentation-only). [Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46899776600)
passed for `a5b2185e3cbcd40785512d991405e00c1a26d3e2` on attempt 2,
after retrying a Lean bootstrap HTTP 403. [Post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46900084463)
passed all three jobs on attempt 1. XVI remains the latest mathematical
increment (133 unit tests and 697 doctests per Python version, executable
collections, dependency audit and Lean build). Upstream master was
rechecked at `89b692af5b861c19be0add210ed5a9253811ea1e`; retain the
existing immutable dependency pin. Recheck the live heads and CI at the
start of the next session.

**Presentation:** [Research and worked examples for human reasoning](../README.md#research-and-worked-examples-for-human-reasoning)
is now one continuous numbered collection I–XVI. Append XVII there,
with a descriptive title, human-readable mathematical explanation,
executable documentation and a runnable example module. Do not separate
category-equations-first work from human-readable examples, and do not
count this documentation-only PR as a research increment.

**Next mathematical task (XVII):** adaptive premise selection from a
certified, overcomplete Gram-kernel pool. Read
[kernel deduction](kernel-deduction.md) and
[compositional deduction](compositional-deduction.md) first.
The existing pool mode is fixed-order with rescanning, not adaptive
scoring. Explore currently known neighborhoods, active unknown support,
unique binary decodability and the size/readability of actual category
expressions. Retain all original spanning constraints, check integer
provenance and replay every step, then independently compare the entire
target Gram and verify the typed inclusion using an independent basis.
Keep the original category algebra unchanged.

Compare the new strategy with raw, sparse, fixed-pool, elimination and
simultaneous controls under explicit matched budgets. Include the
permuted adder, cyclic negative control, a larger composed example and
genuinely stalled or inconsistent cases. Report combination and pattern
counts separately from expression costs; do not infer runtime or memory
improvement from counts. Preserve negative results and distinguish
inconclusive search from infeasibility or ambiguity. Add executable
examples, regression tests and relevant Lean lemmas where feasible.
Partial observation masks remain an open follow-on, not an assumed
capability. Update this checkpoint and merge only after exact-head CI.

## Current priority: category equations first

The original category-equations algebra is the primary research subject.
Lattice filtration, exact geometry and typed maps are instruments for
discovering and deriving new category-equation structures, not ends in
themselves. The recent IX–XII work substantially advanced geometric
classification but most of those algorithms compute a filtration first
and only afterward encode it as a graph. That is a useful supporting
result, not yet evidence that category equations can derive the
filtration or that higher-rank geometry improves the equation solver.

Return to the two-way loop: actual category expression -> structural
embedding -> mathematical discovery -> proposed category expression ->
contextual verification -> human-readable derivation. Also investigate
how starting from a category expression and its candidate decompositions
can organize a mathematical proof before metric evaluation. Prioritize
new expressive and deductive capabilities, not merely shorter output.
Do not start another pure lattice classification unless it addresses a
specific demonstrated obstruction in this loop.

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
and equal-slope extensions. These results are supporting tools for the category-equation research.
Recheck CI and dependencies before changes.

## Objective

Continue the research in `kummahiih/python-lattice-filtration-equations`
(main), using `kummahiih/python-category-equations` (master). Inspired by
canonical lattice filtration in Anthropic's lattice research, our goal is
a classical symbolic calculus centered on the original category equations
that helps humans understand, manipulate and derive complex structures,
including lattices. Computational optimization is a
secondary, independently tested goal. Do not equate shorter expressions
with mathematical insight or claim a speedup without measurements.
The original category-equation algebra must remain intact.

## Verified baseline

- PR #22 is merged into main at `b3c8664eb8a88e5a1a6aee3cf177ca9afa06a365`.
  [Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46867345990)
  succeeded for head `8a47c79048ee7a322487a8e3a1551859045a4fa5`.
  Recheck current main and CI; the following older counts are historical.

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

## Next research session: derive category equations with collective geometry

Begin with [the graph-to-lattice design](structure-aware-symbolic-solver.md),
[equality saturation](equality-saturation.md), [the certified bridge](certified-transformation.md),
[collective relations](collective-relations.md), and [typed symbolic maps](symbolic-transformations.md).
Read the actual upstream implementation, research candidates.py, saturation.py,
egraph.py, semantics.py, collective.py and tests before writing code.
The current graph lattice gate considers only rank-two row neighborhoods;
its proposals are a subset of direct pairwise intersections. The newer
collective and A2 examples do not yet change that candidate generator.

### First experiment: higher-order relation to actual category rewrite

Start from real category expressions constructed using from_operator,
rather than choosing an arbitrary Gram and wrapping its answer in C.
Build a small reproducible family of binary adjacency patterns with
three or more interacting row neighborhoods, including shared motifs,
collective signed dependencies, and adversarial false positives.
Derive the exact Gram from those terms. Investigate whether a collective
short relation or a certified higher-rank block can identify a useful
factorization or decomposition that the current pairwise candidate
generator cannot propose directly. For example, a short relation
e1+e2-e3-e4 is a hypothesis about collective neighborhoods, not a
graph identity. Work out the corresponding incidence patterns and
prove the proposed rewrite separately. Do not assume arbitrary A2
tensor metrics arise from binary adjacency embeddings.

Construct candidates from actual upstream C, I, O, +, * and - terms.
Keep explicit residual terms and restore both exposed interfaces.
Check contextual equality of every complete proposal, including
literal I/O behavior and connector identity. Reject false positives
without changing semantics. If useful, add an opt-in collective
candidate mode or rule, preserving existing defaults and controls.
The lattice method need not outperform direct combinatorial discovery;
a negative result or a simpler direct rule is valuable when documented.

### Second experiment: category equations as a derivation language

Use a concrete lattice decomposition or quotient tower to express
alternative derivations as real category terms before the final
metric calculation. Let graph reasoning expose candidate paths,
intermediate stages or repeated structure. Carry typed map and metric
certificates alongside the graph; explicitly distinguish path
incidence from equality of composed maps and geometric isometry.
Investigate a reusable bridge that maps a valid graph-derived candidate
to independently checked typed pullback/quotient identities. Do not
reinterpret original graph addition as linear addition, multiplication
as matrix composition, or literal I/O as typed identity/zero.

### Acceptance for the next increment

- At least one executable worked example starts from a genuine
  category equation and ends with a checked derivation or an explicit
  counterexample explaining why the proposed geometric rule fails.
  Merely encoding an already computed filtration is not sufficient.
- Show the original expression, intermediate expressions, geometric
  certificate, proposed rewrite, residual/boundary repair, and checked
  result. Explain the structural insight for humans.
- Compare upstream elementary and opt-in structural search, ordinary
  saturation, direct intersection/combinatorial control, and the new
  geometry-guided variant at matched budgets when applicable. Report
  candidate counts, verified results, final costs, negative controls
  and, if claiming efficiency, measured runtime/memory. Distinguish
  candidate generation from full search and from global optimality.
- Add executable Markdown, regression tests for literal I/O and
  exposed endpoints, an example module, and a Lean bridge theorem
  where feasible. State all premises and the boundary of each proof.
  Preserve existing tests, dependency/security pins and toolchain.
- Prefer changes in the research repo; change upstream only for a
  demonstrated generic category-equation deficiency. No breaking
  semantics, no new dependencies without review, no package releases.
- Update this continuation prompt with the actual outcome and open
  questions. Open a PR and merge only after exact-head CI succeeds.

The rank-six classification via rotation/duality and exact rank-three
minimum certificates remain legitimate future mathematical directions.
Defer them until a specific category-equation experiment needs them;
they are not the next standalone objective. The XII certifier remains
available for supplied rank-two/four tensor quotients, with tied blocks
merged only by the extension theorem. A failed search is never a
semistability proof.

## XIII checkpoint: collective graph incidence (proposed increment)

PR #23 was merged at 8ca50518aff1adb72791825162315eb16eb3351e after
exact-head CI 46871798869 passed Python 3.10/3.12 and Lean. The new
[graph relations experiment](graph-relations.md) begins with a real four-row
category equation. Balanced exact cancellation constrains column signatures
to cross pairs or all four; the joint rewrite is checked with residual
stars and repaired boundaries. Direct column grouping achieves the same
result and handles nonzero residuals where the geometric gate fails.
A typed primitive-line quotient uses independent pivot elimination and
adapted-basis composition. This is not a canonical-filtration proof.

The local environment could not clone GitHub or run Lean. The first PR #24 head 785a9167e9a343ed254632f5aa98c4431014d762 passed
105 unit tests on 3.12 and Lean, but failed a doctest on group ordering
(CI 46872952927). Corrected signature ordering and added opt-in matched
saturation modes, a common-column and missing-edge regression, and a
finite graph edge/boundary theorem. Recheck exact-head CI before merge;
check logs for actual counts and control costs.
No dependency or upstream changes were made. Next: inspect actual CI,
expand exhaustive Python incidence and boundary controls, explore
nonunit coefficients and partial residual corrections, and compare
new saturation modes against direct grouping.
Try graph-derived multi-stage quotient towers and a full finite-graph Lean
bridge; preserve separate typed and geometric semantics. Do not treat
short expression length or the exact relation as proof of a speedup.

### Observed XIII controls and proof revision

Both Python CI jobs on PR #24 head 42c9647cf7f48a7dad2d8e85776d92a7787e7217
(run 46873331173) passed 107 unit tests, all doctests and the executable
collections. Both upstream 20-expansion searches retained tree cost 35.
Under two saturation rounds and 500 enodes, plain/intersection/lattice
retained 35; grouping and collective reached 27. Proposals/enodes were
59/32, 142/103, 59/32, 108/70, 81/54 respectively. All verified;
no rejected rewrite proposals. Near-relation root gate rejected all
three tested signs. No runtime claim. The Lean graph-bridge proof hit
a deterministic heartbeat timeout on that head, so the final proof
attempt uses the six already-proved Boolean signatures directly.
Verify the newest head, not this historical Python-only result, before
merging; no proof failure may be ignored.

## XIV checkpoint: deduction, not merely rewriting

XIII was merged as PR #24 at 348a30b3334172b398f7466731bbd8a6c212bb1f.
Exact-head CI 46873642225 on 6dfa5e7767a8df8c674064b3c89e79e4a8bcbdd7
passed 107 tests, 578 doctests per Python version, all examples and six
Lean modules. Post-merge 46873852722 passed on retry after an HTTP 403
in Lean bootstrap. Upstream master remains 89b692af5b861c19be0add210ed5a9253811ea1e.

[XIV](graph-completion.md) asks for missing edges under independently
specified constraints. For binary a+b=c+d, d is uniquely determined
iff A intersection B is contained in C and C in A union B. Its actual
category expression on re-rooted row stars P,Q,R is ((P+Q)-R)+(P-(P-Q)),
with explicit interface repair. This is completion, not graph equality
with the input. The direct exact integer solver supports multiple unknown
rows, nonunit coefficients, named signed residuals and exact counts of
constraint solutions by column independence. Ambiguous or infeasible
instances return no result. A supplied Gram gives kernel constraints;
known principal block and entire reconstructed Gram are checked. If
kernel constraints are insufficient, full-Gram feasibility is inconclusive.
Typed pullback checks use the residual squared norm independently.
The explicit labeled frame handles zero rows and columns; it does not
silently change the existing embedding or its semantics.

Recheck exact-head CI before merge. Local network and Lean are unavailable;
new Python/Lean checks must run in CI. No dependencies or upstream changes.
Next: exploit systems of relations without enumerating every unknown bit
pattern, use integer/Boolean elimination and expose the deduction proof
as an ordered sequence of actual category terms. Investigate when a
rank-deficient Gram determines missing row blocks uniquely, prove the
known-span criterion, and compare with ambiguous full-Gram examples.
Consider graph-derived quotient towers driven by multiple independent
relations, and partial observations with explicit masks rather than
silently treating missing edges as absent. Keep geometric constraints
independent of graph equality and do not claim a runtime speedup from
combinatorial counts. Preserve prior XIII matched saturation controls.

### XIV additional result: binary carries

First PR #25 head 3e7c859760224fbf490939fe6bf78f16358b09c7 (CI 46879252145)
passed 114 unit tests, 609 doctests and the executable example on Python
3.12; Lean passed. The experiment recovered a row by 24 per-column
patterns vs 4096 global assignments (not a runtime benchmark). The new
head additionally proves the known-span rank identity mathematically
and checks exact ranks in Python. If H=G-rI is PSD of rank R, the known
principal block has rank S and u rows are unknown, the projected
kernel-constraint rank is u-(R-S). Full column rank iff R=S, but this
is not necessary for binary uniqueness: a+b=d+2e uniquely determines
d=XOR(a,b), e=AND(a,b), with rank(H)=3, known rank=2, projected rank=1.
The category expressions for the new stars use actual re-rooted C,+,-
and boundary repair; Lean proves the binary carry identity. A changed
Gram with the same kernel and known block gives a unique kernel candidate
but fails full Gram verification. Verify the newest PR head before merge.
Next investigate symbolic elimination using these weighted relations,
known-span direct linear deduction vs constrained binary decoding,
and how to compose multiple such deductions into a human-readable
category proof. Do not equate kernel ambiguity with full-Gram ambiguity.

## XV checkpoint: compositional deduction example batch

XIV was merged as PR #25 at 46e1ea47546b01cb4f56e5049f277cb165b576d2.
Exact-head CI 46879777635 on 9115bb14a876f84f39a61260402a12c140f20f5c
passed 115 tests and 620 doctests per Python version, all examples,
dependency audit and six Lean modules. Post-merge 46879966404 passed.
Upstream remains unchanged at 89b692af5b861c19be0add210ed5a9253811ea1e.

[XV](compositional-deduction.md) introduces ordered local deductions
from actual partial category terms and supplied integral premises. Each
step records a checked local completion, actual inferred stars, raw
addition, boundary repair, and integral linear-combination provenance.
Recognizes carry, balanced, copy and disjoint-union formulas; general
local decoding constructs Boolean signature cells with C,+,- from
known neighborhoods and residual classes. The full adder uses two
carry deductions and a disjoint union, revealing parity and majority.
The optional exact elimination fallback resolves a cyclic system,
while local-only stalls; incomplete search is not proof of ambiguity.
The independent simultaneous solver verifies the batch's expected
counts and completed terms. A joint typed pullback uses T G T^T =
E E^T + r T T^T, with independent relation rows. No filtration claim.
The nine-example batch includes contradiction after a forced prefix,
ambiguous and width-limited cases, empty inferred rows, named residuals,
and a ten-step chain. Lean proves composed adder, cyclic elimination
and repaired-addition composition. Check exact-head CI before merge.

Next: investigate how to discover short, useful deduction premises
from a specified Gram without assuming a human-friendly kernel basis;
seek sparse integer combinations that expose carries and balanced
relations. Compare kernel basis selection, elimination and direct
simultaneous decoding under stated budgets. Extend to partially
observed rows with explicit masks and independently check all full-Gram
constraints. No runtime/memory improvement is established by pattern
counts. Preserve completion vs equality rewriting, typed vs geometric
semantics, existing tests and immutable dependencies.

First PR #26 head 321e9ce7ce83aab426bbcb50af5d0289e1581d79
(CI 46893172921) exposed a scheduler bug: filling the last unknown
row could bypass the final consistency scan. Three regression failures
included the late contradiction and exhaustive single-column cycles.
Fixed by restarting the original-premise scan after every progress step,
including the last. Strengthened the provenance check and the residual
elimination regression. Lean's graph equality transport was also
corrected after a rewrite tactic failed. Keep these tests; verify the
updated exact head, not the failed initial attempt.

## XVI checkpoint: automatic premise discovery

XV merged as PR #26 at ba42e36d8423c567dc906d8a5ea9b7757ec9eb56.
Exact-head 519fb8c15f695aaea6b4f3dfdad059ad7f974df2 CI 46893431180
passed 124 tests and 662 doctests per Python version, all examples,
Lean and the dependency audit. Post-merge 46893667759 passed.
Upstream remains 89b692af5b861c19be0add210ed5a9253811ea1e.

[XVI](kernel-deduction.md) discovers premises from the exact rational
kernel of an independently supplied regularized Gram, searches bounded
integer combinations and primitive-normalizes them with signed divisor
provenance. Each candidate checks Hc=0 and the exact norm; the greedy
support/length basis is checked to span the rational kernel, not claimed
an integral lattice basis. The original adder raw basis yields two
carries and a signature step; the sparse basis should recover the
carry union, yielding the human-readable three-step program. A row
permutation makes the raw local-width-two basis stall; radius-two
sparse selection recovers the carries, radius one may produce an
alternative derivation. The cyclic example is a negative control:
sparse support can remove the easily scheduled elimination relations.
Eight executable examples compare raw/sparse, simultaneous decoding
and raw+elimination on selected cases. Full Gram recomputation and typed
pullback remain independent checks; nonverified graphs are withheld.
Lean proves recovery of the carry-union premise and its converse.
Check newest exact-head CI before merge and record actual results.

Next: investigate adaptive choice from an overcomplete kernel pool,
selecting relations by currently known neighborhoods, local width,
unique binary decoding and compact actual category expressions rather
than solely static support. Retain the raw spanning constraints and
verify the entire target Gram; distinguish redundant premise sets from
independent relation sublattices. Compare adaptive vs static selection
on permuted adders, cycles, larger composed examples and genuinely
stalled cases. No runtime/memory or shortest-vector claim without
measurements/proof. Partial observation masks remain open. No upstream
or dependency changes.

First PR #27 head 2a276c748e9b3f08655b66b89dba0f3c57450a38
(CI 46897788249) passed Lean, and 131 of 132 Python 3.12 unit tests.
The cyclic test compared separate connector instances created by two
calls to the example factory; contextual equality correctly rejected
that comparison. Fixed the test to reuse the same term and connector.
Added a fixed overcomplete pool control (all certified candidates,
rescan after each step) to retain both sparse and raw premises. The
pool's typed metric uses an independent basis, not the redundant
constraint Gram. Verify the newest exact head, not the first run.

### XVI verified outcome and presentation convention

PR #27 merged at 746c78a65e3e7a30ea5ea784a9fe1f4eb0e01149 after
exact-head ceaea68ad189aedd36147597d63f3b80e4ba6864 CI 46898134918
passed on attempt 2 (Lean bootstrap HTTP 403 retried without source
changes). Both Python versions passed 133 unit tests, 697 doctests,
all executable examples and the audit. Lean passed. Post-merge CI
46898458151 passed all three jobs. Both Python jobs reported local
raw/sparse/pool patterns 80/112/112 for the adder, stalled/112/112
for the permuted adder, and 18/stalled/90 for the cyclic system.
Raw+elimination solved the permuted adder in 80 patterns. Each sparse
search examined 56 combinations and retained 49 distinct vectors.
Simultaneous controls used 256/256/24 patterns. No runtime claim.

Maintain one continuous README list of research and worked examples for
human reasoning (I–XVI and future increments), rather than separating
category-equations-first research from the earlier example collections.
Each new increment should have one numbered entry with its human-readable
executable documentation, scope and runnable example module. Keep the
category algebra central and retain distinct mathematical verification
obligations; a unified navigation list does not imply identical methods.
