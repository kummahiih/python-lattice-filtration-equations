# Corpus A audit: A04–A08 thresholds and characterization

Pinned Paper 1, printed pp. 53 and 56–59. This audit matches the
numbered target obligations to their written proofs and tests a shared
rewrite. It does not certify complete equivalent presentations or
measure length.

| Audit unit | Obligations and sharp boundary | Existing written support |
| --- | --- | --- |
| A04 · 10.7(a,b) | Finiteness of upper level sets of H_t, Index eliminates nonsaturated maximizers; choose maximum rank among maximizers, not uniqueness of a maximizer; derive lower slope of the term and strict upper slope of its quotient by Additivity; contain every admissible Y (possibly nonsaturated) and lie in every admissible saturated B, then largest-maximizer result and uniqueness | XXXIX. The frozen projection arrows for strict and weak examples coincide, so shape alone does not force vanishing. |
| A05 · 10.7(c) | Restrict map to M ≥t and project to target quotient at t−c; compare each local norm using inclusion plus orthogonal projection; use 10.6 or the shared image lemma; order in t, isometric functoriality and reverse inclusion by inverse (the identity may use shift zero even when the thresholds differ) | XL. Track signs of the shift, and zero-map treatment without finite log of zero. |
| A05 · 10.7(d) | For two terms, upper bound: choose t above both component maxima, project M ≥t to M/A (zero), then regard it inside A (zero). Lower bound: kill A in target quotient M/M ≥t, descend to M/A, keep the map surjective and contracting, then force target zero. Induct over the full chain | XL. Descending via a presented section gives an optional exact check, not an assumption of an isometric splitting. Alternatively deduce lower from upper and both dual quotient isometries, but count those additional references equally. |
| A06 · 10.8(a,b) | Monotonicity and strict rank growth give finite chain and two endpoints; intervals partition the real line with lower endpoint excluded. Adjacent endpoints meet, giving (10.3) and mutual equality in quotient slope sandwich. Preserve µ(0)=+∞ and µ(s+1)=−∞, and all three equivalent endpoints | XLI. A changed endpoint convention changes terms at a slope and is not a notation-only rewrite. |
| A06 · 10.8(c) and Characterization | Uniqueness by threshold tests using 10.7(d). Vertex proof: rightmost maximizer on a supporting face, then expose a single vertex and use equal rank plus saturation to get uniqueness. Reverse annihilators; semistable quotient metrics and sign reversal. For interval subquotients use quotient metric transitivity, not just chain containment | XLI and XXXIII. A point on a flat face need not be a vertex; the right-end rule is essential. |
| A07 · 10.9 | Least concave majorant (piecewise linear over rank); rank-multiplicity convention for successive slopes; extrema and exponentiated normalized determinant identities, not merely the multiset of slopes | XLI. Distinguish the sign convention and larger/smaller cut. |
| A08 · 10.1 | Zero case separately; specialize to O=Z. Isometry preserves each term. In module case use field-enforced rank divisibility, module saturation and quotient inheritance; first term contains every minimizer of normalized determinant, then transfer to each interval quotient. Include all claims of 10.1 not only the often-used existence statement | XLII. Keep Fig. 10.1 as fixture with exact determinant/degree conversions. |

## Same-premise rewrite opportunity: typed quotient vanishing

Use the A03 nonzero-map estimate separately for each proof. To test
whether a typed map lands in a saturated B, its composite with the
orthogonal quotient projection M→M/B must be zero. Required
geometry: restricted inclusion and orthogonal projection give local
operator norm at most one; a nonzero composite is therefore subject
to the scaled source minimum/target maximum bound. If a map kills a
saturated A, its unique induced map on the quotient preserves the
original composite norm via the orthogonal quotient realization.
If the original map was surjective, so is the induced map. These
are common theorem hypotheses and apply in both lanes.

Clean conventional candidate: name the above one typed lemma, cite
it for the containment cases and the two-step chain proof. State the
difference between checking zero and proving surjectivity (the
latter turns zero-map into zero target). For threshold functoriality
compose restriction, map, and projection and evaluate the sum of
log norm bounds; if a composite is zero it already lands in the
target without applying the estimate.

Category candidate: build the contextual shortcut on the frozen
typed graph of inclusion, map and projection. The residual used in
XL finds the missing Q→T interface when Q is given by a quotient.
When an integral section is supplied, h∘s is a candidate; checking
(h∘s)∘q=h both validates descent and makes it independent of the
section. Do not impose the integral section or finite frame as an
extra premise on the general theorem; use a lattice quotient and
unique descent there. The exact negative control rejects a
same-shaped graph when h is nonzero on the kernel. A shorter ordinary
composition checks the same equality in the small example. Charge
the graph operators, actual identity laws and type validation if
using this rewrite, and compare the entire composed block, not
just the shortcut.

For 10.8–10.9 a separate shared abstraction is the exposed-rightmost
face rule for the upper envelope. At each integer rank its highest degree is attained
by Finiteness. The finitely many rank maxima suffice to construct the
upper envelope without enumerating all saturated submodules. The
rightmost rule uses rank and degree plus ties; a
quotient-vanishing graph does not infer a polygon being concave.
For A08 the recurring quotient inherited filtration validates the
induction; retain the proof of this before reusing the rank-one
or minimal determinant characterization.

## Order and scope controls

Printed 10.7 uses maximal-rank optimizer and slope vanishing.
Upstream Lean relocates uniqueness through rank modularity and
degree supermodularity from 10.10(a). Keep dependency DAGs for
both; the alternative cannot take both conclusions for free.
For 10.7(c) neither a score-maximizer argument nor that abstract
meet/join route replaces the norm shift for a general map. Before
scoring, fix how these alternative prereqs are counted.

Source spans: 10.7 pp. 56–57 (including all four clauses), 10.8
pp. 57–58, 10.9 pp. 58–59, and 10.1 statement p. 53/proof p. 59.
No codec run on these proof drafts. Next: audit A09–A11, then
check the four complete proof streams and freeze the transcription and
decoder. The selected obligations do not depend on the result.

## Factoring a map: executable shared obligation

Fix a saturated inclusion into $M$, its quotient $q:M\to Q$ and
a map $h:M\to T$. Killing the kernel is equivalent to constancy on
fibres, by applying linearity to the difference of two lifts.
For any section $s$ of $q$, the conventional witness is $g=h\circ s$.
Indeed $q(s(q(x)))=q(x)$, so fibre constancy gives $g(q(x))=h(x)$.
Surjectivity of $q$ then makes $g$ unique. If $h$ is surjective, for
each $y$ choose $x$ with $h(x)=y$; then $g(q(x))=y$. The statement
about the norm comes instead from the orthogonal lift at each
place, not from an integral section or from graph topology.

Here a fixed skew Gram matrix lets either method find the same quotient
arrow. The second section is not the first and both produce the same
map. The category expression deduces a missing *edge* in the frozen
skeleton; the witness for the *map* is still a typed composition.
The hybrid should keep ordinary descent and the common norm and slope
deductions unless a surrounding graph yields a separate reusable result.

>>> from lattice_filtration_equations.slope_shift_chain import descend
>>> from lattice_filtration_equations.transformations import Lattice, LatticeMap, prefix_quotient
>>> m = Lattice("M", ((5, 1), (1, 1)))
>>> quotient = prefix_quotient(m, 1, "Q")
>>> q = quotient.map
>>> t = Lattice("T", q.target.gram)
>>> h = LatticeMap(m, t, ((0, 1),))
>>> s0 = LatticeMap(q.target, m, ((0,), (1,)))
>>> s1 = LatticeMap(q.target, m, ((1,), (1,)))
>>> descend(q, h, s0) == s1.then(h) == descend(q, h, s1)
True
>>> q.then(s0.then(h)) == h and quotient.verify()
True

The residual sees the same shape when $h$ fails on the kernel.
Here even the explicit composition fails the factorization equation:

>>> bad = LatticeMap(m, t, ((1, 1),))
>>> q.then(s0.then(bad)) == bad
False
>>> descend(q, bad, s0)
Traceback (most recent call last):
...
ValueError: Map does not descend: it does not kill the quotient kernel

Nor does a zero factor alone imply a zero target. In this example the
quotient map is still surjective, but $h$ and the induced map are not;
the module $T$ has a nonzero coordinate.

>>> z = LatticeMap(m, t, ((0, 0),))
>>> q.then(descend(q, z, s0)) == z and descend(q, z, s1).matrix == ((0,),)
True
>>> len(t.gram)
1

Local Lean composes fibre constancy with the section identity to
construct the comparison map and transfer surjectivity from $h$.
The earlier uniqueness and slope-vanishing lemmas then apply where
their premises are supplied. These theorems do not construct the
quotient lattice or prove its norm bound.

## Obligation and dependency checkpoints

- A04: the Finiteness argument works on each rank separately, since
  the threshold subtracts a constant within that rank. For any one
  attained score, only finitely many saturated lattices are at or above it,
  taking the cutoff strictly below if needed. The zero lattice is a
  saturated candidate. A maximum among saturated lattices is global:
  the score of any nonsaturated lattice strictly improves by Index
  on passing to its saturation.
  In A05 the lower chain argument needs *both* kernel killing and
  surjectivity of the induced map. The upper direction takes an
  arbitrary threshold strictly above both maxima and so gives the
  non-strict bound on the maxima.
- A06 and A07: use order, integer ranks, and the interval partition
  first; no polygon criterion is needed to show semistability. Use
  A04 to expose vertices, not A09 or A10, so importing the
  supermodular alternative into A04 does not silently create a loop.
  The signs for determinant increments are negative exponentials
  of slopes; include the extremal identities, including the last
  determinant parameter, rather than only sortedness.
- A08: keep the rank-zero result, determinant/degree conversion, and
  module invariance under the distinguished isometry. Over the field
  this invariance gives a vector subspace over the module field:
  $K$ is generated by the distinguished action. Integral saturation
  identifies the lattice term with the intersection with its rational
  span; together with the stable action this gives the module term.
  The number of strict steps is at most the module rank. Iterating
  the largest-minimizer claim uses the interval-quotient identification
  in A06. Charge the definitions actually used from Section 9.3,
  but not the diagrammatic data of the Section 10.2 fixture.

The source spans and upstream declaration names are recorded in the
[proof index](source-proof-index.md). The independently verified
geometric prerequisites stay with the [existing threshold and chain
proofs](slope-shift-chain-translation.md); the new finite check is not
a substitute for them.
