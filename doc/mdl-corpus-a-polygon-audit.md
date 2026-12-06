# Corpus A audit: A09–A11 parallelogram and polygon recovery

Pinned Paper 1 pp. 59–60. This is a scope and dependency walk,
not a length result or a substitute for complete matched proof lanes.

| Unit | Obligations and controls | Source-grounded chapters |
| --- | --- | --- |
| A09 · 10.10(a) | For saturated W,W′ distinguish the actual sum, its saturation Y, and the intersection. W⊆W′ gives equality. Otherwise W/(W∩W′)→Y/W′ is injective of equal rank with norm at most one; apply Images, Index and Additivity in that order. Do not equate the algebraic quotient with an isometry. | XXXI. Metric quotient and index examples; count the same exact inequalities as in A02. |
| A09 · 10.10(b) | Write the line M∩Ex as a·x with a containing O. Then absolute ideal norm ≤1; use 10.4 with the minus sign on the log of the vector norm. The ideal term is $-\ln(\mathrm{Nm}(\mathfrak a))/[E:\mathbf Q]$ and is nonnegative. Do not replace saturation by the cyclic submodule, where equality with the vector log holds. | XXXI; compare the independent C-side result of 15.5(b), which does not enter A. |
| A10 · 10.11 | u concave and dominating d_M at integer ranks ⇒ u≥p_M. Strict inequality implies a strict polygon corner at rank g; uniqueness of a *sublattice* requires the extra parallelogram contradiction. A distinct rank-g competitor has intersection rank g−c with c≥1 and saturated sum rank g+c; concavity bounds p(g−c)+p(g+c) by adjacent ranks. Keep g interior and both degrees. | XXXVI. Use same numerical tests with identical mean/degree normalization in all lanes. |
| A11 · 10.12 | Candidate set finite, saturated, and includes both endpoints; p_W is least discrete-concave majorant, shares endpoints and lies below p_M; if set consists of canonical terms, obtain piecewise linear interpolation. Do not assume a chain for arbitrary W. | XXXVII. |
| A11 · 10.13 | From p_M−η≤p_W≤p_M and strict neighboring slope gap >2η, p_W has a strict corner at g. If no input witness touches it at rank g, lower only ordinate g by a sufficiently small positive amount, preserving concavity and constraints. Use found degree and u=p_M in 10.11, then rank uniqueness of terms. | XXXVII. Threshold equality does not imply recovery. A plotted point at rank g alone is not a touching witness. |

## Same-premise rewrite opportunity: strict corners and witnesses

Separate two lemmas shared by any lane. First, for discrete concave p,
the symmetric pair sum c↦p(g−c)+p(g+c) is nonincreasing for
integer c≥1 within both endpoints: expand one step as a difference
of successive slopes in their proper order. Second, a strict interior
corner of the least concave majorant of finite listed constraints
must touch a constraint at its rank: if not, lower only its ordinate
by ε>0 smaller than the available positive gap/slack (one half of
the positive concavity slack for safety). The neighboring concavity
conditions weakly improve on lowering that ordinate, and all others
are unchanged. Both lemmas apply to arbitrary finite candidate sets
where their precise hypotheses hold.

Conventional candidate extracts these lemmas once and invokes the
already-counted Images/Index comparison in A09 and the strict corner
criterion in A11. Category-equation candidate can remove an already
known jump range from a given witness graph and retain candidates at
the correct rank, but a graph of ranks does not supply the numeric
majorant or matching degree. Unless a residual derives a new
relation from exact certificates under the same premises, the hybrid
should keep convexity and rank/degree comparisons conventional.
Use the equality counterexample at gap 2η and a same-support degree
control as diagnostic tests; neither is included in primary length
unless used to discharge a mathematical obligation.

Keep printed p. 59 and p. 60 proof ranges and all reused assumptions
in the source-lane manifest. The neighboring Section 11 application
paragraph is not an A proof obligation. No scores computed.

## Shared arithmetic bridge: error, witness, canonical term

Let $p$ be the true profile, $q$ the finite candidate profile, $g$ a
proper rank and $S=p(g-1)+p(g+1)$. Once the declared gap satisfies
$S+2\eta\lt 2p(g)$ and $p(g)\le q(g)+\eta$, we have $S\lt 2q(g)$.
The catalog must have an attaining witness at that rank, by leastness
and the strict corner; no inference from the rank-only incidence graph.
Let $W$ be that witness and $Y$ the canonical term at $g$. Their scalar
ledger is
$2\deg W\le\deg W+\deg Y\le D\le O\le S\lt 2q(g)=2\deg W$
if $W$ and $Y$ are distinct. Here $D$ is the sum of degrees of their
intersection and saturated sum, and $O$ is the corresponding outer
polygon cap. It follows that every genuine attaining witness is $Y$;
multiple input rows could still represent that same sublattice.

For the local Lean composition, take $w=q$, $w\le\mathrm{stage}$,
the distinct-competitor ledger specified by
`strict_corner_excludes_competitor`, the center error premise and
the true gap. The proof reuses `corner_survives_error` and the competitor
theorem with both inner and cap equal to $S$. This checks the
arithmetic connection between 10.11 and 10.13. It does not assert
that $q$ is least, that a witness exists or that the geometry
supplies the competing ledger. Keep `lower_unattained_corner`
separate to expose that extra leastness argument.

Exact fixture independent of log rounding: the profile
$(0,0,-4,-10)$ over supplied additive degrees, with only $(0,0)$,
$(1,0)$ and $(3,-10)$ listed, has $q(2)=-5$. Thus the gap at rank
two is exactly $2\eta=2$ for $\eta=1$, and the recovery theorem must
not report rank two. Add a row $(2,-4)$ and use $\eta=0$; both strict
corners now attain and only the new row witnesses rank two.
As the degree control, replace that row by $(2,-5)$; the same rank
support remains but zero error cannot certify recovery. These are
finite profile checks, not new linear lattices or mathematical
certificates of the supplied profile.

>>> from lattice_filtration_equations.slope_candidate_polygon import candidate_polygon, recover_large_gap
>>> p = (0, 0, -4, -10)
>>> base = ((0, 0), (1, 0), (3, -10))
>>> recover_large_gap(p, base, 1)
((1, 1),)
>>> same_ranks = base + ((2, -5),)
>>> witness = base + ((2, -4),)
>>> tuple(g for g, _ in same_ranks) == tuple(g for g, _ in witness)
True
>>> candidate_polygon(3, same_ranks).values[2], candidate_polygon(3, witness).values[2]
(Fraction(-5, 1), Fraction(-4, 1))
>>> recover_large_gap(p, witness, 0)
((1, 1), (2, 3))
>>> recover_large_gap(p, same_ranks, 0)
Traceback (most recent call last):
...
ValueError: Candidate polygon does not satisfy the error bound

## Audit closure, not equivalence closure

This completes the first source-obligation pass over the fixed A01–A11
target inventory. Before measuring, prepare and read all four complete
deductions against those obligations and list, by stable ID, common and
lane-specific dependencies. Definitions 10.9 and 10.12 remain distinct:
the full lattice profile and its finite candidate approximation supply
different information. Do not repair a partial proof by silently treating
a graph, a finite test or an upstream theorem name as a certificate.
Freeze the four inputs and their interpretation before inspecting sizes.

The Euclidean opening paragraph on printed p. 53 applies to
nonsaturated inputs and the **actual** sum. A quotient by an
unsaturated intersection can have torsion, so the abstract
group isomorphism $W/(W\cap W')\simeq(W+W')/W'$ need not compare
metric lattice quotients. Put $J=W\cap W'$ and $K=W+W'$.
Use $J_0=W\cap\mathrm{span}(W')$ and
$X_0=K\cap\mathrm{span}(W')$, the saturations of $J$ in $W$ and
of $W'$ in $K$, respectively. Here
$\mathrm{span}(J)=\mathrm{span}(W)\cap\mathrm{span}(W')$
because these are rational subspaces for the ambient lattice.
Writing elements of $X_0$ as $w+w'$ gives
$J_0/J\simeq X_0/W'$ and hence equal indices. The map
$W/J_0\to K/X_0$ is now an algebraic bijection of genuine lattice
quotients, contracting by the orthogonal lift and projection.
Apply Images and Additivity, and use Index to subtract the same
log index from $\deg J_0$ to $\deg J$ as from $\deg X_0$ to
$\deg W'$. Thus $\deg W+\deg W'\le\deg J+\deg K$, proving
the printed inequality by the degree sign convention. If the
quotients are zero their degrees are identical without using Images.
Keep this unnumbered bridge separate from the saturated
parallelogram used in A10.

For a concrete control in standard $\mathbb Z^3$, take
$W=\mathbb Z e_1+\mathbb Z(e_2+e_3)$ and
$W'=2\mathbb Z e_1+\mathbb Z e_2$. Their sum is $\mathbb Z^3$;
their intersection is $2\mathbb Z e_1$, not primitive in $W$.
Here $J_0=\mathbb Z e_1$ and $X_0=\mathbb Z e_1+\mathbb Z e_2$,
and both indices are two. The quotient squared covolumes are
two (before projection) and one (after projection):

>>> from lattice_filtration_equations.transformations import Lattice
>>> w = Lattice("W", ((1, 0), (0, 2)))
>>> x = Lattice("W-prime", ((4, 0), (0, 1)))
>>> j = Lattice("J", ((4,),))
>>> k = Lattice("K", ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
>>> j.det_squared * k.det_squared, w.det_squared * x.det_squared
(Fraction(4, 1), Fraction(8, 1))
>>> j0 = Lattice("J0", ((1,),))
>>> x0 = Lattice("X0", ((1, 0), (0, 1)))
>>> j.det_squared / j0.det_squared == x.det_squared / x0.det_squared == 4
True

This demonstrates the equal finite-index correction and strict
product inequality on supplied Gram data. It does not derive
the actual intersection or index from Gram matrices alone. The
local Lean ledger checks the cancellation once the two indices,
metric bound and additive identities are supplied.
