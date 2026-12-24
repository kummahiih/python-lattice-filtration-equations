# DSP IV — Which category-equation rewrites are arithmetically possible?

[Sampled systems](examples/sampled-systems.md) · [DSP III](stream-equations.md) · [Sources and comparison](arithmetic-rewrite-neighbors.md) · [Lean scope](../lean/README.md#dsp-iv--arithmetic-rewrites)

Two equations can give the same external signal for every input and
still forbid a change of implementation. Even when their state map
is integral at both ends, it can be impossible to carry the prescribed
state through any sequence of elementary exchanges. We will solve
that distinction for labelled normalized first-order sections, including
an exact obstruction, a necessary detour and a local-to-global theorem
for **sums of domains**, not for routes.

## 1. What is being rewritten?

Fix rational poles $a_i\ne0,1$, a common clock, one rational input,
post-update state coordinates and the last section as output. The state
at a rewrite is arbitrary; zero prehistory is a separate restriction.
The stage labelled $i$ realizes $y=a_iDy+(1-a_i)x$. Use the actual
[connection terms](filter-equations.md#11-connection-algebra-and-a-separate-interpretation)
and gate tables of DSP II. Labels remain distinct even if poles agree.

Put $o_i=a_i/(1-a_i)$. For a proper subset $S$ of the labels let

```math
r_S(z)=\prod_{j\in S}(1+o_j z).
```

Row $i$ of $P_\sigma$ is the coefficient vector of the suffix after
position $i$ in order $\sigma$, padded to length $n$. These rows have
distinct degrees from $n-1$ to zero and nonzero leading coefficients.
The matrix is invertible. Write a state as $x=P_\sigma w$, with $w$ a
common rational chart coordinate. If adjacent labels $a,b$ (here denoting
their odds) have a suffix polynomial $r$ after them, the two affected
rows are $u=r(1+bz)$ and $v=r$. After exchange they become
$r(1+az)=v+(a/b)(u-v)$ and $v$. This identity holds coefficientwise
and on every state. The [DSP II forced swap](filter-equations.md#32-the-state-map-is-forced)
intertwines the clocked update and preserves the last reading. Thus the
state transport and composition law are

```math
M_{\tau,\sigma}=P_\tau P_\sigma^{-1},\qquad
M_{\upsilon,\tau} M_{\tau,\sigma}=M_{\upsilon,\sigma}.
```

This is not an upstream graph identity asserting linear algebra.
It follows from the separately supplied signal semantics and exact
commuting squares. In particular any word of adjacent swaps has the
same rational transport as another word with the same endpoints.

```pycon
>>> from fractions import Fraction as F
>>> from sympy import Matrix, eye
>>> from lattice_filtration_equations.arithmetic_rewrites import ArithmeticRewrites
>>> from lattice_filtration_equations.semantics import context_equal
>>> p = ArithmeticRewrites((F(2,3), F(3,4), F(10,11)))
>>> s, t = p.start, (2,1,0)
>>> source, target = p.equation(s), p.equation(t)
>>> context_equal(source.term, target.term), source.gates == target.gates
(True, False)
>>> source.run({"x": (12, 7)})[source.outputs[0]] == target.run({"x": (12, 7)})[target.outputs[0]]
True

```

The two terms have the same edges and exposed interfaces in this
positional naming convention. The gate tables differ. In the actual
upstream library `+` is set union, `-` is discard, and `*` joins exposed
ports completely; no operation on state lattices is implied. This
example is a negative control for any solver that interns guarded
implementations by graph equality alone.

## 2. A category of finite-index arithmetic transports

In the common chart put $G_\sigma=P_\sigma^{-1}\mathbb Z^n$. These
are full commensurable lattices. Between ordered implementations
take arrows represented by $(M_{\tau,\sigma},L)$ where $L$ is a full
integer column lattice, and $M_{\tau,\sigma}L\subseteq\mathbb Z^n$.
Equivalently an arrow is a full sublattice $B$ of
$G_\sigma\cap G_\tau$ with both inclusions in the common chart.
An arrow is the bijection from $L$ onto $ML$, not a map defined on
every integer vector. If $N$ has domain $H$, its composite after $M$ is

```math
(NM,L\cap M^{-1}H).
```

The range is $N(ML\cap H)$. These formulas are valid for any rational
invertible matrices of matching dimensions, not only section swaps.
For three arrows the domain is $L\cap M^{-1}H\cap (NM)^{-1}K$ in
either association. All intersections are full: clear the finitely
many denominators in a rational basis of the source. Identity is
$(I,\mathbb Z^n)$; the reverse is $(M^{-1},ML)$; composing the reverse
after the map yields $(I,L)$, and in the other direction $(I,ML)$.
Inversion reverses composition. Uniqueness of the partial inverse
follows pointwise from bijectivity. The restriction idempotent is
$(I,L)$; two such idempotents compose by intersection and commute.
The natural partial-map order at fixed endpoints is inclusion of
domains. Hence this category is an inverse category, a restriction
category with all arrows partial isomorphisms. It embeds in
partial bijections of sets; finite-index lattice spans compose by
pullback. It is not the quotient that identifies two maps whenever
they agree on a finite-index subgroup.

Equivalently the symmetric group acts on order-tagged chart points
by permuting the order and keeping $w$ fixed. Restrict its action to
the subset of pairs with $w\in G_\sigma$. This is a partial group action
with **maximal endpoint domains**. A local swap word can be strictly
smaller than the action of its group element: each visited grid must
also be met. Indeed a reverse swap cancels rationally but restricts
the identity integrally. Distant exchanges commute even with their
maximal guards: their two changed coordinates and their input
coordinate pairs are disjoint, and the final two coordinates test
both changes independently. The braid relation survives on the
intersection of its two domains, and as equality of partial maps
exactly when those domains coincide. On a given prescribed grid it
is a usable relation in both directions exactly when both domains
contain the grid. The DSP III all-path common grid makes every
group relation total between its corresponding transported grids.

The [Lean model](../lean/LatticeFiltration/ArithmeticRewrites.lean)
proves pullback association, identity and inversion at the predicate
level, coefficientwise swap and closure under a ring-valued guard.
The finite-index and inverse-category interpretations above are written
arguments.

## 3. Existence and certificates

Let $L$ be generated by finitely many integer columns of a matrix $B$
(not necessarily independent or full rank). Fix initial order $\sigma$.
A vertex $\tau$ is accepted exactly when

```math
P_\tau P_\sigma^{-1}B\in\mathbb Z^{n\times m}.
```

There is no loss of generality in numbering source labels in order.
A rejection is a row and generator column whose rational entry has
denominator greater than one. Equivalently a cleared integer numerator
is not divisible by its denominator. One generator suffices to refute
preservation of the entire grid. This also handles a nonintegral
endpoint directly.

**Route theorem.** A sequence of the specified adjacent section rewrites
keeps every state of $L$ integral at every intermediate implementation
if and only if its vertex sequence is a path in the induced graph of
accepted orders. Necessity follows from the forced rational transport.
For sufficiency, both states of each edge are integral by acceptance,
and the exact swap carries the first to the second. There are no
additional tests on intermediate registers of an *implementation of
the swap itself*, no rounding, no unrelated rewrite rule and no clock
ticks during the route. Adding any such requirement changes the graph.

There is a useful description by subsets. A vertex consists of a full
chain of suffix subsets in the Boolean lattice, excluding the full
set and including the empty set. Declare a subset accepted if
$r_S P_\sigma^{-1}B$ is integral. Adjacent exchanges replace one member
of a chain by the other middle vertex of a Boolean diamond. Thus one
can cache at most $2^n-1$ different row tests, rather than evaluating
a matrix for every permutation. This does not bound the number of
components or paths polynomially.

[ArithmeticRewrites.route](../src/lattice_filtration_equations/arithmetic_rewrites.py)
performs breadth-first search of the reachable component. Its proof
contains a path if successful, all component vertices with their
distance labels, and one explicit rejection for each boundary vertex.
To verify, check the source has label zero, all listed vertices pass,
each positive label has a neighbor one smaller, and every neighbor
outside the list has a rejected generator. Every internal edge must
have labels differing by at most one. These conditions prove both
reachability and closure, independently of trusting search order.
They also prove the minimum number of swaps: the label drops by at most
one per edge and a descending predecessor route attains it. Failure
follows by the first hypothetical crossing of the cut. In Lean,
`cut` and `obstruction` prove this implication for any induced graph;
the distance-label argument is written.

### 3.1. Integral endpoints can be disconnected in three sections

Take odds $(2,3,10)$, source order 012 and target 210. In common
coordinates use $w=(0,1/2,1/12)$. The one-state test gives:

| Suffix | Reading |
| --- | ---: |
| 0 | 1 |
| 1 | 3/2 |
| 2 | 5 |
| 01 | 3 |
| 02 | 23/3 |
| 12 | 9 |

Both source state $(9,5,0)$ and target $(3,1,0)$ are integral.
But either first exchange requires reading the rejected singleton
1 or rejected pair 02. The source is isolated. These are the only
two admissible orders; in particular this family is not the linear
extensions of any poset (linear extensions are connected by exchanges
of adjacent incomparable elements). We can make the grid full without
altering any test by adding the all-path common grid of DSP III.

[Theorem 10 of the paper](https://certxiv.org/pdf/certxiv:2612.00183v1.pdf#page=8)
characterizes every integral endpoint pair that admits a route for
these odds, including routes with detours.

```pycon
>>> grid = p.grid_from_chart((0,F(1,2),F(1,12)))
>>> grid.tolist()
[[5, 4, 1], [0, 5, 1], [0, 0, 1]]
>>> p.endpoint_domain(t) == grid
True
>>> proof = p.route(t, grid)
>>> proof.path, proof.distances
((), (((0, 1, 2), 0),))
>>> [(r.order,r.row,r.generator,str(r.value)) for r in proof.boundary]
[((0, 2, 1), 1, 1, '3/2'), ((1, 0, 2), 0, 0, '10/3')]
>>> p.verify(t,grid,proof)
True

```

The full-grid cut uses possibly different generators than the one-state
calculation; both prove the same obstruction. This is minimal in the
number of labelled sections: with one or two sections there is at most
one necessary edge. Repeated poles do not invalidate the theorem.
For odds $(2,3,2)$ the same rejected singleton and pair separate
012 and 210 for $w=(0,1/2,1/12)$, although forgetting pole labels
identifies those endpoints as one numerical implementation. This is
why the label convention cannot be omitted from a connectivity claim.

### 3.2. A shortest feasible route may be longer than a reduced word

For odds $(2,1,6,3)$ in source order, the chart point
$w=(0,0,1/2,1/4)$ imposes a single-prime obstruction. Again adjoin the
all-path common grid. The target 2301 has ordinary adjacent-permutation
distance four but feasible distance six.

```pycon
>>> q = ArithmeticRewrites(tuple(F(o,o+1) for o in (2,1,6,3)))
>>> g = q.grid_from_chart((0,0,F(1,2),F(1,4)))
>>> detour = q.route((2,3,0,1),g)
>>> detour.path
((0, 1, 2, 3), (1, 0, 2, 3), (1, 2, 0, 3), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 1, 0), (2, 3, 0, 1))
>>> len(detour.distances), q.verify((2,3,0,1),g,detour)
(20, True)

```

Minimality in section count also has a structural proof. For three
labels the permutation graph is a hexagon. Each rejected suffix
(singleton or pair) rejects two adjacent vertices; the empty suffix
passes because the initial state is integral. Unless all vertices
pass, every connected component has at most four consecutive vertices.
In such a component the intrinsic distances are at most three and
equal the hexagon distances. Consequently a necessary detour cannot
occur before four sections. The exact example demonstrates failure
of geodesic convexity, even for one prime. Replacing odds by
$(2,1,2,1)$ retains the six-swap obstruction with labels; forgetting
labels is a different graph. No minimality in pole height is claimed.

## 4. One prime is always enough to connect locally

Fix a prime $p$. Replace integer acceptance by membership of the
localization $R=\mathbb Z_{(p)}$, rational numbers with denominator
not divisible by $p$. A swap of adjacent odds $a,b$ is automatically
safe on every local state if $v_p(a)\ge v_p(b)$, because $a/b\in R$
and $v+(a/b)(u-v)\in R$ whenever $u,v\in R$. Sort any accepted order
by increasing valuation, breaking ties by the labels. Every exchange
of an inversion is safe (ties have unit ratio). All accepted orders
thus connect to the **same** sorted order. Reversing the path from the
target preserves the prescribed local grid because the target and
each visited vertex were tested on that very grid, or equivalently
because the preceding forward computation is a bijection on its
actual domain. It would be false to assert the reverse swap maps
the whole local ambient grid into itself.

**Local theorem.** For any prescribed finitely generated source grid,
local endpoint integrality is necessary and sufficient for an
adjacent route integral at that prime. It takes at most $n(n-1)$ swaps
via the sorted order, including ties. Sorting here is quadratic in
the number of labels using adjacent comparisons, not a polynomial
bit-complexity assertion about arbitrary rational arithmetic. The
local admissible orders are a downward ideal in the right weak order
relative to the valuation-and-label sorted order: deleting a right
descent is precisely one of the safe swaps. An ideal need not be
geodesically convex, as §3.2 demonstrates.

Global acceptance is the intersection of local acceptance predicates.
The global graph is the induced graph on that intersection, not the
product of local components. In §3.1 each prime has integral endpoints,
hence a route, but no global route. More concretely:

```pycon
>>> p.local_route(t,grid,2)
((0, 1, 2), (1, 0, 2), (1, 2, 0), (2, 1, 0))
>>> p.local_route(t,grid,3)
((0, 1, 2), (0, 2, 1), (2, 0, 1), (2, 1, 0))
>>> peak, path = p.minimum_peak(t,grid)
>>> peak, len(path)-1
(2, 3)

```

A local chart accepts a finitely generated grid exactly when its
cleared row congruences vanish at that prime. CRT reconstructs
intersection of lattices from these individual constraints, not a
choice of one common path. Only primes dividing the denominator of
some tested entry can reject a grid. If all pole odds admit one
common valuation ordering (e.g. form a divisibility chain up to sign),
the same sorting argument works over the integers: inversion swaps
have integer ratio. In that case endpoints suffice globally.

### 4.1. A local-to-global theorem for the sum of route domains

There is nevertheless an exact compensation for the failure of H20.
Let $E=\mathbb Z^n\cap M_{\tau,\sigma}^{-1}\mathbb Z^n$ be the
maximal endpoint domain, $C$ the DSP III all-path common domain, and
$L_\pi$ the full lattice of integer source states integral throughout
path $\pi$. Always $C\subseteq L_\pi\subseteq E$.
For each prime the valuation-sorting route depends only on the
endpoints and valuations, not a chosen state. Apply the local theorem
to the whole localized endpoint lattice. This route has domain
localization equal to $E_{(p)}$. Localization commutes with finite
intersections (by clearing denominators prime to $p$), so the assertion
is about the localization of the **actual integer path lattice**.

For the algebraic steps see the Stacks Project on
[exactness of localization](https://stacks.math.columbia.edu/tag/00CS)
and [detection of zero modules, part 2](https://stacks.math.columbia.edu/tag/00HN).
For example, the intersection of two sublattices is the kernel of
the difference map from their direct sum to the ambient space.
Exactness preserves this kernel. The choice of a sorting route for
each prime comes from the swap rule in §4.

**Join theorem.** The sum of the domains of all paths is the entire
endpoint domain, and their indices have gcd equal to the endpoint
index:

```math
\sum_\pi L_\pi=E,\qquad
\gcd_\pi[\mathbb Z^n:L_\pi]=[\mathbb Z^n:E].
```

In fact only one path per prime dividing $[E:C]$ is needed (any path
if that index is one). For other primes every path already has the
right localization. For a finite choice of those paths, their sum
lies in $E$ and its quotient in $E$ is finite with zero localization
at every prime, hence zero. Each index of a path is a multiple of
the endpoint index; for every prime some path has the same valuation
as the endpoint index. This proves the gcd identity. Intersecting
every path domain with any prescribed finitely generated subgroup $L$
gives the same sum theorem with $E\cap L$: use exactness of localization
and the finite quotient between $C\cap L$ and $E\cap L$.

```pycon
>>> [r.index for r in p.endpoint_cover(t)]
[75, 50]
>>> abs(p.endpoint_domain(t).det())
25

```

Thus **sums are not unions**. A state may be a sum of states individually
transportable by different routes, without itself admitting a route.
Indeed the union of two incomparable subgroups is not a subgroup:
if $x$ is in the first only and $y$ in the second only, $x+y$ is in
neither. The example §3.1 gives just two simple routes. In linear
signal semantics, one could split a state into summands and run
parallel circuits with suitable split inputs, then add outputs. That
is a *different* rewrite grammar, not proof of an allowed single
implementation route. This is a substantive distinction between
additive solution equivalence and local rewrite feasibility.

[DSP V, §3.1](additive-rewrites.md#31-execution-and-recombination)
replays the three-section example of §3.1 with two routes. The two
parts recombine to the required target state. Compare [Ghrist, Gould
and Lopez, Example 3](https://arxiv.org/pdf/2410.00315#page=5) for a
lattice-valued path join that no path attains. Supplying an executable
split requires additional information about the states.

The join theorem also gives a bound for constructive searches.
`endpoint_cover` factors the relative common-domain index, sorts at
the relevant primes, computes the actual route bases, and verifies
their sum by HNF. No factorial enumeration is necessary for the join.
Integer factorization and bit complexity are not claimed polynomial.

## 5. Optimization: keep lattices, not only scores

A state integral along a path belongs to the domain

```math
L_\pi=\bigcap_{\rho\in\pi} M_{\rho,\sigma}^{-1}\mathbb Z^n,
\qquad
L_\pi^*=\sum_{\rho\in\pi} M_{\rho,\sigma}^T\mathbb Z^n.
```

The dual is the ordinary coordinate pairing: the intersection already
includes the source. The second identity follows by duality of full
lattice sums (or by testing integer pairings), not Euclidean
orthogonality of transports. Clearing rational row denominators by
$d$ and computing column HNF of their transposes together with $dI$
gives a basis $H$; the primal basis is $dH^{-T}$. To intersect a grid
with one more row test, apply this construction in the grid's column
coordinates. HNF gives exact equality and inclusion is the integrality
of $B_2^{-1}B_1$.

For a prescribed fixed grid, BFS minimizes swaps. For varying domains,
a label consists of the current order, domain and number of swaps.
On continuation every domain is intersected with the same future
tests. Thus label $(B,k)$ dominates $(A,l)$ when
$A\subseteq B$ and $k\le l$. The latter can be discarded without
losing a final nondominated domain/length pair. If a route visits an
order twice, delete the closed segment: the concatenation is still
a path, its domain contains the former domain, and it is shorter.
There are finitely many vertices and finite possible intersections
of their tests (indeed all domains contain $C$). For each domain
only finitely many strictly improving nonnegative integer lengths
can be inserted. The worklist terminates; by dominance and induction
on continuations its remaining labels at the target are exactly
the nondominated domain/length pairs, with one witnessing path per
pair. This is a bounded exact algorithm, not a polynomial bound on
the size of the antichains. The Lean `domain_mono` and `dominance`
prove the constraint implication used in these arguments.

```pycon
>>> [(r.index,len(r.path)-1) for r in p.frontier(t)]
[(50, 3), (75, 3)]
>>> j = ArithmeticRewrites(tuple(F(o,o+1) for o in (2,4,3,6)))
>>> [(r.index,len(r.path)-1) for r in j.frontier((3,1,2,0))]
[(54, 5), (54, 5), (81, 7)]
>>> abs(j.endpoint_domain((3,1,2,0)).det())
27

```

In the first example the maximal domains have different indices; neither
contains the other. In the second all three domains are inclusion-maximal,
even without the length constraint, and the first two have equal index
but distinct lattices. The exact HNF bases are tested for noninclusion
in both directions. The three-dimensional case is independently
exhausted by the two simple paths in the hexagon. Four-dimensional
comparison is independently exhaustive: the fractional image of the
stacked state transports reconstructed from output histories has 324
elements (clearing multiplier 18). Represent each domain by a subset
of this image and enumerate all 2528 simple paths to 3120. Their seven
distinct domain subsets give exactly the three frontier pairs above.
This reference uses neither HNF nor the production suffix chart. Minimum index is attained by some inclusion-maximal domain
but not all such domains; an index-only greedy label is unsound because
a smaller index does not guarantee inclusion after another intersection.

For a prescribed grid define the weight of an order as the least
positive integer $d$ clearing every entry of its transported basis.
This is the exponent of the finite fractional image, independent of
basis (unlike the maximum of individual reduced denominators). A
threshold on this weight induces another subgraph. Bottleneck
Dijkstra minimizes the largest weight; BFS among vertices at or below
that optimum minimizes the swap count secondarily. A cut at a smaller
threshold certifies the need for denominator growth. The peak in
§4 is two although both endpoints have weight one. Neither this
objective nor index counts arithmetic operations: implementing a
swap may require gain, subtraction and addition costs; expression
size also depends on the allowed upstream factoring rules. Without
a grammar and cost model no equality of those optima is asserted.

## 6. Reachability changes the question

The initial domain need not be the whole ambient grid. For zero state,
let $T_k$ send integer input histories of horizon $k$ to terminal
state, and let $A_k$ read all the specified intermediate signals.
The reached terminal integers are

```math
T_k\lbrace h\in\mathbb Z^k:T_kh\in\mathbb Z^n,\ A_kh\in\mathbb Z^m\rbrace.
```

Choose no rows for $A_k$ for terminal-only integrality; choose every
external sample for external admissibility, or every internal state at
each tick for integral histories. The exact impulse matrix is compiled
from actual terms, and the same character intersection provides a
basis of input histories. The image may have lower rank: route search
only needs a list of integer generators. Padding an input history
with leading zeros produces the same terminal state, so these groups
increase with horizon. Their union is a subgroup of $\mathbb Z^n$ and
thus finitely generated, hence eventually stabilizes, but a first
plateau is not by itself a stopping certificate. DSP III gives
stopping bounds for rational **record acceptance tests** through a
finite boundary ideal; converting those to a terminal reachable-group
stopping bound requires more work. For arbitrary rational initial
states, a separate domain and observation premise are essential.

```pycon
>>> r = ArithmeticRewrites((F(1,3),F(1,2),F(1,5)))
>>> reach = r.reachable_grid(1,integral_history=True)
>>> list(reach)
[10, 5, 4]
>>> list(r.transport((2,1,0))*reach)
[12, 6, 4]
>>> r.rejection((1,0,2),reach).value
Fraction(15, 2)
>>> r.route((2,1,0),reach).path
((0, 1, 2), (0, 2, 1), (2, 0, 1), (2, 1, 0))

```

This reproduces DSP III's input 15 with wholly integral source history.
The right braid is available; the other is not. Restricting to
reachable states can also restore feasibility. For poles $(1/11,1/9)$
the forced swap has scale $4/5$ and is not integral on the full integer
grid. One-tick wholly integral histories are exactly multiples of
input 99; their states generate $(90,80)$. The swapped state is
$(88,80)$, hence the route exists for the entire reached group.

```pycon
>>> e = ArithmeticRewrites((F(1,11),F(1,9)))
>>> e.rejection((1,0),eye(2)) is not None
True
>>> list(e.reachable_grid(1,integral_history=True))
[90, 80]
>>> list(e.transport((1,0))*e.reachable_grid(1,integral_history=True))
[88, 80]

```

After a valid rewrite, the rational restart is sound for every future
input by the commuting square; it need not have an integral next
state. For a given finite future horizon, add the affine state-update
tests on (initial state, future input) to the guard. Infinite-horizon
stability demands further invariance or a quantified acceptance
result; no such promise follows from path integrality alone.

## 7. Geometry and canonical filtrations

For a specified pair of full column lattices with bases $B,H$,
transport $M$ is integral into the target iff $H^{-1}MB$ has integer
entries; it is unimodular between the two iff additionally its
determinant has magnitude one. Specifying positive definite metrics
$Q,R$, it is an isometry iff $M^TRM=Q$ (on the rational span, since the
grid is full). This implies canonical filtration transport by uniqueness
of the semistable quotient flag. Integral or unimodular transport
alone does not. For a prescribed flag compare the transported flag
subspaces and their saturated integer lattices explicitly; compare
the quotient metrics only if geometry is part of the promised
equivalence.

For instance the swap scale $2/3$ has source lattice
$D_3=\lbrace (u,v):u-v\in3\mathbb Z\rbrace$ and range $D_2$ with the same
definition at two. In the ordinary Euclidean metric the shortest
vector in $D_3$ is $(1,1)$ up to sign: other non-diagonal vectors have
norm squared at least $9/2$. Its squared length two is less than
covolume three, so the canonical rank-one stage is proper. In
$D_2$ the orthogonal equal-length basis $(1,1),(1,-1)$ makes the
lattice semistable. The swap is a lattice bijection but not a flag
isomorphism. It is an isometry only after transporting the metric.
Even equal index is not enough: the rectangular grids with bases
$\mathrm{diag}(1,4)$ and $\mathrm{diag}(2,2)$ have index four but
different canonical ranks. This is an obstruction if a proposed
rewrite is required to preserve canonical geometry, not an obstruction
to purely arithmetic inclusion on its own.

The domain and dual identities in §5 permit comparing finite glue
and projected section data using [CCXVI](glue-extension.md) and
[CCXVII §9](shifted-sections.md). Those results assume fixed metrics
and actual common adapted sections. There is no general implication
from a canonical degree profile to existence of a rewrite route;
a stronger geometric guard must be tested at each vertex. Metric
dependence prevents using the canonical flag as an unconditional
pruning key. A rank-two model and equal-index negative controls
are exact; higher-rank semistability of the frontier grids is not
claimed.

## 8. Category equations and sound conditional rewriting

A rewrite certificate attaches the two actual `Circuit` objects
(or their reproducible labelled descriptions), the ordered interfaces
and gain table, the rational state square and its arithmetic domain.
The path certificate replays each elementary swap in this fixed
grammar; the final square preserves the clock, update, and last
output, but not every internal observable. No observation or metric
certificate is implicit. `PartialTransport` composes the arithmetic
maps; the caller must match the typed source and target. The constructor
and `equation` method bind transports to the DSP II cascade convention;
the generic matrix class does not check clocked equations.

Why not merge all these into one e-class? Graph equality even with
contextual equality forgets the gate table (§1). Even typed external
equality forgets state observation; two routes with the same endpoint
transport have incomparable domains (§5). Taking their domain sum as
an unconditional rewrite would silently accept §3.1. A sound
alternative is a graph of typed implementations, edges carrying
restricted bijections and composition by pullback. With a fixed chart
and prescribed grid, use only accepted vertices. For varying grids,
keep the domain/length antichain. A rewrite equivalence class indexed
by a *fixed* admissible subgroup in the common chart is sound for the
specified observation; moving to a larger subgroup requires new
proofs. This does not extend an existing upstream operator with
unproved algebraic laws. Contextual graph rewrites can still be used
inside a gate-preserving implementation, but they must recheck the
same boundaries and semantics.

The next step for equality saturation is to carry these typed guards
through extraction, not implement unguarded e-class merging with
post-hoc lattice checks. Changing metrics, signal interfaces,
state dimension, or adding hidden state needs a new soundness
theorem. The [existing solver](structure-aware-symbolic-solver.md)
and [e-graph](equality-saturation.md) remain unchanged.

## 9. Evidence and next questions

| Hypothesis | Result |
| --- | --- |
| H17 | Established by finite-index partial bijections; Lean predicate laws and written inverse-category argument. |
| H18 | True, minimal three labelled sections; explicit cut. |
| H19 | True, minimal four labelled sections; BFS distance certificate. |
| H20 | True globally; the local theorem proves endpoint sufficiency at every single prime. The join theorem recovers the endpoint lattice by sums, not single paths. |
| H21 | True for fixed-horizon reachable restrictions; exact two-section and DSP III witnesses. |
| H22 | True in the sense of distinct optima and incomparable equal-index maxima; no asymptotic separation claim. |
| H23 | Canonical flags obstruct geometry-preserving rewrites, not arbitrary arithmetic ones; rank-two proof. |
| H24 | Sound fixed-chart guarded composition and extraction in the restricted grammar; general e-graph integration open. |
| H25 | Open; matrix denominators and nonprincipal modules need a different inverse theorem. |

DSP III's H14 is strengthened by the route, local and join theorems.
H4 gains exact arithmetic-vs-geometric negative controls. The other
H1–H16 statements retain their previous hypotheses; no new
reflection, Schur, analytic sampling or uniform inverse theorem is
claimed. The [tests](../tests/test_arithmetic_rewrites.py) independently
reconstruct state transports from actual output histories and compare
induced graph distances, explicit residue tests, reachability, exact
domain bases and tampered certificates. The Lean proofs are separate
mathematical models, not verification of the Python solver.

**Original questions for [DSP V](block-inverse.md#6-which-questions-have-been-settled).** First investigate the precise local-to-global sum theorem
for changes of basis in rational multi-input realizations, including
nonobservable states and failure of a forced transport. Then formulate
uniform arithmetic acceptance using polynomial matrix denominators
and modules over the integer polynomial ring; test whether the
scalar single-generator proof can be replaced by a finite presentation
and whether register/width minima remain simultaneous. Only with
those semantics fixed attempt conditional extraction beyond swaps.
See the [continuation](continuation-prompt.md#parallel-direction--sampled-systems-and-digital-filters)
and [literature comparison](arithmetic-rewrite-neighbors.md).
