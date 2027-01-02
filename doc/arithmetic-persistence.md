# CCXXIX — Arithmetic persistence of canonical lattice filtrations

[Research directions](research-directions.md#transferring-results-from-openai-math) · [Family 389](openai-math-neighbors.md#389-which-stages-survive-every-chain) · [Exact certificates](#10-exact-certificates) · [Incremental computation](#11-incremental-computation) · [References](../neighbors.md#arithmetic-persistence)

## 1. Questions and theorem map

A canonical stage separates directions that are cheap in volume per
dimension from directions that are expensive after projection. Remove
some points from the lattice without moving any of them. The cost on
the first side can rise enough to erase that separation. Even when
it survives, a previously homogeneous block can acquire its own stages.

Here are the starting candidates and the strategies that decide them.
The quantifiers matter. Throughout, $d$ is arbitrary, $M$ has a fixed
Euclidean metric, $m$ is a positive integer and $p$ is prime.

| Candidate | Strategy and outcome |
| --- | --- |
| For every old cut of gap $g$, survival for all $mM\subseteq N\subseteq M$ is equivalent to $`g\gt\log_2 m`$. | Attain both extremal secants together. Section 3 gives an exact refinement for **each Smith type**, even with signed local exponents. |
| For every commensurable pair, each slope moves within the two extreme Smith bounds. | Compare price minimizers. In §4 the sum of **any** $j$ displacements, even matched by relative flag position, is bounded by the largest $j$ log factors. |
| For every set of old stages, separated groups have independent survival events along a uniform complete prime chain. | Disintegrate flags over their graded flags and deletion words. §5 proves the product law, a recurrence and a weighted linear extension theorem. |
| For all shapes the reverse order gives a lower bound and avoiding complements gives an upper bound. Means alone might decide survival. | §6 proves both bounds with equality tests and strengthens the upper bound. Means can lose information. §7 proves sharpness of the mean bound for all gaps in a growing-rank regime. |
| At gaps $`\log_2 p`$, cubic grades minimize survival and strictly stable grades maximize it. | Couple all equality sections and dual equality sections to coordinate axes at once. §8 proves both extrema on a whole one-sided neighborhood and gives a finite exact characterization for **all** gaps. |
| Every known persistent span splits the new discovery problem. | Project between consecutive certified cuts and lift integral bases. §11 bounds discovery dimension and gives an executable example. |

Section 9 treats other chain laws and gives two failures of independence.
The main counting results concern actual intermediate lattices, with no
division by isometries. See §12 for attribution and research status.

## 2. Conventions and a separator lemma

Work on the rational space of $M$, identifying rational subspaces with
their real spans. Write $`X_U=X\cap U`$ for any commensurable lattice $X$.
For $U\subset V$, write $`X[V/U]`$ for the image of $`X_V`$ in
$V\cap U^\perp$ by orthogonal projection. It is the metric quotient.
Use base-two logs, cost $`c_X(U)=\log\mathrm{covol}(X_U)`$, $`c_X(0)=0`$,
and slope $\mu(X)=\log\mathrm{covol}(X)/\mathrm{rk}(X)$ in positive rank.
The cost of a projected section is the difference of the two costs,
by a basis of the kernel followed by lifts. Successive projection
along a nested flag gives the same metric as direct projection.

A lattice is semistable if every nonzero section has slope at least
its own. **Stable** here requires strict inequality for proper nonzero
sections. Saturation can only decrease volume. The lower convex polygon
of the section costs against rank is $`P_X`$. Its successive unit slopes
are $`x_1\le\cdots\le x_d`$. The canonical filtration is the chain of
saturated sections at vertices. Write its spans for $M$ as
$`0=V_0\subsetneq\cdots\subsetneq V_k=E`$, sections $`M_i`$, and
$`L_i=M[V_i/V_{i-1}]`$ of ranks $`r_i`$ and slopes $`\mu_i`$.
Set $`R_i=\sum_{j\le i}r_j`$ and $`g_i=\mu_{i+1}-\mu_i`$.

* Persistence of $V$ means that $`N_V`$ is a canonical stage. Preservation
  of all old stages permits additional vertices.
* Equality of span flags requires precisely the old spans, in order.
  Even equality of rank sequences fails to identify the spans. In an
  orthogonal plane of lengths $1,c$ with $1\lt c\lt m$, multiplying
  the first generator by $m$ exchanges the canonical line.
* The unlabeled chain graph remembers only the number of stages.
  Rank labels recover the rank sequence. Neither specifies a typed map,
  an isometry or a metric certificate.
* Equality of actual stages additionally requires $`N_V=M_V`$ at those
  spans. Equality including the final lattice forces $N=M$.
  Homothety preserves the entire span flag while generally moving
  every nonzero lattice.

**Lemma 2.1 (classical separator and splicing).** For a nonzero proper
rational $V$ put $`A=X_V`$, $`B=X[E/V]`$. Define

```math
a_X(V)=\max_{U\subsetneq V}\mu(X[V/U])=\lambda_{\max}(A),
\qquad
b_X(V)=\min_{W\supsetneq V}\mu(X[W/V])=\lambda_{\min}(B),
```

where $`\lambda_{\min},\lambda_{\max}`$ are first and last polygon slopes.
The prices $t$ minimizing $`c_X(Y)-t\dim Y`$ at $V$ are exactly
$`[a_X(V),b_X(V)]`$, and the prices giving uniqueness are exactly the
open interval. Reversed intervals are empty. The span is canonical
exactly when $`a_X(V)\lt b_X(V)`$.

More generally, for **any** rational flag from zero to $E$, all its
spans occur exactly when the last slope on each projected block is
strictly below the first on the next. Then the full filtration is the
concatenation of the block filtrations by inverse images. Equality with
the proposed flag additionally requires semistability of every block.

**Proof.** Each bounded volume range contains finitely many saturated
sections in each rank. Their primitive exterior products lie in a bounded
part of a discrete lattice and determine the spans. This proves attainment,
including for quotients by subtracting section costs from the total.
The end slopes are the extreme secants at the two ends of the polygon.

The cost is submodular. Split a basis of $`X_Y`$ at $`X_{Y\cap V}`$.
Projecting the remaining directions away from all of $V$ can only
decrease their volume compared to projecting away from $Y\cap V$.
The resulting lattice lies with finite index in $`X[(Y+V)/V]`$.
Thus for the priced cost $`f_t`$,

```math
f_t(Y)-f_t(V)\ge
(t-a_X(V))(\dim V-\dim(Y\cap V))+
(b_X(V)-t)(\dim(Y+V)-\dim V).
```

Nested competitors attaining the secants give necessity and ties at
the endpoints. Minimizers at two strictly ordered prices are nested
in that order, by comparing the cheaper-price minimizer to the meet
and the other to the join, then adding and using submodularity.
At a fixed price minimizers are closed under meet and join.
Consequently vertices have unique representatives forming a chain.
Between consecutive vertices the projected block is semistable by the
supporting chord bound on intermediate sections.

Conversely, in a flag with semistable blocks of strictly increasing
slopes, intersect any competitor with the flag. Each successive volume
is at least that of its image in the corresponding block, by contraction.
If the resulting ranks are $`u_i`$, the cost is at least
$`\sum_i u_i\mu_i`$. At given total rank the least sum fills earlier
blocks first. Prefixes attain the bound at every break, proving the
canonical characterization. Refining each proposed block by its own
canonical flag proves sufficiency of the strict boundary tests.
Restricting a canonical chain between two of its vertices proves
necessity by the same characterization. This is the classical
[splicing principle](../neighbors.md#arithmetic-persistence). $\square$

## 3. Sharp universal thresholds

**Theorem 3.1 (the complete interval).** Fix a proper old stage $`V_i`$.
For every $m\ge1$ the following are equivalent.

1. Every $mM\subseteq N\subseteq M$ retains $`V_i`$.
2. One price exposes $`V_i`$ uniquely throughout this family.
3. $`g_i\gt\log m`$.

The full common strict interval is $`(\mu_i+\log m,\mu_{i+1})`$.
For weak support close both ends, including the singleton at equality.
When the gap passes the test the best worst distance to an endpoint
is $`(g_i-\log m)/2`$, attained at the midpoint.

**Proof.** On any nested rational subquotient of rank $j$, the
corresponding lattices still satisfy the two inclusions. The log volume
increase lies in $`[0,j\log m]`$. Lemma 2.1 bounds the incoming endpoint
above by $`\mu_i+\log m`$ and the outgoing one below by $`\mu_{i+1}`$.
Extend a basis of $`M_i`$ to one of $M$, possible by saturation.
Multiply exactly its first $`R_i`$ generators by $m$. Now the section
is $`mM_i`$ and the projection is unchanged. This **one** lattice
attains both bounds. Its interval is contained in every other one,
proving all assertions including failure at equality. $\square$

For $m=p$, reduction $N\mapsto N/pM$ identifies the interval with the
subspaces of $M/pM$. Every subspace extends to a complete flag, and
inverse images of its descending steps have successive index $p$.
This independently recovers the [prime theorem from PR 409](openai-math-neighbors.md#389-which-stages-survive-every-chain).
For composite $m$ every intermediate lattice occurs on some composition
series by refining on both sides. A prescribed order of prime factors
may exclude some states.

### Prescribing the entire quotient type

Write a commensurable $N$ in some basis of $M$ with positive rational
Smith factors $`t_1,\ldots,t_d`$, where $`t_{j+1}/t_j`$ is integral.
Clear denominators and use integral Smith form. Put $`z_j=\log t_j`$,
$`S^-_j=\sum_{h=1}^j z_h`$ and $`S^+_j=\sum_{h=d-j+1}^d z_h`$.
For a section or projected subquotient of rank $j$ the cost change lies
in $`[S^-_j,S^+_j]`$.

To see this, start with the scalar $`t_1`$ and factor the remaining
diagonal change into prime layers. For each prime dividing a successive
ratio $`t_{i+1}/t_i`$, with repetition, multiply the last $d-i$ generators
by that prime. For a layer of index $p^h$ each length in units of
$\log p$ is between zero and the corresponding rank. Lengths add on
the three pieces below, in and above the subquotient by telescoping.
Thus the middle length lies between $\max(0,h+j-d)$ and $\min(j,h)$.
Adding gives the claim, extending the [one-prime section bounds](shifted-sections.md#95-sharp-degree-bounds-for-a-proposed-stage).

**Theorem 3.2 (sharp test on a Smith orbit).** Fix $M$, **any** proper
nonzero rational $V$ of rank $r$, and the factors, allowing all placements
in bases of $M$. Define $`Q_j`$ as the largest old mean slope among
quotients of $`M_V`$ of rank $j$. Define $`H_l`$ as the smallest old mean
slope among sections of $`M[E/V]`$ of rank $l$. Put

```math
A_*=\max_{1\le j\le r}(Q_j+S^+_j/j),
\qquad
B_*=\min_{1\le l\le d-r}(H_l+S^-_l/l).
```

The least width $`b_N(V)-a_N(V)`$ is $`B_*-A_*`$. The strict and weak
common intervals have those endpoints. Every placement retains $V$
exactly when $`A_*\lt B_*`$. In particular these conclusions apply to
every fixed finite abelian quotient type of generator rank at most $d$,
padding with ones.

**Proof.** The subquotient bounds give both inequalities separately.
Choose optimizing ranks and attaining subspaces
$U\subsetneq V\subsetneq W$ for the old quotient and section.
Choose an integral basis of $M$ adapted to these three spans. Put the
largest $j$ factors on the generators between $U$ and $V$ and the
smallest $l$ between $V$ and $W$. There is room since $j+l\le d$.
Put the rest anywhere else in the basis. Intersection with each prefix
and then projection give exactly the specified products, irrespective
of skew lifts. Both inequalities are equalities for this placement.
$\square$

Consequently universal preservation of a **set** of cuts is the
conjunction of these tests. The worst placements for different cuts
need not coincide. With two adjacent gaps at the prime threshold and
three lines, failing the first requires the middle projected line to be
unchanged while failing the second requires it to be multiplied by $p$
when using the adjacent-grade witnesses. More intrinsically, equality
in the first incoming and outgoing tests forces the first line scaled
and the middle projected line unchanged, by uniqueness of the old
extreme ranks on these strictly increasing lines. This prevents
simultaneous failure.

The profile $Q,H$ can be finer than the polygon. For a rank-two
unimodular semistable plane followed by a line, type $(1,1,2)$ gives
$`A_*=\max(1-\log\ell,1/2)`$, where $\ell$ is the shortest length in the
plane. Compare the square ($\ell=1$) and the normalized triangular
plane ($\ell^2=2/\sqrt3$, from the form $x^2+xy+y^2$).
A line at slope $15/16$ passes the type test only for the triangular
plane. A **given** inclusion can be decided by the actual two end
slopes of Lemma 2.1, or by certified upper and lower bounds that
separate. To disprove it, two nested competitors with incoming
secant at least outgoing suffice. No search over placements is
implicit in an individual failure.

### How much does an index tell us?

For $N\subseteq M$ the exponent $`e=t_d`$ of $M/N$ divides the index
$`I=\prod_j t_j`$. It is smaller exactly for noncyclic quotient.
The exponent certificate improves the index decision precisely at gaps
$\log e\lt g\le\log I$. For example take $N=pM$ in rank two with
$p\lt2^g\le p^2$. Normalizing by the common factor $`t_1`$ improves the
sufficient modulus further to $`t_d/t_1`$. With **only** the index fixed,
even the exact worst width follows from Theorem 3.2 with cyclic type
$(1,\ldots,1,I)$. It maximizes every upper sum and minimizes every
proper lower sum. With only exponent fixed, Theorem 3.1 remains sharp
since its nonzero proper witness has exponent $m$.

**Sharpness with only the old polygon.** For any prescribed ranks
and slopes and any Smith type, the cut survives for every shape and
placement exactly when $`g_i\gt z_d-z_1`$. Sufficiency follows by
normalization. For necessity take an orthogonal sum of scaled cubic
grades. One axis of grade $i$ realizes the last slope as a rank-one
quotient of the prefix. One axis of grade $i+1$ realizes the first
slope as a rank-one section of the projection. Assign $`t_d`$ and $`t_1`$
to those axes. The secants now meet or cross. Thus a stronger uniform
conclusion needs more than the polygon and type, such as the two
section profiles in Theorem 3.2.

For a fixed bottom $K\subseteq M$ and all $K\subseteq N\subseteq M$,
the common strict interval is $`(a_K(V),b_M(V))`$ by monotonicity.
These extrema may be incompatible. Split $M=A\oplus B$ algebraically
at $V$, identifying $B$ with the projected lattice. Record a lattice by
its section $C\le A$, projected subgroup $D\le B$ and the homomorphism
$D\to A/C$ giving the first coordinate modulo $C$ of a lift.
Such triples describe exactly the subgroups, by taking the preimage
of the graph. A pair $C,D$ above the two corresponding groups of $K$
is feasible precisely when the lift map for $K$ reduced modulo $C$
extends to $D$. Test Lemma 2.1 on each feasible pair. This is an exact
compatibility criterion.

For instance let $M$ have orthogonal generators $`e_1,e_2`$ of lengths
$1,c$ with $1\lt c\le p$. Take $V$ the first line and
$`K=\langle p e_1,e_1+p e_2\rangle`$. The quotient is cyclic of order
$p^2$. Its unique middle lattice has basis $`e_1,p e_2`$.
The section and projection scales at the three states are
$(1,1),(1,p),(p,p)$. All retain $V$, but the common open interval is
empty. This distinguishes the full modulus family from a fixed
inclusion, just as compatibility matters in [forced stages](forced-stages.md).


## 4. A distance and a polygon comparison

On rational homothety classes put

```math
D(M,N)=z_d-z_1
=\sum_p\bigl(\max_j v_p(t_j)-\min_j v_p(t_j)\bigr)\log p.
```

This is a metric. The local summands before weighting are the
[building graph distances](../neighbors.md#arithmetic-persistence).
Indeed the smallest local exponent and the largest one are the sharp
containment bounds between the two localized lattices. Containments
compose, giving subadditivity of spread. Inversion reverses and negates
the list. Zero at every prime means a single rational scalar globally.
The sum, rather than a maximum over primes, records accumulated
distortion. For example scaling just one line in a split plane by $pq$
can erase a gap greater than either single-prime allowance.

**Corollary 4.1 (exact escape distance).** The nearest class losing a
proper stage of gap $g$ is at distance $\log\lceil2^g\rceil$.
If modifications are supported only at $p$ up to homothety, the answer
is $\lceil g/\log p\rceil\log p$.

**Proof.** Scale $N$ by $`1/t_1`$. It lies between $`(t_d/t_1)M`$ and $M$,
with integral modulus. Theorem 3.1 applies and its witness has exactly
that spread for each modulus. Restrict to powers for the second
statement. More generally restrict the ceiling to integers supported
on any given nonempty prime set. $\square$

Scaling changes all slopes by the same constant and translates price
intervals. It preserves gaps and span comparisons. For the reciprocal
lattice $`X^*`$, projection and section interchange under the annihilator
correspondence. Indeed a functional vanishing on a section descends
to its quotient, and integral functionals on a saturated section
extend by a basis. The metrics are the dual quotient and section
metrics. Duality negates the slopes in reverse order by the end
secant test and splicing. It preserves $D$ and the persistence question,
with ranks $r$ replaced by $d-r$. Reversing a prime chain and sending
each term to $`pN^*`$ gives a bijection of chains, so also
$`P_p(M)=P_p(M^*)`$.

### Displacements matched by flag position

Let $`F_X(t)`$ be the greatest minimizing span at price $t$, equivalently
the flag with all slopes at most $t$ included. Write $`x_j,y_j`$ for
the ordered unit slopes of $M,N$. Besides the ordered matching, there
is a geometric matching. Choose a rational basis simultaneously
adapted to the two **vector space** filtrations, labeling each basis
line by its two entry prices $x,y$. Such a basis exists by lifting bases
in every intersection of flag steps modulo the sum of the two previous
intersections. Induction on the two indices gives spanning, and the
dimensions telescope to $d$. Thus the multiplicities are intrinsic
mixed differences of intersection dimensions. An integral common
adapted basis is unnecessary.

**Theorem 4.2 (relative majorization).** For either matching the
displacements $\delta=y-x$ satisfy, for every selection $J$ of $j$ pairs,

```math
S^-_j\le\sum_{u\in J}\delta_u\le S^+_j.
```

There is equality at $j=d$. In particular

```math
F_M(t-z_d)\subseteq F_N(t)\subseteq F_M(t-z_1),
\qquad
S^-_j\le P_N(j)-P_M(j)\le S^+_j.
```

**Proof.** First suppose every nested cost increment changes between
$l$ and $u$ per dimension. For $`A=F_M(t-u)`$, $`B=F_N(t)`$, the new cost
of adding $A$ to $B$ is at most the old increment from $A\cap B$
to $A$, plus $u$ times the added rank, by submodularity.
Old optimality bounds this by $t$ times that rank. Maximality gives
$A\subseteq B$. Interchange lattices, with allowances $-u,-l$.
This proves the sandwich and bounds each displacement between $l,u$
for both matchings by dimensions or adapted lines. This argument also
appears for [metric errors in CCXXVIII](neural-compression.md#calibration-and-persistence).

A prime layer of index $p^h$ has $l=0,u=\log p$ and total shift
$h\log p$. Thus any $j$ shifts sum to at most $\min(j,h)\log p$.
For ordered positions these estimates add over the layers of §3.
For the geometric matching a third flag might require a different
basis. Filter $\bigwedge^j E$ by the span of wedges of vectors
from $`F_X(t_1'),\ldots,F_X(t_j')`$ with sum of entry bounds at most
the filtration parameter. In an adapted basis this is exactly the
span of basis wedges with label sum at most that parameter, by
expansion. The smallest shift carrying the first such filtration
inside the second at every parameter is therefore the sum of the
largest $j$ relative displacements. Such shifts compose by addition.
This uses only the induced filtered space, with no assertion about
canonical filtrations of exterior lattices.

Adding the scalar and layer bounds gives $`S^+_j`$. Subtract the
complementary bound from the total for $`S^-_j`$. Take the first $j$
ordered positions for the polygon estimate. Orthogonal lines with
sufficiently separated lengths and any assignment of the factors
realize the extremes. $\square$

Consequently a jump at a fixed rank changes by at most $D$, by
subtracting adjacent ordered slope comparisons. A new jump at a
previous flat rank has size at most $D$. A jump larger than $D$
persists **at the same span**, in either direction by Corollary 4.1.
At equality two lines can tie, or a tied pair can separate by $D$.
The sandwich also localizes the whole new subspace at every price.
A new vertex at the old rank alone would not prove persistence.

The argument permits a simultaneous change of metric. Add to $`S^+_j`$
the largest $j$ log singular values of the identity from old metric to
new, summed, and likewise the smallest for $`S^-_j`$. Factor the metric
change in an orthogonal eigenbasis into a scalar and stretches by a
common factor $c\ge1$ on nested sets of $h$ axes. Every projected norm
changes by factors in $`[1,c]`$ by minimization over lifts. Apply the
same proof with total $h\log c$ per stretch. No rational eigenbasis is
needed. The fixed-metric exact radius concerns the arithmetic part.

## 5. Counting complete prime chains

Fix $p$, set $T=\log p$, and take a uniformly random descending
complete flag in $M/pM$. Allow extra canonical vertices at every time.
We can mark any subset of the old stages. For this section form the
successive projected blocks between the **marked** cuts and the two
ends. Denote them by $`B_i`$ of dimensions $`n_i`$, $1\le i\le s$.
They may have internal stages. Marking all gives $`B_i=L_i`$.

For a descending complete flag in $`B_i/pB_i`$, let $`B_i(h)`$ be the
preimage after $h$ drops. Write
$`\alpha_i(h)=\lambda_{\max}(B_i(h))`$ and
$`\beta_i(h)=\lambda_{\min}(B_i(h))`$.
Both functions are nondecreasing by the nested quotient and section
formulas. Write $w$ for a word with $`n_i`$ occurrences of $i$, and put

```math
c(w)=\#\lbrace (a,b):a\lt b,\ w_a\lt w_b\rbrace,\quad
f_n=\prod_{j=1}^n\frac{p^j-1}{p-1},\qquad
G(n_1,\ldots,n_s)=\frac{f_d}{\prod_i f_{n_i}}.
```

Here $`f_0=1`$, $`f_n`$ counts flags by choosing hyperplanes recursively,
and $G$ is the Gaussian multinomial at $p$.

**Theorem 5.1 (law of the induced chains).** The internal flags are
independent uniform complete flags. Independently of them the word
has probability $p^{c(w)}/G$. Given both, survival of the marked
stages is equivalent to

```math
\alpha_i(h_i)\lt\beta_{i+1}(h_{i+1})\quad(1\le i\lt s)
```

at every prefix, with $`h_i`$ the counts in that prefix. In particular
the probability is the average, over independent internal flags, of
the sum of $p^{c(w)}/G$ over passing words.

**Proof.** Reduce the marked flag modulo $p$ to $`F_i`$. At a state
$W=N/pM$ the graded image of $`W\cap F_i`$ in $`F_i/F_{i-1}`$ gives the
current block by inverse image. A representative in the old section
differs from a representative in $N$ by an element of $pM\subseteq N$,
which proves this even for skew lifts. In a hyperplane step the
defining form first becomes nonzero on exactly one filtered piece
$j$. Earlier images are unchanged, that image drops a dimension,
and later images are unchanged since the form can be canceled using
piece $j$. For a prescribed hyperplane on grade $j$, normalize the
restriction to a fixed defining form. Its values on lifts of a basis
of the later pieces are arbitrary. There are exactly

```math
p^{\sum_{i\gt j}(n_i-h_i)}
```

choices, using counts before the step. Multiplication counts each
earlier-letter/later-larger-letter pair once. This verifies the
[earlier interleaving formula](openai-math-neighbors.md#counting-the-chains-that-preserve-all-old-stages)
and extends it to coarsenings. The multiplicity depends only on the
word. Summing without tests gives $`\prod_i f_{n_i}\sum_w p^{c(w)}=f_d`$.
This proves normalization and independence. Apply Lemma 2.1 to each
state. $\square$

**Corollary 5.2 (factorization, Conjecture A).** Cut at any subset of
the universally guaranteed stages, obtaining consecutive groups $`C_j`$
with their projected metrics. Then

```math
P_p(M)=\prod_j P_p(C_j).
```

In fact the complete histories of the canonical filtrations **within**
these groups, read on their own step numbers, are independent.
The same product holds for any selected internal stage events on
these histories.

**Proof.** At every state the cuts occur by Theorem 3.1. Splicing
identifies the internal histories with those of the induced complete
flags, omitting repetitions. Every internal time is visited.
Theorem 5.1 applied to the group flag gives the product. A condition
on the global time of an event would also involve the shuffle. $\square$

### Two exact recurrences

For fixed internal flags, write $I(h)$ for the indicator of the strict
tests. Set $Z(0)=1$. Process the count box in increasing total count.

```math
Z(h)=I(h)\sum_{j:h_j\gt0}
p^{\sum_{i\gt j}(n_i-h_i)} Z(h-e_j).
```

The last letter proof is exactly the step count above. Average
$Z(n)/G$ over internal flags. Only $`\prod_i(n_i+1)`$ states per tuple
of flags and at most $s$ incoming edges per state are needed, aside
from geometric tests and arithmetic costs.

Alternatively use states $`(W_i)`$ of actual residual subspaces inside
the graded spaces, initially the full spaces. Start with weight one.
From a passing state propagate to **each** hyperplane of $`W_j`$ with
multiplier $`p^{\sum_{i\gt j}\dim W_i}`$. Keep zero at failing states.
At the zero tuple divide by $`f_d`$. Every partial path has precisely
that many extensions to the specified next state, proving the
recurrence by induction. This eliminates repeated histories at the
cost of a state space of size $`\prod_i\sum_{h=0}^{n_i}G(h,n_i-h)`$,
where each two-part $G$ uses total $`n_i`$. Neither recurrence is a
polynomial-time claim.

### Linear extensions in every rank

**Theorem 5.3 (precedence constraints).** Given the internal flags,
order drops $`(i,1),\ldots,(i,n_i)`$ within each piece. For each
$`1\le a\le n_i`$ require that before $(i,a)$ at least

```math
q_i(a)=\min\lbrace b:\alpha_i(a)\lt\beta_{i+1}(b),\quad
0\le b\le n_{i+1}\rbrace
```

drops of piece $i+1$ have occurred, for $i\lt s$. These relations
define a partial order. Its linear extensions are exactly the passing
words, with weights from Theorem 5.1.

**Proof.** The minimum exists since
$`\alpha_i(a)\le\alpha_i(0)+T\lt\beta_{i+1}(0)+T`$.
Cross relations run only from higher to lower indices.
Only a left drop can worsen its right boundary. At that drop the
condition is precisely the indicated prerequisite by monotonicity.
The initial tests pass. $\square$

For lines the only cross relation is that $i+1$ precedes $i$ if
$`g_i\le T`$. Thus the probability is the weighted permutation sum,
or simply the product of $`1/f_D`$ over the consecutive runs of $D$
lines separated by guaranteed cuts. More generally the joint law of
the two endpoint sequences **within** each block suffices. They
are sampled together. Replacing them by independent marginals has
no justification.


## 6. Bounds and equality cases

Take all old grades as blocks. Work within one consecutive component
after cutting at guaranteed stages. Relabel its ranks $`r_1,\ldots,r_s`$,
total $D$, and use $`G=G(r_1,\ldots,r_s)`$. All its interior gaps are
vulnerable. Write $\mathcal W$ for the word law of Theorem 5.1.
Let $`E_i`$ be the event that **all** letters $i$ precede **all** letters
$i+1$. Let $\mathcal U$ be the set of words satisfying at every prefix

```math
\mu_i+\frac{h_i}{r_i}T
\lt\mu_{i+1}+\frac{h_{i+1}}{r_{i+1}}T
\quad(1\le i\lt s).
```

**Theorem 6.1 (Conjectures B and C).** With $P$ the survival probability
of the component,

```math
\frac1G\le P\le\mathcal W(\mathcal U)
\le\mathcal W\left(\bigcap_i E_i^c\right)
\le 1-\frac{p^{r_i r_{i+1}}}{G(r_i,r_{i+1})}
```

for each vulnerable adjacent pair. For a full lattice and any vulnerable
stage of cumulative rank $r$ the proposed complement bound also holds,

```math
P_p(M)\le1-\frac{p^{r(d-r)}}{G(r,d-r)}.
```

**Proof.** The reverse word $`s^{r_s}\cdots1^{r_1}`$ has weight one.
At each boundary either the left is untouched or the right is finished.
The extreme slopes are then strictly ordered for all shapes.
At a general prefix, each current mean lies between the end slopes of
that block. Its volume has increased by $`p^{h_i}`$, giving precisely
the necessary inequalities. They exclude every $`E_i`$. The subword
on any consecutive group has the same word law on those grades by
applying Theorem 5.1 twice, first grouping and then refining. Thus
$`\Pr(E_i)=p^{r_i r_{i+1}}/G(r_i,r_{i+1})`$.

After $r$ drops the residual subspace is uniform among $(d-r)$-planes
by transitivity. Complements to the old $r$-plane are graphs of
arbitrary maps from a fixed complement, numbering $p^{r(d-r)}$.
In this event the section is multiplied by $p$ and the projection
is unchanged, as in Theorem 3.1. Equivalently all prefix letters
precede all suffix letters. This event is contained in $`E_i`$.
If there is any other grade, the containment is strict by moving
a letter outside the pair across the cut while preserving the pair
order. Every word has positive mass. $\square$

The product of component bounds is valid. Even within a component
the single-pair upper bounds multiply on disjoint adjacent pairs,
by grouping them first. For overlapping constraints compute the
simultaneous bound with the count-box recurrence, using only the
indicated inequalities or excluding $`h_i=r_i,h_{i+1}=0`$.
This often removes much more mass than the single complement.

### When are the bounds exact?

Use bars for maxima and underlines for minima over internal flags
at a given time. The following are necessary and sufficient, including
the indicated strictness.

* **Reverse word alone.** Equality on the left holds exactly when
  $`\underline\alpha_i(1)\ge\overline\beta_{i+1}(r_{i+1}-1)`$ at every
  boundary. Indeed any other word has some adjacent pair with a
  left drop before the last right drop, forcing the opposite strict
  inequality there. Conversely swap just the two touching letters at
  this boundary in the reverse word. The only extra state is the one
  in this test, and the two optimizing flags can be chosen independently.
  In particular the bound is sharp for arbitrary runs of lines.
* **Avoiding all $`E_i`$.** Equality with this upper bound holds exactly
  when, at every boundary of widths $r,s'$,

```math
\overline\alpha_i(r-1)\lt\mu_{i+1},
\qquad \mu_i+T\lt\underline\beta_{i+1}(1).
```

  Indeed the two hardest allowed pairs of counts are $(r-1,0)$ and
  $(r,1)$. Each occurs on a word avoiding every $`E_i`$, by keeping the
  other grades in reverse order outside this pair. Monotonicity then
  proves sufficiency. With two grades this characterizes equality in
  the proposed complement bound. With more grades that bound is strict.
* **Means.** Equality with $\mathcal W(\mathcal U)$ holds exactly when
  $`\overline\alpha_i(a)\lt\underline\beta_{i+1}(b)`$ for every local pair
  $(a,b)$ passing its mean test. Indeed each such pair is reached by the
  word consisting of $b$ right, $a$ left, the remaining right, then
  the remaining left drops, with the other grades outside in reverse
  order. The mean test holds throughout by monotonicity. Every tuple
  of flags occurs with positive probability. It suffices to check
  maximal $a$ and minimal $b$ in the resulting partial order of
  difficulty.

The prefix inequalities are the full ordering test on the supplied
means if no information beyond bracketing each mean by two monotone
endpoints is used. Setting both endpoints equal to the mean realizes
the relaxation. Actual lattice realizability is a separate issue,
resolved for the upper bound in §7 in a range of ranks, and by a finite
description for any ranks in §8.

**A shape obstruction.** Use the two planes from §3, each followed by
a line at slope $3/4$, and $p=2$. Of the three deletion words,
$211$ always passes and $112$ always fails. For $121$, the plane
after one drop has mean $1/2$. In the square two of the three residual
lines retain a unit vector, giving last slope $1$. The third gives a
rotated square of scale $\sqrt2$, and passes. In the triangular plane
all three residual lines retain a shortest vector (the two basis
vectors and their difference). The last slope is $1-\log\ell\gt3/4$
in each case by the rank-two end secants. The probabilities are
$5/21$ and $1/7$, while the mean upper bound is $3/7$.

Indeed in **any** unimodular plane a shortest primitive vector of length
$\ell$ extends to a basis with the second vector reduced to parallel
component at most $\ell/2$. Its perpendicular component is $1/\ell$,
so $\ell^2\le\ell^2/4+1/\ell^2$. Thus $\ell^2\le2/\sqrt3$. At least
one residual line fails the middle word for every shape at this gap.
Here even the supremum is strictly below the mean relaxation.
This example also rules out a universal cubic minimizer away from the
threshold. Arbitrarily many independent copies separated by guaranteed
cuts amplify the discrepancy by Corollary 5.2.

## 7. When no block can split

Normalize a grade $L$ of rank $n$ to covolume one. For a primitive
section of rank $j$ write $v$ for its volume.

**Theorem 7.1 (uniform semistability).** Every $mL\subseteq S\subseteq L$
is semistable if and only if every proper nonzero section satisfies

```math
v\ge m^{j(n-j)/n}.
```

More generally for the Smith orbit of §3, replace the right side by
$`2^{(j/n)S^-_n-S^-_j}`$. Hence the complete old span flag is identical
throughout the modulus interval exactly when every proper gap passes
Theorem 3.1 **and** every normalized grade passes the displayed test.

**Proof.** For a given span let $a$ be the index on its section and $b$
the index on the projection. Semistability there requires
$av\ge(ab)^{j/n}$. The hardest case is $a=1,b=m^{n-j}$, attained by
adding $mL$ to the old section. For fixed type the total change is
fixed and the least cost change on this section is $`S^-_j`$, attained
by assigning the smallest factors to the section in an adapted basis.
For a flag, all induced grades lie in their own modulus intervals.
Conversely any one such modification can be realized using a basis
adapted to the old flag, leaving other diagonal blocks unchanged.
Apply Lemma 2.1. Equality here is permitted, unlike at the boundary
between distinct stages. $\square$

**Corollary 7.2 (sharp mean bound in high rank).** There is an absolute
$C$ such that if every grade has rank one or rank at least $Cp^2$,
then for **every** prescribed increasing sequence of slopes the maximum
survival probability over semistable shapes is exactly
$\mathcal W(\mathcal U)$, using all the grades. For a bounded number
of grades, with all ranks greater than one tending to infinity and $p$ in
this range, the identity holds with probability tending to one for
Haar-random unimodular shapes, also conditional on semistability.

**Proof.** [Shapira and Weiss, Proposition 3](https://www.numdam.org/item/10.1016/j.crma.2014.08.019.pdf#page=2)
give an absolute $`C_1`$ such that, with probability tending to one
on unimodular lattices, simultaneously in $1\le j\lt n$,

```math
v^{1/j}\ge (n/C_1)^{(n-j)/(2n)}
```

for every section of rank $j$. Choose $C$ large enough for positive
measure in every indicated rank and $`C\ge C_1`$. This implies the test
of Theorem 7.1 with $m=p$. Every modified grade at every time then
has both endpoints equal to its mean. Choose such shapes separately,
scale to the desired slopes and take an orthogonal direct sum.
This attains the upper bound. The same estimate and a union bound
give the probabilistic assertion since the stronger event itself
implies semistability. $\square$

The largest uniformly semistable modulus achievable by **some** shape
in rank $n\ge2$ is of order $\sqrt n$ as $n$ grows. The lower bound
is the same argument with integer $m$ in place of $p$. For the upper
bound, a box of side $1+\eta$ in orthonormal coordinates has volume
greater than one, so two points coincide modulo the lattice by
integration over a fundamental domain. Their difference has length at
most $\sqrt n(1+\eta)$. Let $\eta$ decrease to zero and use $j=1$
to get $m\le n^{n/(2(n-1))}$. This order estimate concerns uniform
semistability. Individual word laws can be decided by weaker tests.


## 8. Sharp extrema over shapes

Here is a second regime with explicit extrema, **both** lower and upper.
It includes small or mixed ranks. Normalize each grade separately to
volume one. For a residual space $W\le L/pL$ let $S(W)$ be its inverse
image. Put $`b_L(W)=\lambda_{\min}(S(W))`$. The dual residual space
$W^\circ$ is the annihilator in $`L^*/pL^*`$. Testing integrality gives
$`pS(W)^*=S_{L^*}(W^\circ)`$. Hence the last slope is
$`T-b_{L^*}(W^\circ)`$. At a vulnerable cut put $`\theta_i=T-g_i`$.
The failure test becomes

```math
b_{L_i^*}(W_i^\circ)+b_{L_{i+1}}(W_{i+1})\le\theta_i
```

with normalized shapes on this line. Both summands are nonnegative.

**Theorem 8.1 (extrema near the threshold).** Let $`n_0=\max_i r_i`$ and
$`\epsilon=1/(100n_0^3)`$. Suppose every vulnerable cut satisfies
$`0\le\theta_i\le\epsilon`$. Over all semistable quotient shapes the
following extrema are attained.

* The **minimum** is the probability for cubic grades. It equals the
  probability that, at no vulnerable boundary and time, the left
  annihilator and the right residual space both contain a coordinate
  line in their respective bases.
* The **maximum** is $\mathcal W(\mathcal U)$, here exactly the mass
  avoiding all $`E_i`$ at vulnerable boundaries. Normalized root lattices
  $`A_{r_i}`$ attain it after restoring the old scales.

At $`\theta_i=0`$ on all vulnerable boundaries, the minimizing shapes
are precisely cubic and the maximizing ones precisely stable on every
grade incident to such a boundary. Other grades are free. The constants
below provide a sufficient neighborhood, with no optimality claim
for its width.

### An integral basis for nearly minimal sections

**Lemma 8.2.** In any unimodular semistable lattice of rank $n$,
$`n\le n_0`$, all rational subspaces of cost at most $\tau=n\epsilon$
are simultaneously coordinate in one integral basis.

**Proof.** Write $c$ for cost. It is nonnegative, submodular and zero
on zero and the whole space. The generating family is finite by
exterior discreteness. Let $\mathcal D$ be the family of all sums of
intersections of generators, including the empty operations. Each
intersection needs at most $n$ terms by descending dimension. Each
sum likewise needs at most $n$ terms. Since either meet or join costs
at most the sum, members of $\mathcal D$ cost at most $K=n^2\tau$.

We prove the distributive identity
$A\cap(B+C)=(A\cap B)+(A\cap C)$ for triples in $\mathcal D$.
Set

```math
D=(A\cap B)+(B\cap C)+(C\cap A),\qquad
A'=(A\cap(B+C))+(B\cap C)
```

and define $B',C'$ cyclically. These spaces contain $D$, have pairwise
intersection $D$, and each is contained in the sum of the others.
Indeed if $a+u=b+v$ with $u\in B\cap C$ and $v\in A\cap C$,
then $a-v=b-u\in A\cap B$. Also $a=b+c$ in $A\cap(B+C)$ implies
$b\in B\cap(A+C)$ and $c\in C\cap(A+B)$. The reverse containments
needed for the intersections follow from the definition of $D$.

Each primed cost is at most $5K$ by summing the costs in its formula. For any two primed spaces, after
projecting away from $D$, the product of the sines of their principal
angles is at least $2^{-10K}$. In detail, for spaces $U,V$ with meet
$D$ the ratio

```math
2^{c(D)+c(U+V)-c(U)-c(V)}
=\frac{\prod_j\sin\phi_j}{[L_{U+V}:L_U+L_V]}
```

follows by concatenating lifted bases modulo $`L_D`$. The volume
contraction is the product shown, by taking orthonormal bases on
both projected spaces and diagonalizing their cross Gram matrix by
singular values. Nonnegativity of the other costs proves the bound.
Since $10K\le1/10\lt\log(2/\sqrt3)$, absolute inner products of unit
vectors in different projected primed spaces are strictly less than
$1/2$. Three such spaces have direct sum. Expand the squared norm
of a putative zero sum and use
$`\sum x_i^2\ge\sum_{i\lt j}x_i x_j`$ for three lengths. Strictness
rules out cancellation if at least two lengths are positive.
But each space lies in the sum of the others. They are all zero
modulo $D$. Thus $A'=D$. Intersect with $A$ and subtract the two
summands $A\cap B,A\cap C$ already inside $A$. The remaining term
lies in $A\cap B\cap C$, proving the identity.

This proves closure under intersection too. Distribute intersection
with a sum one summand at a time, all partial sums still in
$\mathcal D$, then distribute on the other side. The final terms are
intersections of generators. Thus $\mathcal D$ is a finite distributive
lattice. For two of its members the defect in the displayed volume
formula is at most $2K\lt1$ bit, so the index is one. All joins
are actual sums of their integral sections.

For completeness, list the nonzero join-irreducibles in an order
extending inclusion. These are the elements not expressible as a
join of two strictly smaller ones. For each $J$ let $J^-$ be the sum
of all elements properly below it. Lift a basis of $`L_J/L_{J^-}`$
to $`L_J`$. Every element is the join of the irreducibles it contains
by finite descent. The intersection of $J$ with the sum of preceding
irreducibles is $J^-$ by distributivity and the chosen order.
Exact integral sums therefore make the concatenated lifts an integral
basis, and the lifts indexed below each element span its full section.
$\square$

### Proof of Theorem 8.1

If $`b_L(W)\le\epsilon`$, an attaining section of rank $j$ has volume
at most $2^{j\epsilon}\lt p$. Its index in the corresponding section
of $L$ is a power of $p$ and the latter has volume at least one.
The index is therefore one. In particular $`b_L(W)\le\epsilon`$ if and only if $W$
contains the reduction of a nonzero old section of rank $j$ and cost
at most $j\epsilon$. The reverse implication uses the old section
itself. All such sections cost at most $\tau$.

A dual section has the same volume as its primal annihilator, by
unimodularity and quotient duality. Lemma 8.2 therefore supplies a
**single** basis in each grade making all relevant primal sections
coordinate and all relevant dual sections coordinate in the dual
basis. Couple its uniform residual flag with the coordinate flag
experiment on a cube by this basis identification. Every failure
forces a pair of coordinate lines as in the theorem. For a cube these
lines suffice, since each has length one. Thus the cubic failure event
contains every coupled failure event. This proves the minimum without
any independence assumption between the two sides of one grade.

More precisely, in these adapted bases the minimum is attained exactly
when at every vulnerable cut

```math
\max_j\log\lVert e_{i,j}^*\rVert+
\max_k\log\lVert e_{i+1,k}\rVert\le\theta_i .
```

Sufficiency follows by using the indicated lines. For necessity use
the single adjacent swap in §6 and prescribe its left annihilator and
right residual line arbitrarily among the coordinate pairs. All other
states are safe. Equality of probabilities under containment, with
positive mass at every outcome, forces failure here. The low-price
sections just proved to exist have rank one since their reductions
fit in lines. The adapted basis then identifies their primitive
generators up to sign. This proves the inequalities. At zero allowance,
unit basis lengths and volume one force orthogonality by equality in
Hadamard's inequality, also if it is the dual basis that has unit lengths.

For the maximum, a pair other than $`(r_i,0)`$ has mean separation at
least $`T/n_0-\theta_i\gt0`$ at the vulnerable boundary. Equality with
this bound on word mass holds exactly when every proper nonzero
dual section on the left and primal section on the right has mean
strictly above $`\theta_i`$, at each such boundary. Indeed away from
$`(r_i,0)`$ one of the two residual spaces in the failure test is proper,
so the low-price argument proves sufficiency. A low dual section can
be put in a residual annihilator of dimension $`r_i-1`$ before touching
the right. Then finish the right before the last left drop. For a low
primal section take one right drop retaining it, then finish the left
and then the right. With other grades outside in reverse order,
these words avoid all forbidden pairs but lose this cut, proving
necessity. At zero allowance the condition reduces to stability, which
is dual invariant.

For existence take the sum-zero sublattice $`A_n`$ in $\mathbb Z^{n+1}$,
of covolume $\sqrt{n+1}$ by the basis $`e_j-e_{n+1}`$. Each section
of rank $j$ has squared volume at least $j+1$. In its integer row basis
choose $j$ independent columns. Each of them can be replaced by some
outside column keeping independence, since the columns sum to zero.
Use the resulting $j+1$ nonzero integral minors in Cauchy–Binet.
After normalization the section cost is at least

```math
\frac12\left(\log(j+1)-\frac jn\log(n+1)\right)
\ge\frac{j(n-j)}{4(n+1)^2\ln 2}.
```

The latter follows by bounding the second derivative of $\log(1+x)$
on $`[0,n]`$ and comparing with the chord plus a quadratic vanishing
at the ends. For $1\le j\lt n$ this exceeds $n\epsilon$.
Complementary primal sections give the dual bounds as well.
These grades attain the maximum. $\square$

### Computing the sharp minimum without internal flag enumeration

In a cubic grade of width $n$ let $A$ be the first drop count with
a coordinate line in $`W_A^\circ`$, and $B$ the last with a coordinate
line in $`W_B`$. At a vulnerable boundary, right drop number $`B_{i+1}+1`$
must precede left drop number $`A_i`$. Thus one only needs the joint
law of $(A,B)$ per grade and the word recurrence.

Here is an explicit formula. Write $`[n,j]_p=G(j,n-j)`$ for the Gaussian
binomial, zero for impossible dimensions. Compute
$\Pr(A\le a,B\ge b)$ by inclusion-exclusion on nonempty coordinate
sets $I,J$ of sizes $u,v$ and overlap $t$. Use sign $(-1)^{u+v}$ and
multiplicity $\binom nu\binom ut\binom{n-u}{v-t}$. Set $x=n-a,y=n-b$.
Divide the following counts by the number of nested pairs of dimensions
$x,y$, namely $`[n,\max(x,y)]_p[\max(x,y),\min(x,y)]_p`$.

* For $x\ge y$ the count vanishes unless $t=0$, then it is
  $`[n-u-v,x-v]_p[x-v,y-v]_p`$. Choose $`W_a`$ between $`E_J`$ and
  the annihilator of the coordinate forms in $I$, then $`W_b`$ between
  $`E_J`$ and $`W_a`$, where $`E_J`$ is the coordinate span.
* For $x\lt y$, set $h=v-t$. Sum over feasible intersection dimensions
  $`z=\dim(W_a\cap E_J)`$ the terms

```math
[h,z]_p[n-u-h,x-z]_p p^{(h-z)(x-z)}
[n-x-v+z,y-x-v+z]_p .
```

  Inside the annihilator of $I$, the allowed part of $`E_J`$ has
  dimension $h$. Choose the intersection, the image modulo this part
  and a graph into its quotient by the intersection. Then choose
  $`W_b`$ above $`W_a+E_J`$. These choices give the four factors.

Nested pairs are uniform by transitivity. Finite differences recover
the desired law. This calculation uses polynomially many integer
operations per grade for its table. Combining the tables and counting
words can still be expensive.

### An exact, finite description for arbitrary gaps

**Theorem 8.3 (shape chambers).** Fix $p$ and the ordered ranks.
In variables $`u_i=2^{2g_i}\gt1`$ there is an effectively constructible
finite semialgebraic partition on which the **entire set** of attainable
probabilities is constant. In particular infimum and supremum are
attained, with an exact decision procedure for algebraic $`u_i`$.
The same is true for the set of attainable passing patterns of
words and internal flags, up to basis labeling.

**Proof.** A normalized semistable grade has a uniformly bounded
integral basis in the Euclidean metric. After choosing a saturated
prefix, the quotient has volume at most one by semistability.
The box argument of §7 gives a primitive next vector of length at
most $\sqrt n$ in this quotient. Lift it and round its earlier
Gram–Schmidt coefficients to at most one half in absolute value
in reverse order. The new prefix is saturated. All orthogonalized
lengths are at most $\sqrt n$, so every resulting Gram matrix has
trace at most $H=n^2(1+n)$ and determinant one. Use the compact
chart of positive definite matrices satisfying these two bounds
(trace bounded above, determinant fixed). The least eigenvalue
is at least $H^{-(n-1)}$.

A section of volume at most $p^n$ has integral exterior coordinates
bounded in Euclidean norm by $p^n H^{j(n-1)/2}$ in rank $j$, by the
eigenvalue bound. Enumerate these primitive decomposable exterior
vectors, identifying signs. To do this by finite rational linear algebra, observe that
the kernel of wedging with a nonzero candidate must have dimension
$j$, in which case taking a basis of that kernel shows it is a
scalar multiple of its top wedge. Use the saturated integral basis
of the kernel to compute its Gram determinant. This list detects
all violations of semistability since any such volume is below one.
It also suffices for every current first or last slope. For a first
slope the attaining modified section has volume at most $p^j$ by
the full mean. For a last slope its kernel section has volume at
most $p^n$, since the last slope is nonnegative and total volume
is at most $p^n$. Include the zero kernel. The underlying old
sections have no larger volumes. For any residual subspace multiply
an old section volume by $p$ raised to the codimension of the
intersection in its reduced section. This computes the exact current
volume including saturation.

Thus the chart, semistability and all tests of endpoint order are
finite Boolean combinations of polynomial signs. Use squared volumes,
clear positive denominators and raise to common integer powers.
After normalization only the adjacent factors $`u_i`$ enter.
Every tuple of shapes in the charts is realizable by a scaled
orthogonal sum. For each possible truth pattern project its
realization set to the $`u_i`$ by real quantifier elimination.
Refine the resulting finite family by membership. Theorem 5.1 gives
a fixed rational count for each pattern. This proves the claim,
including ties. Attainment alone also follows because the range is
a nonempty finite subset of multiples of $`1/f_d`$. $\square$

This theorem describes sharp bounds implicitly for intermediate
parameters. It gives no practical complexity guarantee. With arbitrary
real gaps it is a description by signs, not an algorithm for comparing
unpresented real numbers.


## 9. Other arithmetic paths

**Proposition 9.1 (partial flags).** Allow prescribed positive drops
$`k_t`$ summing to $d$ between $M$ and $pM$, of indices $`p^{k_t}`$.
For drop $t$ let $`a_{ti}`$ be its allocations to the marked pieces
of §5, with row sums $`k_t`$, column sums $`n_i`$. Write $`d_{ti}`$ for
the dimension remaining in piece $i$ just before that drop. For
each fixed tuple of internal partial flags of these dimensions,
the multiplicity is

```math
p^{\sum_t\sum_{i\lt j}a_{ti}(d_{tj}-a_{tj})}.
```

Keep exactly the tuples passing the state tests at the prescribed
times. Without tests the sum is $`G(k_1,\ldots,k_l)`$ for $l$ drops.

**Proof.** Split the current filtered vector space algebraically.
Build the next subspace by adding the prescribed residual pieces in
increasing order. Each retained vector in piece $j$ lifts freely
modulo the already built earlier subspace, a choice in a quotient
of dimension $`\sum_{i\lt j}a_{ti}`$. A graph map specifies exactly
one lift of the whole piece. Multiply, then repeat. Forgetting the
old filtration gives the partial flag count by dividing complete
flags by the number of refinements of each drop. $\square$

Conditional on allocations, the internal partial flags are independent
uniform, with repeated dimensions suppressed. At guaranteed cuts one
gets a product **conditional** on the group schedules, then averages
over those schedules. For a single marked cut of rank $r$ the
universal test for a prescribed partial chain is especially simple.
At cumulative dropped dimension $h$ apply Theorem 3.2 to type
$(1^{d-h},p^h)$. Take the conjunction over visited dimensions.
Every lattice of each such type occurs by extending the subspace.
The stage can thus be protected even when the complete-chain test
fails.

### General finite quotients

For any bottom $K\subseteq M$, put $`G_0=M/K`$. A chain of prescribed
indices or successive quotient types is a chain in the subgroup
lattice of $`G_0`$. With $I(H)$ the marked-cut test on the inverse
image of $H$, set $`C_0(G_0)=I(G_0)`$ and other initial counts to zero.
Use

```math
C_{t+1}(J)=I(J)\sum_{H\supsetneq J:\ H/J\ \mathrm{allowed\ at}\ t+1}
 C_t(H).
```

Take the count at zero, divided by the same count without tests
when nonzero. The last step partitions the paths, proving exactness.
This includes repeated prime powers, and superlattice chains after
reversal. Prescribed endpoints at both sides of $M$ can also be
handled in a common finite interval by taking their sum and
intersection, specifying incidence in either direction at each step.
Require finite choices and fix the number of steps. A bare quotient
type without its embedding need not determine $I$. If the bottom
varies over a fixed type of exponent $e$, it is enough to sum over
the corresponding subgroups modulo $eM$. Unmarked type counts
belong to [Hall theory](../neighbors.md#arithmetic-persistence).

In the scalar interval $mM\subseteq N\subseteq M$, a split into
two algebraic pieces modulo $m$ gives $A\oplus B$. Given descending
internal subgroup chains $`A_t,B_t`$, the lift multiplicity is the size
of the solution group of compatible homomorphisms

```math
f_t:B_t\longrightarrow A/A_t,\qquad
f_t|_{B_{t+1}}=(A/A_{t+1}\longrightarrow A/A_t)\circ f_{t+1}.
```

This follows by taking graphs as in §3. Filter the solutions further
if prescribing the isomorphism type of each step. The subgroup
recurrence remains valid without a splitting. Chinese remaindering
separates the primary choices for a fixed schedule of local indices.
Euclidean tests apply **after** recombination. Two cautions are sharp.

**Two primes can couple separated groups.** Let $p\lt q$ be primes,
$m=pq$. Take four orthogonal lines, grouped into two consecutive
pairs, each with length ratio $c$ satisfying $q\lt c\le pq$. Make
the middle ratio greater than $pq$. Prescribe one $p$ drop, all
four $q$ drops, then three $p$ drops. At each prime the deletion
word law is that of §5, independently, because each step changes only
one primary component. For each pair the first line can catch the
second only when it has received both primes and the second neither.
This can happen precisely if the initial $p$ drop hits that first
line and its $q$ drop precedes its partner's. During the final
$p$ drops both lines already carry $q$. Thus the two group failures
are disjoint and each has positive probability. The product of
the marginal survival probabilities is wrong despite the guaranteed
middle cut.

**A repeated prime can bias even a marginal flag.** In
$A=(\mathbb Z/p^2)^2$, $B=\mathbb Z/p^2$, take uniform composition
series of $A\oplus B$. Fix an internal series $`A_0,\ldots,A_4`$
in $A$. The series in $B$ is unique. If its two drops occur after
$j,k$ drops in $A$, $0\le j\le k\le4$, the multiplicity is

```math
p^j \lvert(A_j/A_k)[p]\rvert ,
```

where $`[p]`$ denotes elements killed by $p$. Indeed before the first
drop choose the final image $x$ of $1$ in $`A/A_j`$. Before the second
choose a $p$-torsion image of $p$ in $`A/A_k`$ reducing to $px$.
One exists by multiplying any lift by $p$. The displayed torsion
group acts freely and transitively on the choices, and reductions
force all other values. Compare
$`A_1=\langle p e_1,e_2\rangle`$, $`A_3=\langle p e_2\rangle`$,
with $`A_2=pA`$ or $`A_2=\langle e_2\rangle`$.
For $(j,k)=(0,2),(2,4)$ the first option gives $p^2$ torsion
elements versus $p$ in the second. All other terms agree, since
intervals involving $`A_2`$ then have length at most one.
So even after summing over shuffles the induced series is nonuniform.

## 10. Exact certificates

[Implementation](../src/lattice_filtration_equations/persistence.py) · [Tests](../tests/test_persistence.py) · [Lean model](../lean/LatticeFiltration/ArithmeticPersistence.lean)

The public operation consumes a previously established filtration.
For adjacent ranks $r,s$ and positive squared quotient covolumes
$A,B$, the gap is $\log(B^r/A^s)/(2rs)$. Thus the certificate checks

```math
B^r\gt m^{2rs}A^s .
```

If $B^r/A^s=u/v$ in lowest terms, the greatest safe integer is
$`\lfloor\sqrt[2rs]{\lfloor(u-1)/v\rfloor}\rfloor`$.
Subtraction **before** division handles the open endpoint. Equivalently
verify $A^s t^{2rs}\lt B^r\le A^s(t+1)^{2rs}$ for the reported $t$.
Take the minimum across cuts, or `None` for an unbounded interval.
No prime factorization or floating-point logarithm is needed.

```pycon
>>> from lattice_filtration_equations import canonical_filtration, stage_persistence
>>> stages = canonical_filtration(((1, 0, 0), (0, 4, 0), (0, 0, 100)))
>>> proof = stage_persistence(stages, modulus=2)
>>> proof.guaranteed_ranks, proof.vulnerable_ranks, proof.block_ranks
((2,), (1,), (2, 1))
>>> proof.boundaries[0].at_equality, proof.max_guaranteed_modulus
(True, 1)
>>> proof.all_stages_preserved, proof.verify(stages, modulus=2)
(False, True)
>>> [s.rank for s in canonical_filtration(((4, 0, 0), (0, 4, 0), (0, 0, 100)))]
[0, 2, 3]
>>> [s.rank for s in canonical_filtration(((1, 0, 0), (0, 4, 0), (0, 0, 400)))]
[0, 1, 2, 3]

```

The last two inputs double the first or the last generator respectively.
The same vulnerable line disappears in one inclusion and survives in
the other. The endpoints zero and the whole space are implicit.
`all_stages_preserved` quantifies over the interval and allows new stages.

```pycon
>>> from fractions import Fraction
>>> from lattice_filtration_equations import StagePersistence
>>> external = StagePersistence.from_quotients(((17, Fraction(1, 3)), (4, 10**8)), modulus=6)
>>> external.guaranteed_ranks, external.block_ranks
((17,), (17, 4))

```

This second example assumes the two certified grades. It makes no
rank-21 discovery claim. Given a checked `GeneralFlagGeometry` one can
pass `((q.rank, q.det_squared) for q in flag.quotients)`. The stage
entry point also checks the initial stage, cumulative ranks and
telescoping squared determinants, accepting both [integer stages](../src/lattice_filtration_equations/filtration.py)
and [rational small filtrations](../src/lattice_filtration_equations/crystal_filtration.py)
via `.stages`. Replay compares the supplied arithmetic profile and
the modulus and checks the cutoff brackets. It deliberately cannot
authenticate bases, metric, saturation, or semistability from these
numbers. Two valid flags with identical numerical profiles have the
same arithmetic certificate.

### What a verifier needs

| Claim | Additional evidence or check |
| --- | --- |
| The input flag is canonical | Use an independent projected-block proof, e.g. [general flag control](../src/lattice_filtration_equations/general_flag_control.py), or a tight polygon proof with the attaining saturated flag. [Geometric certificates](../src/lattice_filtration_equations/geometric_certificates.py) with nonunit slack need a separate margin argument. |
| Some allowed modification loses the span | For a failed cut retain an integral adapted completion in $M$. Multiply the prefix by $m$ as in §3. This constructs a witness without discovering the new flag. The profile alone gives existence, without coordinates. |
| A supplied $N$ lies in the interval | For rows $C$ in an $M$ basis check full rank, integrality of $C$ and of $mC^{-1}$. Clear denominators or normalize by $`t_1`$ for commensurable inputs. Verify any Smith witnesses by unimodular transforms and divisibility. |
| This particular cut survives or fails | Use the section and projected bases with strict endpoint bounds or the two competing secants of §3. A certificate of the entire new flag can instead be checked for span membership by rational row spaces. |
| A whole path retains a cut | Bind each comparison to its two lattices and the same rational span. For nested modulus steps $`m_j`$ use their product up to each time, or compose lower and upper log allowances additively. A tighter option is to recompute the endpoint type from the initial lattice at every time. |

A chain of local certificates using **updated** gaps works by induction
only if it continues to track the same span. A final homothety says
nothing about the intermediate states. [Local degree data](../src/lattice_filtration_equations/local_degrees.py)
provide signed section indices and determinant changes, with left/right
ratio convention. Use the reciprocal if transporting left to right.
These do not determine endpoint slopes when a block splits.
[Block flag control](../src/lattice_filtration_equations/block_flag_control.py)
uses the same exact power comparison for a different quantifier.
[Certified geometry](../src/lattice_filtration_equations/certified_geometry.py)
keeps track of typed maps and metric witnesses. Reusing an equation
graph alone has no such force.

## 11. Incremental computation

**Theorem 11.1 (reconstruction with bounded discovery rank).** Given
a lattice $N$ and proposed rational cuts
$`0=U_0\subsetneq\cdots\subsetneq U_l=E`$, let $`b_j`$ be their consecutive
rank differences. Suppose the canonical flag in each
$`N[U_j/U_{j-1}]`$ is supplied or can be found. Then the following
procedure reconstructs the canonical flag of $N$ if and only if
all cuts are canonical. Without prior persistence certificates it can
verify the cuts as part of the procedure.

1. Choose a basis of $N$ adapted to the cuts. In rows of a fixed
   reference basis write its blocks as $`C_j`$. If the input basis is
   $C$ and the cut is given by column equations $H$, solve the
   integral kernel $xCH=0$ after clearing denominators. A Smith
   reduction gives a basis and completion. Start with the largest
   proper section and continue inside it. These kernels are saturated,
   and nested basis changes extend by the identity on the later rows.
2. In this basis take the Gram matrix on each prefix. With preceding
   block Gram $P$, cross term $R$ and new diagonal $S$, the current
   metric is $S-R^\top P^{-1}R$ (just $S$ initially).
   [Subquotient geometry](../src/lattice_filtration_equations/derived_certificates.py)
   implements the distinction between an integral projection map and
   the rational orthogonal lift.
3. Independently solve the local problems. For a local stage with
   row basis $D$, take **all** earlier $`C_i`$ and the rows of $`DC_j`$.
   For a single adapted output basis use the block diagonal product
   of the local unimodular basis changes with the adapted matrix.
4. Verify local canonicality and all strict boundary comparisons by
   squared powers. Drop duplicate endpoints. Multiply successive
   squared covolumes to recover the cumulative ones. In a verifier that accepts local proofs,
   recheck the proposed basis changes, prefix spans, Schur complements,
   local semistability proofs and strict inequalities. This path does
   not require a separate global discovery run.

**Proof.** The prefix condition identifies the quotient group with
the free module on the current rows. The Schur complement computes
exactly its projected metric. Step 3 gives its full inverse image
because the kernel is the preceding prefix. The preimage of a
saturated subgroup is saturated and determinants multiply.
Changing a lift by a kernel vector leaves the preimage unchanged.
Lemma 2.1 proves both directions and the verification rule.
Failure of a strict comparison rejects the proposed decomposition,
even if the local flags themselves are correct. $\square$

For rational input of bit length $B$ with represented cuts, let
$`B_j`$ denote the actual local input sizes. Apart from basis adaptation,
rational matrix operations, verification and output, the discovery
work is bounded by

```math
\sum_{j\ \mathrm{unresolved}} C(b_j,B_j)
\le l\max_{b\le b_{\max}, B'\le B_{\max}} C(b,B'),
```

where $C$ is an available solver's cost and the maxima concern the
unresolved sections. With none, discovery cost is zero.
All global linear algebra still involves the ambient coordinates.
This bounds calls to a discovery solver. It gives no speedup or fixed-parameter
tractability claim for arbitrary solvers. Exact arithmetic can grow
and budgets can be exhausted. Guaranteed cuts only reduce the largest
problem when they split a block that otherwise needed discovery.

Reuse a stored flag when the *current projected lattice*, including
its metric, is certified identical or carried over by a known integral
isomorphism up to uniform scale. Transport the local bases and lift
again. In particular a pure change in upper off-diagonal Hermite
attachments preserves the diagonal quotient calculation. It can change
the lifts. Equal determinant alone cannot justify reuse, as §6 shows.
An exact uniform semistability certificate from §7 also suffices to
avoid searching inside a single such grade.

### An executable rank-four reconstruction

[Run the example](../src/lattice_filtration_equations/persistent_sections.py)
with `python -m lattice_filtration_equations.persistent_sections`.
The old squared lengths are $1,1,16,16$. In original coordinates use
the rows $(2,0,0,0),(0,1,0,0),(1,0,1,0),(0,0,0,2)$ for $N$.
They contain $2M$ and are adapted at rank two. The third row has
squared length $17$ and projects to squared length $16$. Both old
grades split. The new rank-three stage includes a lift of the third
axis, whereas the third unit vector itself is absent from $N$.

```pycon
>>> from lattice_filtration_equations.persistent_sections import worked_example
>>> plan, result, original_rows = worked_example()
>>> plan.block_ranks, result.ranks, result.verify()
((2, 2), (0, 1, 2, 3, 4), True)
>>> tuple(int(q.det_squared) for q in result.quotients)
(1, 4, 16, 64)
>>> original_rows[:3]
((0, 1, 0, 0), (-2, 0, 0, 0), (1, 0, 1, 0))

```

The reusable module operation
`refine_small_sections(lattice, adapted_rows, ranks)` expects coordinates
in **$N$'s basis**, with both endpoint ranks. It validates the adapted
unimodular frame, solves projected sections of ranks one through three
using `canonical_small_filtration` and passes the lifted flag to
`certify_general_flag`. Its current total rank limit is eight from
the latter verifier. The example uses identity adapted rows in $N$
then multiplies back into $M$. A false cut or an exhausted budget can
raise an exception. Only a verified geometric obstruction proves actual
failure. The simple integer solver still supports arbitrary positive
diagonal data and general rank two. Neither solver was extended to
unrestricted discovery. See [reconstruction tests](../tests/test_persistent_sections.py).


## 12. Sources, proof scope and paper potential

The starting point was main [66b082a](https://github.com/kummahiih/python-lattice-filtration-equations/commit/66b082a252034ec04a5e39f4d0439db8bc08c2ae),
the merge of PR 409. The [annotated bibliography](../neighbors.md#arithmetic-persistence)
gives primary references and the sign conventions behind the following
assessment.

**Established ingredients.** Grayson's splicing, the submodular
price criterion, Chen's height comparison, local building distances,
finite flag cells, weighted shuffles and Hall counts precede this work.
Chen's inclusions applied in both directions already give the
one-coordinate sandwich. The induced exterior filtration argument
in Theorem 4.2 is a short further deduction. The root lattice estimate
also occurs in the arithmetic-control work. The high-rank estimate
used here is Shapira and Weiss's.

**What came from the repository.** The [OpenAI Math source](openai-math-neighbors.md#389-which-stages-survive-every-chain)
records the finite prime-chain correspondence. PR 409 supplied the
Euclidean prime threshold, common prices, simultaneous witness and
graded interleaving multiplicity. [Local degrees](local-degrees.md)
and [shifted sections](shifted-sections.md) supplied the subquotient
accounting and sharp section bounds. Theorem 3.1 is their direct
extension. The gap sufficiency and the dimension reduction alone
would make a short application of established theory.

| Published work and pinned verification source | Relation to this chapter |
| --- | --- |
| [Arithmetic control v4](https://certxiv.org/abs/certxiv:2612.00067v4), Lemma 3.1, Theorem 3.2 and Lemma 3.3 · [AClaims](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/AClaims.lean) | Prescribes an exact flag and counts single embedded subgroups. We permit refinement, bound the whole interval and count histories. The off-diagonal factors differ because a path specifies the later residual spaces. |
| [Forced stages v1](https://certxiv.org/abs/certxiv:2612.00231v1), Theorems 1 and 7 · [Extrema](https://github.com/kummahiih/forced-lattice-stages-lean/blob/19861543b5d62e126016d1eae1be91f22d27f166/ForcedLatticeStages/Extrema.lean) | Mixed readings restrict feasible pairs of records. A fixed bottom produces another compatibility problem. A full Smith orbit instead has a common worst pair at each cut. |
| [Finite prices v1](https://certxiv.org/abs/certxiv:2612.00235v1), sections 2 and 8 · [Stage](https://github.com/kummahiih/lattice-stage-price-certificates-lean/blob/d81802fcf7cdda21e3b9ec4effc7276d638861f3/LatticeStagePrices/Stage.lean) and [Reduction](https://github.com/kummahiih/lattice-stage-price-certificates-lean/blob/d81802fcf7cdda21e3b9ec4effc7276d638861f3/LatticeStagePrices/Reduction.lean) | The interval and joint-attainment logic explains when one price suffices. Theorem 3.2 constructs the extremizer from arithmetic data. |

**Independently proved here.** The fixed-type extremal formula,
the geometric matching comparison, the survival product and precedence
laws, the precise equality criteria, both shape regimes and the
composite obstructions have proofs above. The [Lean proof map](../lean/README.md#ccxxix--arithmetic-persistence)
specifies the abstract price and integer statements formalized here.
The [geometry package](arithmetic-verification.md#current-results)
proves the universal geometric criterion, the marked law and several
probability bounds. Discovery and the Python implementation remain
separate obligations.
Run `python research/arithmetic_persistence.py` for the separate
[exploratory recurrence](../research/arithmetic_persistence.py) and
its direct 21-flag check. It uses no public counting API.

**Paper assessment.** The strongest independent paper candidate is
the extremal law of marked Euclidean stages along a random prime
chain. Lead with the simultaneous integral basis lemma, the two
sharp envelopes near the threshold and the high-rank exact upper
envelope. The finite shape description closes the existence question
outside those regimes while leaving a substantial quantitative problem.
The searches documented in the bibliography found close antecedents
for several ingredients. They do not establish priority for the
combination or for the near-minimal basis lemma. Independent review
of that lemma and a broader check of reduction theory and Hecke
correspondences should precede a novelty claim.

### Next questions in order

1. Determine the largest uniform neighborhood in Theorem 8.1 and find
   tractable sharp extrema between it and the high-rank regime. Which
   flags of near-minimal sections replace the coordinate coupling?
2. Give a smaller sufficient state for repeated-prime histories, with
   a proved complexity bound. Which quotient types retain a product law?
3. Characterize equality in relative majorization at several ranks
   simultaneously. When can such data justify reuse of a block without
   transporting a full basis certificate?
4. Measure adaptation, local discovery, verification and reconstruction
   separately on a specified family, with identical exact output checks.
