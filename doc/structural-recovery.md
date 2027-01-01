# Which observations determine a canonical filtration?

[Research directions](research-directions.md) · [General theorems in the literature](../neighbors.md#recovering-a-filtration-from-observations) · [Continuation prompt](continuation-prompt.md)

**Overarching research question.** Given a lattice of observation domains,
a notion of size and a submodular cost, which measurements of the cost
determine the system’s canonical stages? Which stages remain identifiable
when measurements have bounded error?

A Euclidean lattice gives one version of the question. We can measure
volumes on coordinate sections, while a canonical stage can lie in any
rational subspace. [Rikula’s thesis (2012)](../neighbors.md#excess-entropy-and-observation-lattices)
motivates another. We can estimate entropy in windows of a sequence,
while dependence can involve scattered positions. In both cases the
choice of what to measure can hide structure.

Three results separate the issues.

1. [Existence](#1-the-full-filtration). The classical Harder–Narasimhan
   theorem gives a unique chain of stages. At a transition several
   domains may tie.
2. [Restriction and stability](#2-restriction-and-stability). For a given
   cost the restricted polygon agrees with the full one exactly when
   every stage is available. The jump in slope bounds how much error
   a stage tolerates.
3. [Identifiability](#3-what-the-readings-alone-determine). A fixed
   family omitting even one domain cannot determine the chain for
   **every** monotone submodular cost. On a Boolean lattice this holds
   even for exact joint entropy values of finite random variables.

[Sections 5 and 6](#5-when-predictive-information-measures-a-lattice-section)
apply these distinctions to the [four papers on coordinate observations](research-directions.md#papers-and-verification).

We give proofs to make the hypotheses visible. The first result is
established theory. The subsequent bounds and constructions are
deductions presented here without a priority claim. They are mathematical
arguments, with no change to the library or its Lean proof coverage.

## 1. The full filtration

Let $\mathcal L$ be a bounded lattice with bottom $0$ and top $1$.
Let $r$ be strictly increasing along strict inclusions, integer valued
and modular, with $r(0)=0$ and $r(1)=d\ge 1$. For a real function $C$
with $C(0)=0$ define its defect by

```math
\Delta_C(A,B)=C(A)+C(B)-C(A\wedge B)-C(A\vee B).
```

Assume $\Delta_r=0$ and $\Delta_C\ge 0$. Thus $C$ is submodular.
It may decrease along an inclusion. Define the cost at price $\lambda$
and its best value by

```math
q_\lambda(A)=C(A)-\lambda r(A),
\qquad \phi(\lambda)=\inf_{A\in\mathcal L} q_\lambda(A).
```

Write $P$ for the lower convex envelope of the points $(r(A),C(A))$
on $[0,d]$. Equivalently, take the lower hull of the infima at the
finitely many occurring ranks. These infima are finite. Indeed, induct
on the rank span of an interval. If it has an interior element $X$,
the two smaller intervals below and above $X$ bound $C$ from below
there. For any $Y$ in the interval use
$C(Y)\ge C(Y\wedge X)+C(Y\vee X)-C(X)$. An interval with only
endpoints starts the induction.

**Filtration theorem.** Every vertex of $P$ has a unique representative
in $\mathcal L$. In order of increasing rank they form the canonical
chain. At any price strictly between the two slopes incident to an
interior vertex, its representative is the unique minimizer. At a
segment slope the minimizers are closed under meet and join, with
least and greatest elements the two endpoint representatives.

**Proof.** The following estimate also handles approximate observations.
For $\lambda\lt\mu$ let $A,B$ have objective values within $u,v$ of
the corresponding infima. Compare $A$ with $A\wedge B$ at $\lambda$
and $B$ with $A\vee B$ at $\mu$. Adding gives

```math
\Delta_C(A,B)+(\mu-\lambda)
\bigl(r(A)-r(A\wedge B)\bigr)\le u+v.
```

In particular **every** exact earlier choice lies below **every** later
choice. At one price the same calculation with equal prices and zero
errors forces the meet and join to tie as well.

At an interior vertex of rank $k$ choose two distinct prices strictly
between its incident slopes. At both prices the supporting line singles
out rank $k$. Any two domains of rank $k$ within $\eta$ of $P(k)$ qualify
in the estimate with $u=v=\eta$. If $2\eta\lt\mu-\lambda$, integrality
forces them to be ordered, hence equal. Domains exist arbitrarily
close to the infimum, so this one domain attains it. The endpoints
are automatic. Applying the estimate to prices on either side of a
segment slope places all its minimizers between the endpoint stages.
Both endpoints minimize there by support. This proves the theorem.

In particular, for consecutive stages $U,V$ and segment slope $s$,
every $U\lt Y\le V$ satisfies
$C(Y)-C(U)\ge s(r(Y)-r(U))$. This is semistability in the lower
polygon convention. Equality inside a segment can give a tied domain
without creating a stage. Taking degree $-C$ gives the upper polygon
and decreasing slopes used in much of the literature.

## 2. Restriction and stability

Let $\mathcal S$ be **any** family of domains containing $0,1$.
Use subscripts $\mathcal S$ for the polygon and best value formed
from these probes alone. No closure under meet or join is needed.

**Restriction theorem.** We have $P_{\mathcal S}\ge P$, and the worst
vertical loss equals the worst loss over prices,

```math
\delta=\max_{0\le x\le d}\bigl(P_{\mathcal S}(x)-P(x)\bigr)
=\sup_{\lambda\in\mathbb R}
\bigl(\phi_{\mathcal S}(\lambda)-\phi(\lambda)\bigr).
```

At an interior vertex $X$ of rank $k$ with adjacent slopes $a\lt b$,
either $X\in\mathcal S$ and the polygons agree at $k$, or

```math
P_{\mathcal S}(k)-P(k)\ge (b-a)/2.
```

Consequently **equality of polygons is equivalent to observing every
stage**. A sublattice of probes has its own nested minimizers by
the filtration theorem. An arbitrary family need not.

**Proof.** Removing points can only raise the lower hull. Supporting
lines give $P(x)=\sup_\lambda(\phi(\lambda)+\lambda x)$ and
$\phi(\lambda)=\min_x(P(x)-\lambda x)$, and likewise on the probes.
Each formula bounds one worst loss by the other.

For $a\le\lambda\le b$ put $U=X\wedge Y$ and $V=X\vee Y$.
Submodularity gives
$q_\lambda(Y)-q_\lambda(X)\ge q_\lambda(U)+q_\lambda(V)-2q_\lambda(X)$.
Support at $X$ with
slope $a$ on the left and $b$ on the right gives

```math
q_\lambda(Y)-q_\lambda(X)
\ge (\lambda-a)(k-r(U))+(b-\lambda)(r(V)-k).
```

At the midpoint price every $Y\ne X$ loses at least $(b-a)/2$.
This raises the entire supporting line by that much if $X$ is absent,
even when the probes interpolate across $k$. A different domain
of the **same rank** loses at least $b-a$, since both rank differences
are positive. If all vertices are observed, convexity forces agreement
between them. For the Euclidean case compare the existing
[finite candidate result](slope-candidate-polygon-translation.md),
including sharpness of the factor of two.

**Stability corollary.** Suppose every probe has a measured value
$\widetilde C$ within $\varepsilon$ of its true cost. Let $Y$ minimize
$\widetilde C-\lambda r$ over the probes, or come within $\tau$ of
the infimum. Then

```math
q_\lambda(Y)-\phi(\lambda)
\le \phi_{\mathcal S}(\lambda)-\phi(\lambda)+2\varepsilon+\tau.
```

Indeed, the measured objective and its infimum each move by at most
$\varepsilon$. At the midpoint price, **every** such $Y$ equals $X$
if $\delta+2\varepsilon+\tau\lt(b-a)/2$. If $X$ is known to be
available, the price loss there is zero, so exact optimization tolerates
$\varepsilon\lt(b-a)/4$. These statements require no submodularity of
the measurement errors. They certify individual stages away from ties.
The measurements alone need not give an upper bound on $\delta$.

**Certifying a measured corner.** Let an observed $X$
attain a vertex of the measured lower polygon $\widetilde P$ at
interior rank $k$. If a bound $\delta\le L$ is available and the
measured slope jump exceeds $2L+4\varepsilon$, then $X$ is a full
stage. This extends the [strict local certificate](slope-polygon-criterion-translation.md)
to restricted, noisy readings.

Indeed, changing each cost by at most $\varepsilon$ moves its envelope
by at most $\varepsilon$. Thus $P\ge\widetilde P-L-\varepsilon$
and $C(X)\le\widetilde P(k)+\varepsilon$. The measured slope jump is
the second difference at $k$ since ranks are integers. The hypothesis gives

```math
P(k-1)+P(k+1)\gt 2C(X)\ge 2P(k).
```

So $P$ has a vertex at $k$, with slope jump greater than
$2(C(X)-P(k))$. A different representative there would contradict
the same-rank bound above.

## 3. What the readings alone determine

Call a stage **identified** by readings on $\mathcal S$ if every cost
in the stated model class consistent with those readings has that
stage. This asks more than whether the restricted polygon happens
to reproduce a particular full polygon.

**Impossibility theorem for fixed probes.** On any lattice as in §1,
fix $\mathcal S$ containing both endpoints. If it omits a domain $X$,
two normalized monotone submodular costs agree everywhere except at
$X$, yet one has no interior stage and the other has $X$ as its only
interior stage. On a Boolean lattice with cardinality rank, both costs
can be joint entropy functions. Thus a fixed family identifies the
chain for every cost in either class exactly when it contains every
domain.

**Proof.** Write $k=r(X)$, $t=r(Y)$ and $u=r(Y\wedge X)$. Take
$f(t)=2^d-2^{d-t}$ and let $a,b$ be its chord slopes on $[0,k]$
and $[k,d]$, respectively. Then $a\gt b$. Set

```math
C(Y)=f(t)+(a-b)(t-u),
\qquad C_\pm(Y)=C(Y)\pm \mathbf 1_{Y=X}.
```

The increments of $f$ are strictly decreasing positive integers.
For incomparable domains the meet and join have the same total rank
as the original pair and spread the ranks strictly farther apart.
Thus $f\circ r$ has submodularity defect at least one on that pair.
Also $u$ is supermodular as a function of $Y$. Apply rank modularity
to $Y\wedge X$ and $Z\wedge X$, then use
$(Y\wedge X)\vee(Z\wedge X)\le (Y\vee Z)\wedge X$.
Hence $t-u=r(Y\vee X)-k$ is monotone and submodular. Changing just
$C(X)$ by one preserves monotonicity and submodularity. Comparable
pairs always have zero defect.

Since $t-u\ge\max(0,t-k)$, the two chords give $C(Y)\ge at$, with
equality exactly at $0,X,1$. For $C_+$ the endpoint chord is the
whole polygon. For $C_-$ the point at $X$ lies one unit below it,
and all other points lie on or above the endpoint chord. The two
segments through $X$ therefore give the full lower hull.

**Entropy realization.** On subsets of a finite set $V$, give each
nonempty $T\subseteq V$ an independent random variable of entropy
$w_T$ bits, shared by precisely the positions in $T$. The joint
entropy on $Y$ is the sum of weights for $T$ meeting $Y$. Unit
weights give $f(t)$ by counting subsets. Add $a-b$ to singleton
weights outside $X$ to get $C$.

To lower only $C(X)$ by one, add to each weight

```math
\Delta w_T=\mathbf 1_{T\supseteq V\setminus X}
(-1)^{|T|-|V\setminus X|}.
```

Indeed the sum of these changes over $T\subseteq A$ is one when
$A=V\setminus X$ and zero otherwise by the binomial theorem.
Subtract the sum for $A=V\setminus Y$ from the sum for $A=V$.
Reversing the changes raises just $C(X)$. All weights stay nonnegative.
Each is realizable by finitely many fair bits and at most one biased
bit. Repeating the resulting random vector unchanged at all times
also realizes these profiles as excess entropies of stationary
processes with zero entropy rate.

The conclusion concerns **scalar readings**. An observed joint law
on a larger set would supply the missing marginal by projection.
The construction allows arbitrary finite alphabets and imposes no
Euclidean realization or fixed hidden-coset law.

## 4. Two sources of the same inequality

### Entropy and observation windows

For finitely many finite-valued variables $Z_i$, take all sets of
positions, $r(A)=|A|$ and $C(A)=H(Z_A)$ in bits. The chain rule gives

```math
\Delta_C(A,B)
= I(Z_{A\setminus B};Z_{B\setminus A}\mid Z_{A\cap B}).
```

This is nonnegative, with equality precisely for conditional
independence. The resulting chain is the principal sequence of
subsets of an entropy polymatroid.

For a stationary finite-alphabet process write $H_n$ for block entropy
and $h$ for entropy rate. For two adjacent blocks of length $n$ the
defect is $2H_n-H_{2n}$. If $H_n-nh\to E$ is finite, it tends to
$2E-E=E$, the excess entropy. This limit measures information shared
across a time boundary. It makes no claim that an optimal domain
is an interval.

[Rikula’s thesis](../neighbors.md#excess-entropy-and-observation-lattices)
varies window length and examines local variation in estimated
entropy rate. Windows are probes. Unions of separated windows can
leave that family, and empirical estimates on a changing sequence
need not come from one stationary law. Even for a stationary source,
$H_n$ has decreasing increments by conditioning. Minimizing
$H_n-\lambda n$ along a finite chain of prefixes can therefore
select an endpoint at every price. The thesis motivates the choice
of scale. The full subset filtration is a further question.

### Euclidean lattice sections

Let $M$ be a Euclidean lattice in its span. Use all subspaces $A$
spanned by elements of $M$, with intersection and sum. Put
$M_A=M\cap A$, $r(A)=\dim A$ and
$C_M(A)=\log_2\mathrm{covol}(M_A)$, using volume in its span and
volume one at rank zero. These sections are precisely the saturated
sublattices. Log squared covolume doubles costs and slopes and leaves
the [canonical stages](slope-polygon-criterion-translation.md) unchanged.

For the principal angles $\theta_i$ between the parts of $A,B$
orthogonal to $A\cap B$,

```math
\Delta_{C_M}(A,B)=
\log_2[M_{A+B}:M_A+M_B]-\log_2\prod_i\sin\theta_i.
```

To see this, extend a basis of $M_{A\cap B}$ to bases of each section.
Keep the common basis once and project the remaining vectors off
its span. The volume of the combined projected bases is the product
of their two volumes times $\prod_i\sin\theta_i$. Indeed, after
orthonormalizing each block, the cross Gram matrix has singular
values $\cos\theta_i$, so the joint Gram determinant is
$\prod_i(1-\cos^2\theta_i)$. The combined original basis spans
$M_A+M_B$, whose volume is the volume of its saturation times the index. Taking
logs gives the formula.

Both terms are nonnegative. Equality requires the sum to be saturated
and the two remaining subspaces to be orthogonal. No choice of
integer coordinate frame is needed here.

## 5. When predictive information measures a lattice section

Now fix the standard metric and coordinate frame on $\mathbb Z^d$.
Let $M$ have finite index, $D=\log_2[\mathbb Z^d:M]$ and
$m\mathbb Z^d\subseteq M$ for a positive integer $m$. In the
[hidden-coset process](research-directions.md#draw-the-coset-once),
choose a uniform coset $Q$ of $B=M/m\mathbb Z^d$ in
$G=(\mathbb Z/m\mathbb Z)^d$ once. At each tick sample a uniform
element $Z$ of that coset independently given $Q$.

For a fixed view $J$ at all ticks let $K=J^c$. Coordinate projection
gives the exact sequence

```math
0\longrightarrow \mathbb Z^K/M_{\mathbb R^K}
\longrightarrow \mathbb Z^d/M
\longrightarrow \mathbb Z^J/\pi_J M
\longrightarrow 0.
```

Indeed, subtracting an element of $M$ matching the visible coordinates
leaves a representative supported on $K$. Its class vanishes exactly
when the representative belongs to the corresponding section of $M$.
Reduction modulo $m$ leaves the last index unchanged. Since the
coordinate unit cells have volume one, the projected excess entropy is

```math
E_J=\log_2[\pi_JG:\pi_JB]
=D-C_M(\mathbb R^K)=I(Q;Z_J).
```

The final equality uses the uniform one-tick law on $G$ and the
conditional uniform law on a projected coset. In particular the
one-tick coordinates are independent before conditioning. Their
entropy rate in view $J$ is $\log_2|\pi_J B|$. The time limit
defining $E_J$ keeps $J$ fixed.

**Comparison and rigidity.** Let $F(s)=\max_{|J|=s} E_J$, and let
$\widehat F$ be its least concave majorant. Write $P_M$ for the
full lower polygon and $P_{\mathrm{coord}}$ for the coordinate sections.
Complementing the view reverses rank, and subtracting the cost
reverses the hull inequality. Thus

```math
\widehat F(s)=D-P_{\mathrm{coord}}(d-s)\le D-P_M(d-s).
```

Equality everywhere holds exactly when every canonical stage of $M$
is a coordinate section. At a single full vertex of rank $k$,
equality at $s=d-k$ forces its unique section to be present by §2.
Then the raw $F(s)$ attains the bound too, with a unique optimizing
view. Between vertices the majorant can interpolate over missing
values. In particular a price need not select every size.

The entire price problem follows from

```math
E_J-\lambda |J|=D-\lambda d-q_\lambda(\mathbb R^K).
```

The maximizing views shrink as the price rises. At a tie they are
closed under union and intersection, with extremal choices given by
the complements of consecutive coordinate stages. Their complements
recover the full chain, taking only vertex stages, exactly under
the equality criterion. Even when that fails they recover the
coordinate chain. No binary quotient, sign symmetry or construction
from triples was assumed.

For prime $m=p$, $E_J/\log_2 p$ is the dimension of the subspace
of $B^\perp$ supported on $J$, by extending linear forms on the
projection by zero. The first size reaching $j\log_2 p$ bits is
therefore the [generalized Hamming weight](../neighbors.md#recovering-a-filtration-from-observations)
of $B^\perp$ at dimension $j$, for $1\le j\le\dim B^\perp$. This concerns the raw
profile. The polygon interpolates between the sizes at its vertices.

[Chapter CCXXVI](coordinate-excess-entropy.md) measures the gap between
these polygons using the quotients of the coordinate chain. The
[published paper (v2)](https://certxiv.org/abs/certxiv:2612.00225v2) gives two lattices
with the same excess entropy in every labeled view but different
canonical polygons. We can still ask which stages they have in common.

<a name="6-next-theorem-to-seek"></a>

## 6. Which stages do all compatible lattices share?

**Which stages are forced by the measured values within a specified
class of models?** Fix a family $\mathcal S$, readings $c_S$ and
error bound $\varepsilon$. Let $\mathcal C$ be the nonempty class of
admissible costs satisfying $|C(S)-c_S|\le\varepsilon$ on every
probe. A stage is **forced** if

```math
X\in\bigcap_{C\in\mathcal C}\mathrm{Stages}(C).
```

For Euclidean lattices take the finite-index sublattices of
$\mathbb Z^d$ with the standard metric and all coordinate readings.
A necessary condition is already visible. Reflecting any single
axis preserves every coordinate reading and carries each canonical
stage to its reflection. A stage common to all compatible lattices
must therefore be invariant under every such reflection. Subtracting
a reflected vector from the original isolates its component along
that axis, so the common subspace must be coordinate. This argument
concerns subspaces, since the lattice points on them may also vary.

### Testing one stage

Let $I$ be the set of axes. Fix a realizable table of all labeled
section indices. The experiment in §5 gives it exactly.

```math
n(A)=[\mathbb Z^A:N\cap\mathbb Z^A],
\qquad \log_2 n(A)=E_I-E_{I\setminus A}.
```

Here $N$ ranges over **all** lattices realizing the table. There are
finitely many, since each contains $n(I)\mathbb Z^I$. Split $I$ into
nonempty parts $S,T$. For each $N$ let $a_N$ be the last slope of the
section $N\cap\mathbb Z^S$ and $b_N$ the first slope of the projection
$\pi_T N$. Use log covolume and the standard metric as in §5.

At price $\lambda$ the span of $S$ uniquely minimizes cost minus
price times rank exactly when $a_N\lt\lambda\lt b_N$. Thus two
different gaps answer two questions.

```math
g=\min_N(b_N-a_N),
\qquad g_{\mathrm{sep}}=\min_N b_N-\max_N a_N.
```

- The span is a stage in every realization exactly when $g\gt 0$.
- One price exposes it in every realization exactly when
  $g_{\mathrm{sep}}\gt 0$.

The [forcing criterion](https://certxiv.org/abs/certxiv:2612.00231v1)
computes the first gap by matching the two sides using the mixed
readings. [Chapter CCXXVII](forced-stages.md#which-two-sides-can-occur-together)
explains the test for finite abelian groups. The gaps agree precisely
when one realization attains both separate extrema. Over a prime field
the [compatibility theorem](https://certxiv.org/abs/certxiv:2612.00232v1)
tests which representations of the restriction and contraction can
occur together. Free combination guarantees equality of the gaps for
every metric in the test. For a [fixed metric](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=16)
one compatible pair of optimizers suffices.

### Prices for a forced stage

Suppose $g\gt 0$. Choose a list using only the table and the metric.
Each realization must have at least one winning price on the list.
The [fourth paper](https://certxiv.org/abs/certxiv:2612.00235v1) gives
two exact answers.

- **Strict exposure.** The shortest list has as many prices as the
  largest pairwise disjoint family of open intervals $(a_N,b_N)$.
  Two intervals touching only at an excluded endpoint need two prices.
- **Maximum clearance.** In each realization take the listed price
  farthest inside its interval. The best possible worst distance from
  a tie is $g/2$. The shortest list attaining it has size equal to
  the largest number of pairwise disjoint **closed** intervals
  $[a_N+g/2,b_N-g/2]$. Every original interval of width $g$ forces
  its midpoint onto the list.

Indeed, disjoint intervals require distinct prices. For open intervals,
take the least right endpoint and choose a price just below it, above
every left endpoint strictly below it. Finiteness makes this possible.
Remove all intervals hit. Those remaining start at or beyond that right
endpoint, so successive intervals selected by their right endpoints are
disjoint. For closed intervals choose the endpoint itself. Shrinking
by $g/2$ at both ends leaves every closed interval nonempty, and a
narrowest interval rules out any larger clearance.

Both list sizes admit a [bound depending only on the boundary order](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=3)

```math
h=\frac{n(S)n(T)}{n(I)}.
```

This counts classes modulo $N$ with a representative supported on $S$
and another supported on $T$. When $h$ is [squarefree](forced-stages.md#when-does-the-distinction-matter),
the boundary is cyclic, the gaps agree and one price suffices.
The general bound applies to all finite abelian groups. Computing a
shortest list may still require costly representation and volume tests.

### Incomplete readings and complete flags

**Missing or noisy labels.** Given a bound on the total index, retain
all realizable tables satisfying the original measurement inequalities.
Assume at least one remains. The stage is forced exactly when the
joint test succeeds for every table. Apply the interval test to the
union of their families.
The individual size bounds add. The [argument in §10.2](https://certxiv.org/abs/certxiv:2612.00235v1)
does not give a single-table bound for this union. See also the
[direct bounds for uncertain readings](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=20).

**The whole filtration.** For one exact table and a fixed diagonal
metric, [§11](https://certxiv.org/abs/certxiv:2612.00235v1) gives three
equivalent conditions.

1. All compatible lattices have the same canonical flag of spans.
2. Each full polygon equals the common coordinate polygon computed
   with that metric.
3. In every realization the successive quotients along the coordinate
   flag are semistable.

Indeed, reflections force a common flag to be coordinate. Now apply
§2 in each realization and the [quotient criterion](coordinate-excess-entropy.md).
The common polygon supplies one price per interior stage, chosen
strictly between adjacent slopes. An individual forced stage need
not have this property.

These conclusions use the lattice model. For general entropy models
§3 shows why window readings alone need additional assumptions on the
source or the observations.
