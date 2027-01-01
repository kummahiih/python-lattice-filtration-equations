# OpenAI Math neighbors for lattice filtrations

[Research directions](research-directions.md#transferring-results-from-openai-math) · [General bibliography](../neighbors.md) · [Our papers](../paper/README.md) · [Continuation prompt](continuation-prompt.md#lattice-stages-under-successive-index-changes)

**Which parts of a large manuscript survive when we keep only the finite
lattice problem?** Start with [changing one prime](#389-which-stages-survive-every-chain).
A paragraph in the introduction to one of 39 manuscripts in a family
suggests an exact threshold for preserving a canonical stage. The
argument below needs only the paragraph and the slope criterion.

**Reading record, 1 January 2027.** At [revision `a2bbc6fd`](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185)
the [catalogue](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md) lists 821 manuscripts in 386 result
families. We screened the catalogue entries and read selected passages
for the eleven families below. OpenAI describes these as
[model-produced research materials](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md) with varying verification
coverage. Titles link to the edition and its citation record. The next
link locates the argument. **Lean scope** is the upstream description
of the formal statements. We have not replayed those projects.

| Starting point here | What to take from the source |
| --- | --- |
| [Arithmetic control of canonical filtrations](https://certxiv.org/abs/certxiv:2612.00067v4) | [389](#389-which-stages-survive-every-chain) chains at a prime and [384](#384-when-do-degree-prefixes-form-the-canonical-flag) evaluation flags |
| [Forced stages](https://certxiv.org/abs/certxiv:2612.00231v1) and [finite price certificates](https://certxiv.org/abs/certxiv:2612.00235v1) | [382](#382-how-much-rank-crosses-a-cut) rank under two errors and [379](#379-what-does-a-shared-label-cost) the cost of shared labels |
| [Coordinate excess entropy](https://certxiv.org/abs/certxiv:2612.00225v2) and [matroid compatibility](https://certxiv.org/abs/certxiv:2612.00232v1) | [114](#114-counting-views-with-zero-excess-entropy) count views and [119](#119-noise-at-one-tick-and-over-time) distinguish time scales |
| [Online geometry of words](https://certxiv.org/abs/certxiv:2612.00054v2) and [ordered sieves](https://certxiv.org/abs/certxiv:2612.00128v4) | [122](#122-what-survives-deletions) deletion traces, [021](#021-how-long-can-a-sieve-row-stay-silent) gaps and [179](#179-can-the-shifts-be-orthogonal) cyclic shifts |
| [Planar attachments](planar-attachment.md) and [channel compression](https://certxiv.org/abs/certxiv:2701.00007v1) | [090](#090-a-test-for-translated-layers) energy of several cosets and [092](#092-what-a-covering-can-guarantee) a covering benchmark |

**Evidence.** A *deduction* has an argument here. An *application* uses
the indicated upstream theorem as a hypothesis. A *question* is a
proposed investigation. None of these labels asserts priority.

## 389. Which stages survive every chain?

[VII.A. Lattice modifications and spaces of sections on the arithmetic tensor curve](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/README.md) · [Introduction](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex#L135-L160) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/389.md)

**Source.** In the introduction, successive steps of index $p$ from
$M$ down to $pM$ encode a complete flag in $M/pM$. We use just this
finite correspondence. The paper studies spaces of sections on an
arithmetic curve. Its formal comparison statements do not certify
the Euclidean conclusions below.

**Deduction.** Let $M$ be any Euclidean lattice of rank $d$, with the
metric fixed, and $p$ a prime. Track a proper nonzero canonical **span**
$V$ of $M$. Use increasing log-covolume slopes, in base two. Write $a$
for the last slope of $M\cap V$ and $b$ for the first slope of the
orthogonal projection of $M$ onto the complement of $V$.

The following are equivalent.

1. Every complete chain from $M$ to $pM$ in steps of index $p$ retains
   $V$ as a canonical stage at every step.
2. One price exposes $V$ uniquely in every intermediate lattice.
3. $b-a\gt\log_2 p$.

The entire interval of common prices is $(a+\log_2 p,b)$.

**Proof.** Each intermediate lattice $N$ lies between $pM$ and $M$.
Conversely every such $N$ occurs, by extending its subspace modulo $p$
to a complete flag. For a rational subquotient of dimension $r$ the
same inclusions hold after taking sections and projections. Its
covolume changes by a factor between $1$ and $p^r$. The last slope
is the largest mean log covolume of a nonzero quotient, and the
first is the smallest such mean for a nonzero section. Thus the
last slope on $V$ is at most $a+\log_2 p$ and the first beyond $V$
is at least $b$. Apply the [strict slope test](forced-stages.md#why-a-single-price-can-fail).

Both extremes occur **together**. Extend a basis of the saturated
section to a basis of $M$. Multiply the section generators by $p$
and keep the other generators fixed. The resulting section is
$p(M\cap V)$ and the projection has not changed. Equality of the
two slopes already loses the vertex. This simultaneous attainment
explains why a common price works here even though it can fail for
[other families of realizations](forced-stages.md).

### Counting the chains that preserve all old stages

Keep the old spans and allow new stages between them. There is a
counting reduction even when a gap fails the uniform test. Let $L_i$
be the old successive quotients with their projected metrics, in
increasing slope order. Each chain induces a descending complete
flag in each $L_i/pL_i$, with the steps interleaved.

To see this, reduce the old flag modulo $p$, obtaining subspaces
$F_i$ in $M/pM$. At the state $W=N/pM$, the current lattice on grade
$i$ is the preimage in $L_i$ of the image of $W\cap F_i$ in
$F_i/F_{i-1}$. Indeed a lift in the old section differs from a lift
in $N$ by an element of $pM$, already in $N$. A hyperplane step drops
the dimension on exactly one grade by one.

For each choice of graded flags and interleaving, test every state.
Keep it if the last slope on each current grade is strictly below
the first slope on the next. This is equivalent to retaining every
old stage, since we can concatenate the current canonical flags of the
grades, and conversely restrict the canonical flag at any retained
stage. Use the [projected metrics](local-degrees.md#5-projected-volume-and-canonical-slopes)
throughout.

If step $t$ drops grade $j_t$, write $d_i(t)$ for the dimension
remaining on grade $i$ just before that step. Sum the following
multiplicity over the retained choices.

```math
p^{\sum_t\sum_{i\gt j_t}d_i(t)}.
```

**Why this weight?** A defining linear form of the next hyperplane
must vanish on all earlier grades. Normalize its restriction on the
chosen grade to the fixed form cutting out the prescribed hyperplane.
Its values on lifts of a basis of the later grades are arbitrary.
Multiply the numbers of choices over the steps. Thus the count uses
the actual projected lattices but needs no further attachment data.
Compare the [fixed-flag count](block-flag-control.md#3-counts-including-off-diagonal-freedom)
and [sharp degree bounds](shifted-sections.md#95-sharp-degree-bounds-for-a-proposed-stage).

**Follow-up in [CCXXIX](arithmetic-persistence.md).** Rechecking
[the original paragraph](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex#L144-L156)
and [history](https://github.com/openai/math/blob/main/history.md)
leaves the attribution above unchanged. The prime threshold and weights
here were repository deductions in PR 409. The new chapter proves
[normalization, independence and factorization](arithmetic-persistence.md#5-counting-complete-prime-chains),
including a precedence order for every tuple of internal flags.
It gives [sharp extrema near the threshold](arithmetic-persistence.md#8-sharp-extrema-over-shapes)
and an exact finite description at arbitrary gaps. The proof uses
Euclidean section volumes and their duals. It requires no result on
the arithmetic tensor curve beyond the elementary flag observation.

[CCXXX](extremal-persistence.md) uses the same elementary correspondence.
The [four-subspace bound](extremal-persistence.md#5-how-much-simultaneous-adaptation-survives)
and [first hyperplane transition](extremal-persistence.md#9-solving-the-large-prime-optimization)
concern Euclidean shapes in this repository.

## 384. When do degree prefixes form the canonical flag?

[The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/README.md) · [§2.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L546-L585) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/384.md)

**Source.** At integer sites, replacing the monomial of degree
$j=kp+s$, $0\le s\lt p$, by $Y^s(Y^p-Y)^k$ preserves every integral
degree prefix and makes divisibility by $p^k$ visible.
[Chapter CCXX](orbit-overlap.md#5-the-same-sites-as-integers) checks
three sites. The following extension is independent of the analytic
claims in the source.

**Deduction.** Evaluate the monomials of degrees zero through $n-1$
at $n\ge2$ distinct real sites of minimum spacing $\delta$. Their
integer span is a Euclidean lattice. Let $\ell_j$ be the length of
the column of degree $j$ after projecting off the lower degrees in the
unweighted metric. Then

```math
\ell_r/\ell_{r-1}\ge\delta/2\qquad(1\le r\lt n).
```

So spacing greater than two makes every prefix canonical. The prefixes
are saturated in the evaluation lattice and their rank-one quotients
have strictly increasing slopes. At two sites the bound is exact.

**Proof.** Let $X$ be diagonal with the sites as entries, $P$ the
orthogonal projection onto degrees below $r$, and $Q=I-P$.
Multiplication by $X$ raises degree by one, so $QXP$ kills all but
the last orthonormal polynomial in the prefix. Comparing its leading
coefficient with the next gives operator norm $\ell_r/\ell_{r-1}$.
Take a unit eigenvector $v$ of $QXQ$ on the range of $Q$, with
eigenvalue $t$. Its entries sum to zero since it is orthogonal to the
constant column. Also $(X-tI)v=PXQv$, bounded in norm by the same ratio.

It remains to show that this residual has norm at least $\delta/2$.
Rescale to unit spacing and put $u_j=x_j-t$. Only one site can have
$|u_i|\lt1/2$. If there is none the claim is immediate. Otherwise
compare successive sites on each side with the unit grid. Partial
fractions telescope to give

```math
\sum_{j\ne i}\frac{1}{u_j^2-1/4}
\le \sum_{k\in\mathbb Z\setminus\lbrace0\rbrace}
\frac{1}{(u_i+k)^2-1/4}
=\frac{1}{1/4-u_i^2}.
```

Weighted Cauchy–Schwarz on $v_i=-\sum_{j\ne i}v_j$ now yields
$\sum_j(u_j^2-1/4)v_j^2\ge0$, as required.

**Question.** With positive weights in $[1,K]$ on squared residuals,
what is the sharp lower bound for $\ell_r/(\delta\ell_{r-1})$?
Comparison of the least-squares minima gives $1/(2\sqrt K)$.
Two sites with weights $1,K$ give an upper bound of $\sqrt K/(1+K)$
on the best universal constant.

## 382. How much rank crosses a cut?

[Arithmetic tensor geometry](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) · [§2, rank under two errors](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L518) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/382.md)

**Source.** The proof of the rank estimate needs disjoint identity
blocks after deleting zero rows and columns. It allows a small norm
error and a second, possibly large, divisible error. The family’s
Lean scope explicitly excludes the general tensor estimates.

**Deduction.** Use the [two sides of a stage](forced-stages.md#which-two-sides-can-occur-together).
For a finite-index lattice $M$ in the integer grid on $I=S\sqcup T$,
let $Q$ be its quotient group, $Q_A$ the image of the axes in $A$
and $n(A)=|Q_A|$. Take both sides modulo a common multiple of the
exponent of $Q$. Form the zero-one matrix $Y$ whose entry at $(s,t)$
tests whether the two vectors together belong to $M$. Its real rank is

```math
h=|Q_S\cap Q_T|=\frac{n(S)n(T)}{n(I)}.
```

Indeed, a row of class $u$ matches exactly the columns of class $-u$.
Delete inactive labels. The remaining fibers on each side have equal
sizes within that side, since they are cosets of one kernel. Ordering
by the copy within each fiber gives an array of identity blocks of
order $h$. In particular the boundary order in the price paper has
a direct interpretation as matrix rank.

**Application.** Let $Y=Z+G+E$, where the entries of $Z$ are integer multiples
of $2^{-b}$ and those of $G$ are integer multiples of $2^q$, for integers
$b\ge0$, $q\ge1$. Suppose $\|E\|_F\le\epsilon\|Y\|_F$ with
$0\le\epsilon\lt1$. The argument in §2 gives

```math
\mathrm{rank}(Z)\ge (1-\epsilon^2)h
\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
```

In fact at least one identity block has squared error at most
$\epsilon^2 h$ by averaging. Restrict all three summands to it and
apply the source estimate to that single shared label. This measures
the rank of the **membership matrix**. The rectangle counts in the
[compatibility problem](forced-stages.md#when-can-the-two-sides-be-chosen-freely)
concern a different matrix, indexed by representations.

## 379. What does a shared label cost?

[Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md) · [Euclidean prices](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L12-L58) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/379.md)

**Source.** For the spectral price constructed in the paper, a
diagonal tensor sharing $q$ labels at a finite set of sites has price
$W\log_2 q$, where $W$ is the mean width of their convex hull,
normalized to give a segment its length. Local linear maps cannot
increase this price. Work over the complex numbers at distinct
finite-dimensional Euclidean sites. The upstream scope distinguishes
this setting from the extension to Hilbert spaces.

**Application.** The two-block matrix above is equivalent to an
$h$-label diagonal by local maps in both directions. Select one copy
of each label, or duplicate the copies and insert zeros. At distance
$D$ the price is therefore $D\log_2 h$.

For three or more blocks suppose each block maps onto the entire
group $Q$. Expand the indicator of a zero sum of classes $u_i$ as

```math
\mathbf 1_{\sum_i u_i=0}
=\frac{1}{|Q|}\sum_{\chi\in\widehat Q}\prod_i\chi(u_i).
```

At every site the pulled-back characters are linearly independent
by surjectivity. Local maps thus identify this tensor with the
$|Q|$-label diagonal in both directions, so its price is
$W\log_2|Q|$. This spectral price measures sharing between sites.
The price per rank in the canonical polygon has a different role.

**Question.** Without block surjectivity, do all labeled section
indices determine the multiway price? Compare the distinction between
an [abstract tensor grade and its embedded sublattice](tensor-grades.md#which-sublattice-enters).

## 114. Counting views with zero excess entropy

[Approximate counting of common bases of two matroids](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Approximate-counting-of-common-bases-of-two-matroids-September-23-2026/README.md) · [Theorem 1.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Approximate-counting-of-common-bases-of-two-matroids-September-23-2026/build/main.tex#L86-L104) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/114.md)

**Source.** Given independence oracles for two matroids of equal
rank on the same labels, the paper gives a randomized polynomial-time
relative approximation to the number of common bases. An empty family
returns zero on every run. The formal scope concerns the matroid
paper. The integer-polymatroid companion has a different input model.

**Application.** In the [persistent coset experiment](coordinate-excess-entropy.md#omit-a-set-take-a-section)
take a modulus $m\gt1$ with at most two distinct prime divisors.
Given those primes and generators of the subgroup $B$, the source
theorem applies to counting labeled views of size $r$ with $E_J=0$.

For each prime dividing $m$, reduce a row generator matrix of $B$
modulo that prime and take its column matroid. Projection onto $J$
is onto precisely when $J$ is independent in every such matroid.
Indeed, a nonzero finite projection cokernel has a nonzero reduction
modulo some prime dividing its exponent. By the index identity,
surjectivity is exactly zero excess. If either rank is below $r$ the
count is zero. Otherwise truncate at $r$ and duplicate the matroid
if there is only one. Common bases are now precisely the desired views.

**Boundary of the argument.** Three primes can encode three-dimensional
matching. Index the columns by triples from three disjoint vertex
classes. At each prime use the unit vector of the corresponding endpoint
as the column. Combine the row spaces by the Chinese remainder theorem.
A set of triples passes all three independence tests exactly when
no endpoint repeats. This construction shows where the two-matroid
argument stops. It proves no impossibility for other methods.

## 119. Noise at one tick and over time

[Sharp binary-information contraction on the discrete cube](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026/README.md) · [Sharp soft-channel contraction](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026/build/main.tex#L53-L94) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/119.md)

**Source.** On a uniform binary cube the manuscript bounds the information
that an auxiliary bit retains after independent symmetric flips.
At fixed initial information a suitably randomized coordinate attains
the bound. Apply it to one tick in a nonempty binary view, with the
auxiliary bit any binary function of the hidden coset. Convert the
paper’s nats to bits before comparing with [Chapter CCXXVI](coordinate-excess-entropy.md).

**Independent deduction.** For any fixed flip rate below one half,
independent across ticks and coordinates, the *limiting* excess entropy
of each view stays unchanged. The channel matrix is invertible, so
different projected cosets still give different one-tick distributions.
Empirical frequencies identify the projected coset with vanishing
error. Conditional on it the noisy ticks are independent with the same
law. The block entropy minus the block length times the conditional
one-tick entropy is exactly their information about the projected coset.
That information is bounded, so the conditional rate is the entropy
rate, and the difference converges to the entropy $E_J$ of the
projected coset. At one half all information disappears.

**Question.** How many ticks suffice to certify a particular corner
of the information polygon from noisy labeled readings? A one-tick
bound on a bit cannot simply be multiplied by the number of ticks.

## 122. What survives deletions?

[Quantitative lower bounds for trace reconstruction](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/README.md) · [Quantitative sample lower bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/build/sections/introduction.tex#L1-L13) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/122.md)

**Source.** For independent deletions with a fixed probability
$0\lt q\lt1$, recovering every binary word of length $n$ with fixed
positive success probability requires superpolynomially many complete
traces in the worst case, according to the manuscript.

**Independent deduction.** For a fixed alphabet of size $a$, collect
all scattered subwords of lengths one and two seen in $T$ independent
traces. Deletion creates no new scattered subword. One fixed witness
of each present subword survives a trace with probability at least
$(1-q)^2$. By a union bound the failure probability is at most

```math
(a+a^2)\bigl(1-(1-q)^2\bigr)^T.
```

This bound is independent of word length. Success recovers the support,
both [named incidence Grams](simon-congruence.md#4-what-the-lattice-adds--and-what-it-forgets)
and their canonical flags. Which coarser flag observations admit
smaller trace budgets than the whole level-two relation?

## 021. How long can a sieve row stay silent?

[A quadratic bound for Jacobsthal’s function](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/README.md) · [Main theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex#L3-L34) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/021.md)

**Source.** For $k\ge1$ let $h(k)$ be the shortest length ensuring that
every interval of consecutive integers contains a unit modulo any
positive integer with at most $k$ distinct prime factors. The paper
gives $h(k)\le Ck^2/(\log\log(3k))^2$ for an absolute constant,
using natural logs.

**Application.** In the [ordered sieve](sieve-family.md#keep-the-prime-test)
suppose $k$ earlier primes precede the processed prime $p$. Its targets
are $pj$ with $j\ge2$ coprime to their product. Every complete interval
of $p h(k)$ labels strictly above $p$ contains $h(k)$ consecutive
multipliers and hence adds a target to that row. The rank of the
marked row grows, but two [normalized readings](cutoff-recovery.md)
can still agree. Can simultaneous control of several rows separate
cutoffs before a full joint period?

## 179. Can the shifts be orthogonal?

[The circulant Hadamard conjecture](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-circulant-Hadamard-conjecture-September-23-2026/README.md) · [Main theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-circulant-Hadamard-conjecture-September-23-2026/build/sections/introduction.tex#L3-L24) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/179.md)

**Source.** The paper states that real circulant Hadamard matrices
exist exactly at positive orders one and four.

**Application.** On a single residue track of length $L$ in the
[period-shift experiment](orbit-overlap.md#3-a-lattice-from-whole-period-shifts),
encode the occupied set $D$ by signs $2\mathbf 1_D-1$. Expanding
the inner product with its shift by $t$ gives
$L-4|D|+4|D\cap(D+t)|$. Orthogonality at every nonzero shift
would give a circulant Hadamard matrix. This excludes every other
length for that signed experiment. The chapter’s occurrence lattice
uses counts, and correlations from different tracks can cancel.

## 090. A test for translated layers

[An atomic certificate for triangular-lattice universal optimality](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/README.md) · [Universal energy minimum](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/build/main.tex#L46-L78) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/090.md)

**Source.** Among locally finite planar configurations of centered-disk
density one, the manuscript gives the triangular lattice as a minimizer
of lower energy per particle for every nonnegative completely monotone
function of squared distance. It counts ordered pairs.

**Application.** Take $k$ distinct translates $L+u_i$ of a planar
lattice of covolume $k$. Their union has density one. For the Gaussian
potential with parameter $t\gt0$ its energy is

```math
\frac1k\sum_{i,j=1}^k\sum_{v\in L}
\exp(-t\|v+u_i-u_j\|^2)-1.
```

Each translate contributes the same fraction of centers. Absolute
summability permits taking the disk limit for each displacement,
and subtracting one removes the self-pair. The source bounds this
average of [shifted theta sums](theta-cosets.md) below by the
unit-covolume triangular energy, its theta sum minus one. The comparison covers nonlattice
unions too. Does it sharpen bounds on [attached layers](planar-attachment.md)
once the base and projected spacing are fixed? The planar energy
inequality alone does not optimize their covering radius.

## 092. What a covering can guarantee

[A single-lattice covering bound of order n log n](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/A-single-lattice-covering-bound-of-order-n-log-n-September-23-2026/README.md) · [Main theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/A-single-lattice-covering-bound-of-order-n-log-n-September-23-2026/build/overview.tex#L1-L27) · [Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/092.md)

**Source.** For every convex body in dimension $n\ge2$, the paper gives
a covering by translates along a single lattice, with density at most
$Cn\log n$ for an absolute constant.

**Application.** For a positive definite quadratic error metric,
take its unit ellipsoid as the body. The covering gives an infinite
grid with squared error at most one everywhere and covolume at least
the ellipsoid volume divided by $Cn\log n$. The lattice is free to
vary. The [precision allocation problem](neural-compression.md#spending-precision-on-lattice-directions)
fixes a marked grid, and a finite code must pay for its range.
What survives when one must preserve a prescribed flag and use a
bounded set of codewords?

## Extending this file

For a new entry, compare the pinned [history](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md) with
[current revisions](https://github.com/openai/math/blob/main/history.md).
Check the family number and the particular manuscript, including its
edition notes. Link the exact passage, its local application and the
[formalization catalogue](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/formalization.yaml) or scope note.
Identify the smallest lemma used. Show why its hypotheses hold, or give
the missing hypothesis as a research question. Keep earlier pinned
editions available when recording corrections.
