# CXCVI — Why do dyadic sieve probability roots select the critical line?

Research increment, 21 December 2026. **Energy selection theorem and
limits, not an independent proof of the Riemann hypothesis.** This chapter
continues [CXCV](root-tower.md) and [CXCIII](sieve-mean-square.md) without
changing their manuscripts, claims, normalization or proof records.

## 1. The question and three different energies

The same exponent occurs in two seemingly unrelated calculations. A
binary counter has half as many jumps in each successive digit, and
the modulus squared of a Mellin dilation has factor $2^{-2\sigma}$.
Does probability conservation force $\sigma=1/2$? Does any such
conservation law rule out zeros elsewhere?

The answer to the first question is affirmative **for the specified
quadratic event metric and continuum measure**. The second answer is
negative: an exact obstruction to dyadic approximation, and two
explicit off-line cancellation controls, show what additional
arithmetic would be needed. No claim is made that the recent external
formal proofs can be replaced by this construction.

Keep three distinct quantities throughout:

- The **interior jump lattice** has a coordinate for every event
  $(n,k)$, even when several events occur at the same time. Its
  Euclidean squared norm counts individual nonzero jumps.
- The **signal norm** integrates a function of $y=x/n$ against
  $dy/y^2$; Mellin Plancherel converts it to a frequency integral.
- A **coherent amplitude** is a complex sum of contributions, whose
  squared magnitude contains cross terms. It is not the previous two
  energies at a single frequency.

CXCIII, Theorem 1 counts row powers separately and obtains
$T\log\min(X,T)+O(T)$ for the bit or fractional-part signal. Its
Theorem 2 concerns the classical zeta mean square on the full scale
axis. The paper explicitly distinguishes these from Proposition 1's
coherent conditional histogram, and Proposition 2 establishes strict
positivity of the finite sum of row powers. We retain those
distinctions. A nonzero mean square or positive Gram determinant does
not imply nonvanishing at any given complex frequency.

## 2. Derive the energy from the declaration, not a prime model

At cutoff $N$, join distinct integers in $1,\ldots,N$ if one divides
the other. The degree sum is $L_N$. A stationary step from a vertex
chosen proportionally to degree has unconditional oriented-edge
probability $1/L_N$. At an odd arrival $n\ge3$, observe only the hub
and reverse traversals from larger multiples of $n$. The eligible labels
are $1,\ldots,m$ for $m=\lfloor N/n\rfloor$ (label 1 represents the hub).
The first sieve step keeps odd labels and deletes even labels. Thus the
two counts are $R=\lceil m/2\rceil$, $D=\lfloor m/2\rfloor$. For two
independent walkers,

```math
q_{RR}=(R/L_N)^2,\qquad q_{DD}=(D/L_N)^2,
\qquad L_N(\sqrt{q_{RR}}-\sqrt{q_{DD}})=R-D=b(N/n),
```

where $b(y)=\lfloor y\rfloor-2\lfloor y/2\rfloor$. The normalization is
essential: on halving $N$ we use the degree sum **of the halved graph**,
not the old one; before the arrival exists the digit is zero. This
recovers binary digit $j$ $b_j(y)=b(y/2^j)$, for $j\ge0$.
Merely taking a difference of raw joint probabilities does not recover
this digit, and using all divisors instead of the declared origins
changes the experiment.

At an interior event $x=kn$, the change in $b_j(x/n)$ is

```math
J_j(k)=1_{2^j\mid k}-2 1_{2^{j+1}\mid k},
\qquad J_j(k)^2=1_{2^j\mid k}.
```

This follows by subtracting the binary values at $k-1$ and $k$:
there is no change unless $2^j$ divides $k$, and then the new quotient
is alternately odd and even. No probability independence across
*different sizes* is assumed. The only probabilistic independence
used is the pair of walkers at each fixed size.

### Theorem 1 (complete cycles, exact Gram)

Let $P=2^d$ and count each $k=1,\ldots,P$ once. Include the
constant fractional-part jump $F=-1$ as in CXCV. For $0\le j\lt d$,

```math
\sum_{k=1}^{P}J_j(k)=0,\qquad
E_j=\lVert J_j\rVert^2=P/2^j.
```

If $0\le i\lt j\lt d$, $J_i(k)=-1$ wherever $J_j(k)\ne0$.
The sum of $J_j$ is zero, so their inner product is zero. The same
zero-sum argument gives orthogonality with $F$. Hence the complete-cycle
signal Gram matrix is exactly

```math
G=\mathrm{diag}(P,P/2,\ldots,2,P).
```

In particular $E_{j+1}/E_j=1/2$ when both digit columns exist. One may
also count the terminal divisibility indicator, whose energy is 1;
it is not an extra signed digit on this period. Normalizing all event
weights by $1/P$ leaves the ratios unchanged. This recovers the
half-power from the **sieve declaration itself**. It is the same for
prime and composite $P-1$. The lattice's index $P$ in the valuation
class saturation (CXCV, Proposition 1) is compatible with this Gram;
the Gram is not a claim that the lattice itself is all of the saturation.

### Theorem 2 (interior moving-window asymptotic)

Now use exactly CXCV's event set, with integer $X\ge4$, real $T\ge2$:

```math
\mathcal E=\lbrace (n,k): n\ge3\ \text{odd},\ nT\ge X,\ X\lt kn\lt 2X\rbrace .
```

Put $N_j=\lVert J_j\rVert^2$, even beyond the displayed depth when
the count is defined. The exact count is

```math
N_j=\sum_{n\ge3,\ n\ \text{odd},\ nT\ge X}
\left(\left\lfloor\frac{2X-1}{2^jn}\right\rfloor-
\left\lfloor\frac{X}{2^jn}\right\rfloor\right).
```

It equals the sum of all valuation-class multiplicities from $j$
onward. Set $y=X/2^j$, $L=\max(3,X/T)$ and $H=y/L$.
Uniformly for $y\ge L$,

```math
N_j=\frac{y}{2}\log H+O(y).
```

**Proof.** Write $k=2^j\ell$. For every odd $n$ between $L$ and $y$,
the number of integers $\ell$ strictly between $y/n$ and $2y/n$
is $y/n+O(1)$, with an absolute constant regardless of endpoint
rounding. There are $O(y)$ such rows. The rows in $(y,2y)$ contribute
at most one each; all larger rows contribute zero. By integral
comparison on the odd integers (spacing two),
$\sum_{L\le n\le y,\ n\ \text{odd}}1/n=\tfrac12\log(y/L)+O(1)$
uniformly for real $y\ge L\ge3$. Summing gives the displayed formula.

For any sequence of admissible $X,T,j$ with
$H=2^{-j}\min(X/3,T)\to\infty$, the same estimate at $j+1$ gives

```math
\frac{N_{j+1}}{N_j}
=\frac12+O\left(\frac1{\log H}\right)\longrightarrow\frac12.
```

CXCV, Lemma 2 supplies the stronger one-sided finite inequality
$N_j\ge2N_{j+1}$: a class outweighs or matches its later tail. This
is consistent with approach from below. The convergence statement is
a **bulk-scale** limit, not a limit in $j$ for a fixed finite window.
A fixed window has a last nonempty digit and then zero energies.

For example, the independent row and cofactor enumerations give:

| $X$ | $T$ | Energies $N_0,N_1,N_2,N_3$ | $N_1/N_0$ | $N_2/N_1$ | $N_3/N_2$ |
|---:|---:|---|---:|---:|---:|
| 24 | 8 | 40, 15, 5, 1 | .375000 | .333333 | .200000 |
| 256 | 32 | 564, 241, 97, 38 | .427305 | .402490 | .391753 |
| 4096 | 256 | 13325, 5965, 2623, 1133 | .447655 | .439732 | .431948 |
| 65536 | 4096 | 304099, 140704, 64665, 29494 | .462691 | .459582 | .456105 |
| 262144 | 16384 | 1398128, 653654, 304099, 140704 | .467521 | .465229 | .462691 |

The limit can also be taken with the digit index itself growing.
For $X=T=2^q$ and $j=\lfloor q/2\rfloor$, the cofactor oracle
returns the following ratios (the row oracle agrees through $q=14$).
At $j=q-2$, however, $y=4$: only rows 3, 5 and 7 contribute,
one event each. At the next digit $y=2$ only row 3 contributes.
Thus the frontier ratio is exactly $1/3$ for these windows.

| $q$ | Bulk digit $j$ | Bulk ratio | Frontier ratio |
|---:|---:|---:|---:|
| 6 | 3 | .300000 | 1/3 |
| 10 | 5 | .383333 | 1/3 |
| 14 | 7 | .426829 | 1/3 |
| 18 | 9 | .445048 | 1/3 |

Effective exponents $-\log(N_{j+1}/N_j)/(2\log2)$ are finite
diagnostics, not candidate zero locations. For $X=24,T=8$ the last
ratio is only $1/5$. At fixed $T=2$ sufficiently deep counts vanish.
In particular CXCV's logarithmic transition uses a scarce terminal
class: the bulk estimate cannot be substituted for its exact
reciprocal weight near that transition.

## 3. The conservation principle and its uniqueness

### Theorem 3 (the half-power is an isometry)

For a profile $g$ of finite nonzero energy, equip scale space with the
measure $dy/y^2$, as derived from the odd-label Riemann sum in CXCIII
(the variable $r=n/x=1/y$ has Lebesgue measure). For real $a\gt0$,
change variables to obtain

```math
\lVert g(y/a)\rVert^2_{L^2(dy/y^2)}
=a^{-1}\lVert g\rVert^2_{L^2(dy/y^2)}.
```

Thus normalized dilation $g\mapsto\sqrt a g(y/a)$ is unitary.
Equivalently, on the log scale $u=\log y$ the measure is $e^{-u}du$.
The map $g\mapsto h_g(u)=e^{-u/2}g(e^u)$ is isometric into ordinary
$L^2(du)$. Define the Mellin convention used here by

```math
M_g(s)=\int_0^\infty g(y)y^{-s-1}dy.
```

On an absolute convergence line, substitution gives
$M_{g(y/a)}(s)=a^{-s}M_g(s)$. Fourier Plancherel, with
$\widehat h(t)=\int h(u)e^{-itu}du$, gives

```math
\int_0^\infty\lvert g(y)\rvert^2\frac{dy}{y^2}
=\frac1{2\pi}\int_{-\infty}^{\infty}
\lvert M_g(1/2+it)\rvert^2dt.
```

For a general finite-energy profile, the Mellin transform on
the critical line is understood in the Plancherel $L^2$ sense
when the integral is not absolutely convergent.

On the critical line the unitary dilation is multiplication by a
unit-modulus phase $a^{-it}$. For a real $\sigma$ the multiplier has
squared modulus $a^{-2\sigma}$ before normalization. If this must
equal $a^{-1}$ for even one $a\ne1$, then $\sigma=1/2$ uniquely.
For $a=2$ this is exactly the energy matching in the question.
The complete-period theorem and the continuum theorem give two
independent manifestations of the same inverse-length scaling; the
finite moving-window theorem specifies when the first approximates it.

The result also holds for every base $a\gt1$, not just binary.
Changing the specified measure to $dy/y^{1+\alpha}$ replaces the
squared-energy scaling by $a^{-\alpha}$ and selects
$\sigma=\alpha/2$. More generally an $L^q$ norm of the profile
under $dy/y^2$ selects $1/q$. Probability preservation alone does
not fix a Hilbert norm; choosing amplitudes, quadratic energy and the
declared measure is the substantive assumption. Normalizing each
dilation by an arbitrary compensating scalar can also hide the
exponent. No absolute assertion about all analytic zeros follows
from this isometry.

For the actual bit the normalization can be computed without invoking
any zero theorem: $b^2=b$ and
$\int_0^\infty b(y)dy/y^2=\log2$. Hence
$\lVert b_j\rVert^2=2^{-j}\log2$ exactly. The energy of a *bit
profile* is not a sum of the squares of its distributional derivative
at discontinuities. The independently obtained jump count is why the
matching is meaningful here.

## 4. Mersenne primes versus composite Mersenne numbers

The walker recurrence is $m_j=2m_{j+1}+b_j$. Exactly $d$ ones followed
by disappearance of the row give $m=2^d-1$. The weighted jump
$\sum_{j=0}^{d-1}2^jJ_j(k)$ is $1-2^d1_{2^d\mid k}$, as in CXCV.
Neither calculation uses primality of the reset. At a later multiple
of $2^d$, only the low digits of the predecessor are specified.

A complete period contains $2^d$ events, **not** $2^d-1$ events:
the latter is the reset magnitude or the number of eligible origins
of the all-ones row. In particular one should not count only those
cofactors which are Mersenne primes. Such sampling changes the metric,
eliminates the full period, and requires a different theorem.

For the coherent row with $m=P-1$, label the eligible origins by the
nonzero binary words. Prepare the positive normalized amplitude
$1/\sqrt m$ at every such word and zero at word 0. For a Walsh mask
$v$, the unnormalized character sum over the allowed words is
$m$ for $v=0$ and $-1$ otherwise, since a nontrivial character sums
to zero on the whole group. Its readout probabilities are $m/P$
and $1/(mP)$, respectively. Their sum is one. The degree-sum
normalization is no longer needed after conditioning on this row.

The following exact experiments enumerate the jump Gram and use an
integer fast Walsh transform, with trial division to label controls.
A composite length at prime depth 11 is important.

| Depth $d$ | Reset length | Prime? | Energy ratio inside period | Each nonzero Walsh mask |
|---:|---:|:---:|---:|---:|
| 2 | 3 | yes | 1/2 | 1/12 |
| 3 | 7 | yes | 1/2 | 1/56 |
| 4 | 15 | no | 1/2 | 1/240 |
| 5 | 31 | yes | 1/2 | 1/992 |
| 6 | 63 | no | 1/2 | 1/4032 |
| 7 | 127 | yes | 1/2 | 1/16256 |
| 8 | 255 | no | 1/2 | 1/65280 |
| 11 | 2047 = 23 · 89 | no | 1/2 | 1/4192256 |
| 13 | 8191 | yes | 1/2 | 1/67100672 |

There is no prime-specific effect in these observables. CXCV's
finite family realizing each canonical first decision at every depth
also rules out using primality alone to choose the flag. This does
not assert anything about undiscovered prime-specific observables
that use divisibility by odd primes or actual prime distribution.

## 5. What the exact refinement law controls

Use CXCV's valuation counts $w_0,\ldots,w_d$ and assume full rank.
The last class is split into $a,b\gt0$ by an additional digit. In
coordinates consisting of its common value and its new contrast the
Gram block is

```math
\begin{pmatrix}a+b&a-b\cr a-b&a+b\end{pmatrix}.
```

The contrast has squared length $a+b$; the old direction projected
away from the contrast has effective weight

```math
r_d'=a+b-\frac{(a-b)^2}{a+b}=\frac{4ab}{a+b}.
```

This is the Schur-complement loss of squared length. It is zero loss
exactly for a balanced split. It reproduces the recursion
$r_j=4w_jr_{j+1}/(w_j+r_{j+1})$ when compressing successive terminal
pairs. In reciprocal coordinates the old ratio
$R(d)=w_0/r_1$ increases by the exact CXCV, Proposition 4a amount

```math
R(d+1)-R(d)=\frac{w_0(a-b)^2}{4^dab(a+b)}.
```

In terms of $\delta=(a-b)/(a+b)$, the effective weight is
$(a+b)(1-\delta^2)$. This is a geometric loss, not an analytic
spectral gap. Since $r_d'$ is a quotient weight, it must not be
substituted for the restricted jump energy $N_d$.
CXCV, Proposition 9 already identifies $R(d)$ with the ratio
$w_0/N_1$ times one plus the Pearson divergence of the complete-cycle
even-class distribution from the window distribution. Refinement
makes that divergence observable. We do not claim the squared
imbalance identity or divergence interpretation as new here.

Two exact replay controls:

| Window $(X,T)$ | Split | $R(d)$ | $R(d+1)$ | Gain |
|---|---|---:|---:|---:|
| (25,9), depth 3 | 1,1 | 115/64 | 115/64 | 0 |
| (23,23/11), depth 1 | 5,1 | 7/3 | 21/5 | 28/15 |

The second crosses the canonical parity-plane threshold of 4. It
does not give a lower bound for a coherent sum. For example, assign
the six equally weighted events arbitrary phases $+1,+1,+1,-1,-1,-1$.
Their sum is zero for this very unequal 5:1 class partition, while
the gain is positive. These phases are not claimed to be the
particular log phases of the original histogram; the example shows
that counts and the positive defect cannot constrain an arbitrary
phase choice. The next section gives zeros for actual dyadic Mellin
dilations, not just arbitrary phases.

## 6. Walsh interference is not Mellin interference

The two Fourier transforms act on different groups:

- Walsh characters are $(-1)^{v\cdot h}$ on the word group
  $(\mathbb Z/2\mathbb Z)^d$ under XOR. The group is finite; the
  phase is a sign.
- Mellin characters on positive real numbers multiply, or translate
  on the log scale; their unitary phases are $e^{-it\log y}$.
  On powers of two these become $e^{-ijt\log2}$, a character on
  integer scale indices, not bitwise XOR of origin labels.

A normalized Walsh matrix is unitary by character orthogonality.
At the level of two coordinates its real butterfly identity is
$(a+b)^2+(a-b)^2=2(a^2+b^2)$. This is the finite quadratic
conservation underlying the equal split; it does not make the Walsh
masks Mellin eigenvectors. The relation to normalized Ramanujan sums
for prime powers, $J_j(k)=-2^{-j}c_{2^{j+1}}(k)$, is already in
CXCV, Section 8. Those are cyclic arithmetic characters, a third
different transform.

There is an exact **change of basis** bridge, not a diagonalization.
Extend a finite row amplitude vector and a Mellin test vector to
all $P$ words (set unused word entries to zero). With $W$ the unitary
Walsh matrix and inner product conjugate-linear in its first entry,

```math
\langle f,g_s\rangle=\langle Wf,Wg_s\rangle.
```

For a real amplitude $f$, take $g_s$ to be the complex cell
weights of Section 7. The inner product then evaluates the finite
Mellin sum in Walsh coordinates. For complex amplitudes use
their conjugates as the first entry. All masks generally contribute; a single mask's
probability is not the absolute square of zeta. In the origin
preparation, a diagonal uniform mixture over the nonzero words has
the same position probabilities as the positive coherent state.
Its Walsh distribution is uniform $1/P$, in contrast to the coherent
formula in Section 4. Thus probability data alone do not specify
relative phases or interference.

### Two explicit off-line cancellation controls

First use only actual dyadic sieve bit profiles. With
$z=2^{-s}$, define

```math
g(y)=6b(y)+17b(y/2)+12b(y/4),\qquad
M_g(s)=(6+17z+12z^2)M_b(s).
```

The coefficients are positive integers; the corresponding jump vector
is in the depth-three jump lattice. The factor is
$(3+4z)(2+3z)$. It vanishes at $z=-3/4,-2/3$, giving two exact
families of zeros of $M_g$ in the open strip, with

```math
s=\frac{\log(4/3)}{\log2}+i\frac{(2k+1)\pi}{\log2}
\quad\text{or}\quad
s=\frac{\log(3/2)}{\log2}+i\frac{(2k+1)\pi}{\log2},
\qquad k\in\mathbb Z.
```

The abscissae are approximately 0.415037499 and 0.584962501.
Neither is $1/2$ (their squared dilation moduli are $9/16$ and
$4/9$). All the underlying jump-energy and refinement identities
remain true. These are zeros of a *different* profile, not zeta.
The polynomial is even compatible with reflection: if
$Q(s)=2^{s-1/2}(6+17 2^{-s}+12 2^{-2s})$, direct expansion
gives $Q(s)=Q(1-s)$. Multiplying a function with the same reflection
by $Q$ would introduce off-line zeros while preserving that
reflection. Symmetry alone does not force its zeros to be fixed
points.

Second, retain the binary-indicator property itself, not just
nonnegative integer coefficients. Let $B(y)$ be the indicator of
$[1,2)\cup[2,4)\cup[8,16)$. Its absolute convergence is trivial,
and

```math
M_B(s)=\frac{1-2^{-s}}{s}(1+z+z^3).
```

The increasing function $r+r^3$ has a unique positive root of
$r+r^3=1$ between $1/2$ and $1/\sqrt2$ (evaluate the endpoints).
Thus $z=-r$ gives a zero at
$\sigma=-\log r/\log2$ strictly between $1/2$ and 1, with imaginary
part $\pi/\log2$ modulo $2\pi/\log2$ (numerical abscissa 0.551463090).
The normalized density proportional to $e^{-u}B(e^u)$ has
unit probability, positive square-root amplitude and the same exact
quadratic dilation isometry. Because $B^2=B$, each power of the
density has Mellin evaluation as in Section 7. Yet an asymmetric
power cancels off-line. This is not the actual sieve bit, so it
is a countermodel to a proposed *general conservation principle*,
not a counterexample to RH.

## 7. Symmetric factorization, and the actual zeta connection

For a discrete probability vector $p$ on at least two occupied
sites, $p_i\in(0,1)$ on its support. The positive amplitude
$a_i=\sqrt{p_i}$ is unique if required to satisfy
$\lvert a_i\rvert^2=p_i$ at every site and to be nonnegative.
If $a_i=p_i^\sigma$, then
$\sum_i\lvert a_i\rvert^2=\sum_i p_i^{2\sigma}$ equals one only at
$\sigma=1/2$: every term is strictly decreasing with $\sigma$.
The one-site distribution is the degenerate exception.

On the other hand $p_i^\sigma p_i^{1-\sigma}=p_i$ for all
$0\lt\sigma\lt1$ (zero sites contribute zero). The paired
Fourier or Walsh sum using this product is independent of
$\sigma$. Cauchy–Schwarz gives

```math
1=\left(\sum_i p_i^\sigma p_i^{1-\sigma}\right)^2
\le\left(\sum_i p_i^{2\sigma}\right)
\left(\sum_i p_i^{2(1-\sigma)}\right).
```

Equality means proportional factors; on a nonuniform positive
support this is equivalent to $\sigma=1/2$. A uniform support is
the exception: all powers are proportional, and after independent
unit normalization they give exactly the same coherent state.
The general two-site defect before summing is the square of the
cross-product difference of the two vectors. It is not a
nonvanishing inequality for any nontrivial character evaluated at
one of them. A uniform complete binary row has every nonzero
Walsh sum zero for **all** powers. For a missing-zero Mersenne row
the nonzero sums are instead nonzero for every power. These are
counterexamples to a universal special-cancellation role for the
square root, even though its probability-to-energy role is unique.

### Theorem 4 (all powers of the conditional walker histogram)

CXCIII, Proposition 1 uses the conditional law where the two
walkers both choose the unique unpaired eligible origin at an odd
arrival. The conditional label is uniform over occupied arrivals.
Its cell density in ratio coordinate $r$ is

```math
B_N(r)=\sum_{3\le n\le N,\ n\ \text{odd}}
b(N/n)1_{[(n-1)/N,(n+1)/N)}(r),
\qquad M_N=\int B_N(r)dr.
```

Under $u=-\log r$, $p_N(u)=e^{-u}B_N(e^{-u})/M_N$.
The limiting density is
$p(u)=e^{-u}b(e^u)/\log2$. In contrast to edge-probability roots at
a fixed cutoff, this root incorporates the continuum Jacobian.

Since each indicator is binary, for $0\lt\sigma\lt1$ and $s=\sigma+it$,
direct cell integration gives

```math
\widehat{p_N^\sigma}(t)=
\frac{N^{-s}}{sM_N^\sigma}
\sum_{3\le n\le N,\ n\ \text{odd}}
b(N/n)\big((n+1)^s-(n-1)^s\big).
```

Its limit is exact on **every** such line:

```math
\widehat{p^\sigma}(t)=
(\log2)^{-\sigma}\int_0^\infty b(y)y^{-s-1}dy
=\frac{(1-2^{1-s})\zeta(s)}{s(\log2)^\sigma}.
```

To justify the last equality, integrate the intervals
$[2k-1,2k)$. The paired series converges locally uniformly for
$\mathrm{Re}(s)\gt0$ by bounding each pair by the integral of
$\lvert s\rvert y^{-\sigma-1}$. On $\mathrm{Re}(s)\gt1$
it is the ordinary even/odd separation of zeta divided by $s$;
analytic continuation gives the result in the strip. The factor
$1-2^{1-s}$ is nonzero throughout the open strip
because $\lvert2^{1-s}\rvert\gt1$ there.

Here is a uniform finite convergence extension of CXCIII's
square-root bound. Let $S_N$ be the symmetric difference between
the cell support and the limiting support in $r$. For $N\ge4$,
the part below $a=N^{-1/2}$ has length at most $a$. Above $a$,
a mismatch is within $1/N$ of a jump $1/k$ with $1/k\ge a/2$.
There are at most $2/a$ jumps, so $\lvert S_N\rvert\le5N^{-1/2}$.
The normalization error is bounded by the same length.
For fixed $0\lt\sigma\lt1$ the unnormalized powers differ in
$L^1(du)$ by at most

```math
\int_{S_N}r^{\sigma-1}dr\le
\frac{\lvert S_N\rvert^\sigma}{\sigma}.
```

This uses the monotone decreasing weight (the maximal integral of
a set of given length is at the origin). The normalization
$M_N^{-\sigma}$ tends to $(\log2)^{-\sigma}$ with
$O_\sigma(\lvert S_N\rvert)$ error, since the total limiting
support has positive length and its weighted integral is finite.
Consequently

```math
\sup_{t\in\mathbb R}
\lvert\widehat{p_N^\sigma}(t)-\widehat{p^\sigma}(t)\rvert
=O_\sigma(N^{-\sigma/2}).
```

At $\sigma=1/2$ this recovers CXCIII's $L^1$ rate; the earlier
paper also proves its $L^2$ bound, not asserted here for other powers.
The converse is important: for the exact limiting profile,
off-line zeros of its powered transform are **equivalent** to
off-line zeta zeros, rather than ruled out by the power construction.
Using the external RH theorem establishes their absence, but is not
an explanation independent of that theorem.

Independent numerical replay at the fixed supplied ordinate
$t=14.134725141734695$:

| $\sigma$ | $N=1200$ | $N=12000$ | $N=120000$ | Paired interval sum, 120000 pairs |
|---:|---:|---:|---:|---:|
| .4 | .04310868 | .01333611 | .01536643 | .01692287 |
| .5 | .03331328 | .01084427 | .00127084 | .00008667 |
| .6 | .03293745 | .01941352 | .01558239 | .01528288 |

The values are absolute magnitudes, not certified zero intervals.
The paired interval truncation has absolute tail bounded by
$(2K+1)^{-\sigma}/(\sigma(\log2)^\sigma)$ at $K$ pairs,
before floating-point rounding. The bound is deliberately
conservative. The samples are not a zero search, are not monotone,
and do not establish nonvanishing on either side of the line.
The theorem supplies the convergence; the experiment checks its
normalizations and independence of the finite count code.

## 8. A limitation of dyadic refinement: a four-cell annihilator

The classical Nyman–Beurling criterion and Báez-Duarte's
integer-dilation strengthening show what an $L^2$ proof of zero
exclusion would actually require: density or target approximation
by the appropriate **arithmetic** family of functions, not just
the Hilbert-space norm. In $r$ coordinates the Báez-Duarte target
is $1_{(0,1]}(r)$, and the generators are fractional parts
$`\lbrace 1/(ar)\rbrace`$ for positive integers $a$. After $y=1/r$, use
$\mathcal H=L^2((0,\infty),dy/y^2)$ and target
$\chi(y)=1_{[1,\infty)}(y)$.

**Theorem 5 (dyadic-only approximation obstruction).**
The closed span in $\mathcal H$ of all $b(y/2^j)$ and
$`\lbrace y/2^j\rbrace`$, $j\ge0$, cannot contain $\chi$.
Its distance from $\chi$ is at least $\sqrt3/8$.

**Proof.** For $0\lt u\lt1$, examine the four cells $y=u,u+1,u+2,u+3$.
For any dyadic scale $j\ge0$, the four floors
$\lfloor (u+k)/2^j\rfloor$ for $k=0,1,2,3$ are
$(0,1,2,3)$ for $j=0$, $(0,0,1,1)$ for $j=1$,
and all zero thereafter. The alternating relation with coefficients
$(1,-1,-1,1)$ vanishes. The linear part of each fractional part
also vanishes under these coefficients. The same relation on the
bits (the floors reduced modulo two) vanishes, by direct inspection.
In contrast the target gives $(0,1,1,1)$ and has defect $-1$.

Define the bounded linear functional

```math
\Lambda(f)=\int_0^1
\big(f(u)-f(u+1)-f(u+2)+f(u+3)\big)du.
```

Its representing vector in $\mathcal H$ is $y^2$ times the sign
pattern $+,-,-,+$ on the four unit intervals, zero elsewhere.
Its squared norm is $\int_0^4 y^2dy=64/3$. Thus
$\Lambda$ annihilates the entire closed span by continuity,
but $\Lambda(\chi)=-1$. Cauchy–Schwarz yields the asserted
distance. This obstruction also holds for arbitrary complex
coefficients and any number of dyadic scales.

This is a finite lattice relation (an integral annihilator of the
four-cell readings) turned into a continuous lower bound.
It is a negative link to the classical criterion, not a refutation
of it: the generator $`\lbrace y/3\rbrace`$ has defect $-1$ at every $u$ in
the first interval, and hence removes this particular obstruction.
The full integer family, which sees odd prime factors and their
products, is not confined to the dyadic relation. The proof
does not cover adaptive translations, products, or independent
non-dyadic generators; those are not the stated linear span.

This is a concrete reason **not** to seek an RH-equivalent density
statement using only the Mersenne/binary tower.

## 9. Comparison with the recently verified proofs

Status checked 21 December 2026. Levent Alpöge announced the
Lean-verified RH and Dirichlet theorem on 20 November; the Clay
Mathematics Institute's [2026 update](https://www.claymath.org/year_type/2026/)
acknowledges verification and the remaining task of human
understanding. The shorter formal versions and Andrew Sutherland's
independent verification records distinguish kernel checking from
human interpretation. On 12 December OpenAI released an independent
Dedekind zeta theorem (including the rational-field case); the
[Lean scope](https://github.com/openai/math/blob/main/lean/docs/384.md)
and [Sutherland's checks](https://math.mit.edu/~drew/erh/)
report successful comparison against the standard statements and
multiple checkers. These are external results; this chapter has
not replayed those enormous proofs or assessed prize procedures.

Read William D. Banks's [exposition, arXiv:2612.09198](https://arxiv.org/html/2612.09198v1),
Sections 1.2, 2.1, 7–9, alongside the 2026 proof accounts. The
Alpöge–Claude mechanism compares upper and lower covolume bounds for
a lattice of automorphic forms. Prime divisibility of CM theta
derivatives gives a short-vector bound; an analytic spanning
estimate supplies enough vectors; determinant/height and arithmetic
integrality bounds give the opposing inequality. The common main
term cancels. A chain of approximately $\sqrt x$ theta lifts
amplifies the prime-sum remainder while the controlled error does
not grow with the chain length in the final bound. Dividing by
this length produces a one-sided $x^{-1/2+\varepsilon}$ prime
remainder bound, and the analytic criterion plus the functional
equation excludes off-line zeros. The allowed chain length is
limited by arithmetic denominator/cohomological estimates (Banks,
Section 9); it is not selected by a Fourier normalization.

The [OpenAI ERH manuscript](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026)
and [Rubinstein reading guide](https://www.math.uwaterloo.ca/~mrubinst/openai_erh/)
describe another mechanism: a hypothetical off-line zero yields
a persistent excess in a weighted prime sum over carefully chosen
intervals. A tensor encoding and congruence restrictions give
opposing upper and lower rank/height bounds. Prime excess is
amplified by a multiplicity $m$ just below $\sqrt X$, with a
quadratic cost of size roughly $m^2/X$ up to controlled factors
(guide, page 7; manuscript Sections 3 and following). Choosing
$m=X^{1/2-\delta}$ makes the amplification of an excess
$X^{\beta-1}$ grow for $\beta\gt1/2$ and sufficiently small
$\delta\gt0$. The contradiction requires the actual arithmetic
tensor estimates. This is an expository comparison, not a line-by-line
audit of the formal implementation.

The useful common theme is a **quadratic constraint on
multiplicity or size plus an independent arithmetic lower
bound**. The walker lattice supplies a small transparent model
of a quadratic contrast/quotient identity. One can also view
its index and Gram determinant as an elementary model of the
covolume comparison. Neither model supplies the critical
arithmetic inequality: matching the expected dyadic class
frequencies, or increasing the Pearson divergence, does not
amplify a prime-sum remainder whose sign is triggered by a zeta
zero. Even the formal proofs' square-root scale has a different
logical origin from the Mellin $L^2$ Jacobian. No theorem maps
their prime-sensitive quantities to the finite walker imbalance.

A future precise research question is whether adding declared
non-dyadic sieve stages can furnish an arithmetic comparison with
a zero-sensitive remainder, with proof of both bounds and
preserved error under amplification. The four-cell theorem gives
a test for any proposed restriction on the dilation family.
Do not infer such a bridge from notation, dimensional analysis,
or the existence of recent formal proofs.

## 10. Literature and claim ledger

Sources inspected:

- P. Rikula, [Canonical filtrations of dyadic sieve probability
  roots](https://github.com/kummahiih/lattice-root-probability-prime-sieve),
  draft dated 21 December 2026, Sections 1–3a, 6–11; TeX blob
  `d8e70d5929dfbd67aaf79968465e6100e82975aa`. Full text,
  exact reciprocal recursion, reset, empirical counts, Pearson
  divergence and Walsh preparation are the direct starting point.
- P. Rikula, [Moving sieve boundaries and the mean square of the
  Riemann zeta function](https://github.com/kummahiih/Probability-root-prime-sieve),
  [published v2](https://certxiv.org/abs/certxiv:2612.00135v2),
  v3 manuscript dated 21 December 2026, TeX blob
  `d3fd1e41f1c6434b94e2420c6e1bcae2a290c061`. Sections 2–5.2 and
  6–9, especially the corrected autocorrelation comparison,
  conditional histogram and its square-root convergence.
  The v2 verification record and the v3 correction are distinct.
- The [research repository](https://github.com/kummahiih/python-lattice-filtration-equations),
  base `e5b1ae995fa3942c9199743a9a1116d1dea4f9ee`, its CXCIII–CXCV
  chapters, Lean scope, Python root tower, existing claim and
  source audits. Prior independent `verify_root_tower.py` and
  `verify_sieve_mean_square.py` both replayed successfully locally.
- NIST [DLMF 1.14(iv), Eq. 1.14.38](https://dlmf.nist.gov/1.14.E38):
  the half-line Mellin Parseval formula is classical, not a new
  critical-line proof.
- M. Balazard and É. Saias, [The Nyman–Beurling equivalent form
  for the Riemann hypothesis](https://www.esi.ac.at/preprints/esi623.pdf),
  1998, §1: Mellin fractional-part identities and the density
  formulation. L. Báez-Duarte, [A strengthening of the
  Nyman–Beurling criterion](https://arxiv.org/abs/math/0202141),
  2002 preprint: integer dilations suffice for the equivalent
  approximation problem; Section 8 above shows why the dyadic-only
  subfamily does not satisfy it.
- W. D. Banks, [The Alpöge–Claude proof of the Riemann hypothesis](https://arxiv.org/abs/2612.09198),
  5 December 2026, exposition; OpenAI's 11 December ERH
  manuscript, verification scope and independent logs, plus
  the Rubinstein reading guide linked in Section 9. These support
  the comparison of proof mechanisms, not claims of new proofs.
- See CXCV's [literature study](../paper/root-tower/literature.md)
  for Ramanujan sums, canonical slope filtrations, Pearson divergence
  and Walsh character sums. See CXCIII's
  [literature study](../paper/sieve-mean-square/literature.md)
  for Hardy–Littlewood, Montgomery–Vaughan, Ingham, Atkinson
  and fractional-part autocorrelation. No priority claim is made.

| Question | Result | Scope |
|---|---|---|
| Jump energy | Theorems 1–2 | Exact cycles; bulk asymptotic with explicit regime |
| Unique half-power | Theorem 3 and Section 7 | Quadratic norm with fixed measure; nonnegative mass amplitude |
| Mersenne primality | Section 4 | No difference in declared reset, Gram ratio or Walsh formula |
| Squared imbalance | Section 5 | Quotient loss and monotone refinement; no spectral nonzero bound |
| Walsh/Mellin | Section 6 | Two character groups; exact finite basis change; off-line countermodels |
| Symmetric factorization | Theorem 4 | Powers sample all vertical lines; uniqueness of energy is not uniqueness of cancellation |
| Arithmetic bridge | Theorem 5, Section 9 | Quantitative dyadic-only approximation obstruction; external proof comparisons |

The strongest new results here are the explicit bulk-scale theorem,
the all-powers uniform transform estimate, the off-line dyadic
controls and the four-cell obstruction. The underlying half-power
isometry is classical. Neither a proof of RH nor any priority claim
is proposed. A research chapter is justified now: it clarifies the
relationship between the existing two papers and excludes several
tempting but false inferences. A separate paper would require a
more complete literature comparison of dyadic approximation spaces
and independent review, potentially an extension to other bases
or arithmetic dilation families. Do not modify the published papers
or submit a new manuscript on this evidence alone.

## 11. Reproduction and formal scope

The standard-library-only [example](../src/lattice_filtration_equations/critical_scale.py)
computes each event count by rows and again by cofactors. Its direct
small-window oracle evaluates before/after bits, independently of
the divisibility-count formula. It also enumerates complete-period
Grams, ideal Walsh readouts, graph-oriented-edge probabilities,
exact rational refinement gains, and the four-cell relation. These
are deterministic tests; the Mellin replay is a numerical diagnostic.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.critical_scale import row_energies, cofactor_classes
>>> row_energies(24, 8, 3)
(40, 15, 5, 1)
>>> cofactor_classes(24, 8, 3)
(25, 10, 4, 1)
>>> from lattice_filtration_equations.critical_scale import period_gram, walsh_sums
>>> period_gram(3)
((8, 0, 0, 0), (0, 4, 0, 0), (0, 0, 2, 0), (0, 0, 0, 8))
>>> walsh_sums(3)
(7, -1, -1, -1, -1, -1, -1, -1)
>>> from lattice_filtration_equations.critical_scale import parity_ratio, refinement_gain
>>> parity_ratio((14, 5, 1)), refinement_gain(14, 5, 1, 1)
(Fraction(21, 5), Fraction(28, 15))
>>> from lattice_filtration_equations.critical_scale import scale_polynomial, dyadic_cell_control
>>> scale_polynomial(F(-2,3)), scale_polynomial(F(-3,4))
(Fraction(0, 1), Fraction(0, 1))
>>> dyadic_cell_control(12, F(2,5))
(Fraction(0, 1), 0)

```

```bash
python -m lattice_filtration_equations.critical_scale
python -I -S -B src/lattice_filtration_equations/critical_scale.py
python -m unittest discover -s tests -p test_critical_scale.py -v
python -m doctest -v doc/critical-scale.md
lake env lean lean/LatticeFiltration/Sieve/CriticalScale.lean
```

[CriticalScale.lean](../lean/LatticeFiltration/Sieve/CriticalScale.lean)
uses only Lean's standard library. Theorems include enumeration of
multiples, the complete-cycle energy halving count, the two-coordinate
energy conservation and factorization defect, uniqueness of positive
rational square roots when they exist, the exact rational polynomial
zeros with nonmatching energy moduli, and the floor/bit four-cell
annihilator (including failure of the target). The previously checked
[RootTower](../lean/LatticeFiltration/Sieve/RootTower.lean) provides the
refinement law and parity-plane test; do not broaden that proof's scope.
The actual event-to-digit argument, Gram orthogonality in general,
asymptotic, integration and analytic continuation, continuous
annihilator bound and comparisons with the formal RH proofs are
written mathematics, not Lean theorems. Python is independent, not
extracted from Lean.

Local checks: the new module replayed successfully under Python;
nine new unit tests passed, including three independent finite
enumerations and exact rational controls, and the Lean file
compiled with Lean 4.34.0. Full repository checks on both supported
Python versions, all documentation and examples, the dependency
audit and full Lean build remain subject to exact-head PR CI.
No dependencies changed. A local compile is not an independent
formal proof of RH or verification of Python floating-point results.

[Back to research examples](examples/categorical-foundations.md#from-moving-sieve-boundaries-to-the-critical-line)
