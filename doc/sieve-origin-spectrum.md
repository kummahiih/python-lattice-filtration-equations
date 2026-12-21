# CXCII — Can a sieve measurement produce the critical line?

[Walker amplitudes](sieve-amplitudes.md) · [Ordered sieve](sieve-family.md) · [Zero certificate](sieve-zero-proofs.md) · [Replay](../verify_sieve_amplitudes.py)

[Chapter CXCIII on meeting probabilities and the zeta mean square](sieve-mean-square.md) · [Paper and proof guide for CXCIII](../paper/sieve-mean-square/README.md) · [certXiv:2612.00135v2](https://certxiv.org/abs/certxiv:2612.00135v2)

Two walkers meet. Each can report **one bit** about the edge just
traversed. How often must those bits agree, even when the origins are
split as evenly as possible? How does the answer change as the graph grows?

The first sieve step gives a concrete split. A second calculation uses
all the original degrees. Both give the same answer in the limit. The
calculation uses real, nonnegative probability roots on each graph.
The frequency variable will enter only when comparing graph sizes.

**Result.** Form the root vectors $v_N$ below. Their inner product at
two cutoffs is the ordinary affinity of two probability laws. At fixed
logarithmic separation $a$ this affinity has a limit $C(a)$. Write
$s=1/2+it$. Then

```math
\int_{\mathbb R} C(a)\cos(ta)\;da
=\frac{\lvert1-2^{1-s}\rvert^2}{\lvert s\rvert^2\log 2}
  \lvert\zeta(s)\rvert^2.
```

Equivalently, **a frequency is a critical-line zero exactly when the
accumulated root vectors in Section 5 stay bounded** as more cutoffs
are included. Both tests can be specified before evaluating zeta.

## 1. Why a meeting alone is insufficient

Suppose only the arrival probabilities $q_n$ are known. Any phases
on their square roots leave that histogram unchanged. In fact, for
the limiting unpruned law $q_n=1/(\zeta(2)n^2)$ even arbitrary phases
on two such root vectors cannot make them orthogonal. The hub outweighs
all the other labels together, so the triangle inequality gives

```math
\left\lvert\sum_n q_n e^{i\theta_n}\right\rvert
\ge 2q_1-1=12/\pi^2-1\gt0.
```

The obstruction applies to vectors with a single component per arrival.
A different question is needed to use the information in the origins.

## 2. What the first prime does to a row

Run the two independent stationary walks on the **unpruned** graph.
Classify their previous edges using the first pruning step. Work on
odd rows $n\gt1$, the non-hub labels left by the multiples-of-two
filter. Observe the hub arrow into $n$ and the arrows in row $n$,
reversed for arrival. This selects the following possible origins,
in order, with $L=\lfloor N/n\rfloor$,

```math
1,\ 2n,\ 3n,\ \ldots,\ Ln.
```

There are $L$ entries. Only 1 is present when $L=1$. The other proper
divisors of $n$ belong to other rows and are excluded here. Section 3
gives a version without exclusions.

The [declaration](sieve-family.md#keep-the-prime-test) always keeps
the hub. For $k\ge2$ it removes the arrow from $n$ to $kn$ precisely
when 2 divides $kn$, hence precisely when $k$ is even. The retained
and deleted counts are therefore

```math
R=\lceil L/2\rceil,\qquad D=\lfloor L/2\rfloor.
```

By stationarity, every ordered pair of incoming histories has the same
probability before conditioning. In units of one pair, the observed
excess of matching reports over differing reports is

```math
B_N(n)=R^2+D^2-2RD=(R-D)^2
=\lfloor N/n\rfloor-2\lfloor N/(2n)\rfloor.
```

At $N=12$ one can check every pair by hand.

| Arrival | Retained origins | Deleted origins | Same | Different | Excess |
|:--|:--|:--|--:|--:|--:|
| 3 | 1, 9 | 6, 12 | 8 | 8 | 0 |
| 5 | 1 | 10 | 2 | 2 | 0 |
| 7, 9 or 11, each | 1 | none | 1 | 0 | 1 |

**Which roots are cancelling?** Let $p_{RR}(n)$ and $p_{DD}(n)$
be the joint probabilities of a meeting at $n$ with two eligible
retained or two eligible deleted origins respectively. With $H$ the
sum of all degrees before pruning, uniform oriented-edge flux gives

```math
\sqrt{p_{RR}(n)}-\sqrt{p_{DD}(n)}
=\frac{R-D}{H}=\frac{B_N(n)}{H}.
```

For instance the two roots at 3 are both $2/H$. At 7 they are
$1/H$ and zero. The mixed pairs supply exactly the cross term when
we square the difference. Independence is essential for this identity.

The excess is zero or one. There is also a literal event with these
counts. Pair each deleted origin with the retained one immediately
before it. Require both walkers to have come from the remaining
unpaired origin, if there is one. Conditional on that event the
arrival distribution and its positive probability root are

```math
p_N(n)=\frac{B_N(n)}{S_N},\qquad
v_N(n)=\sqrt{p_N(n)}=\frac{B_N(n)}{\sqrt{S_N}},
\qquad S_N=\sum_n B_N(n).
```

Set excluded entries to zero. Here $S_N$ refers only to the excess.
It is positive for $N\ge3$. At twelve labels the three possible readings
each have probability $1/3$. The choice of which single origin to leave
unpaired has no effect on the distribution.

### In what sense is the subtraction forced?

Ask for a fixed symmetric score of two reports whose total over a row
stays bounded as $L$ grows. This keeps only information left over after
complete pairs cancel. Give the cases retained–retained, mixed and
deleted–deleted scores $u,v,w$ respectively. The total is
$uR^2+2vRD+wD^2$. For $L=2j$ boundedness forces $u+2v+w=0$. At
$L=2j+1$ it then forces $2u+2v=0$. Giving a single origin score one
leaves exactly $(1,-1,1)$. Thus within this class of questions the
subtraction is unique. The choice to ask for a bounded score is explicit.

## 3. All origins, using only the measured roots

At arrival $n$ split **all** $d_N(n)$ possible origins into two classes.
Use the same deterministic reporting rule for the two walkers. For
class sizes $r,d-r$ the pair excess is $(2r-d)^2$, where $d=d_N(n)$.
Its minimum is zero for even $d$ and one for odd $d$. Every most
balanced partition attains it. Thus the first-prime partition in
Section 2 attains the best possible split on the histories it covers.

For the full set of origins use $B_N(n)=d_N(n)\bmod 2$ in the same
normalization. A maximal pairing of origins gives the same unpaired
event. Even the choice of pairing can be dispensed with. The exact
labelled two-walker histogram $q_{N,n}$ and the known hub recover

```math
d_N(n)=(N-1)\sqrt{q_{N,n}/q_{N,1}}.
```

On the original graph $d_N(n)=\lfloor N/n\rfloor+\tau(n)-2$, where
$\tau$ counts divisors. Divisors pair across the square root except
for the central divisor of a perfect square. Consequently the minimum
excess differs from the parity of $\lfloor N/n\rfloor$ **exactly at
perfect squares**. This changes only $\lfloor\sqrt N\rfloor$
coordinates, too few to change the limiting spectrum.

This second experiment makes a deliberate choice of a most balanced
binary report. The literal retained/deleted split need not minimize on
the full origin set. For instance at $N=12,n=9$ both 1 and 3 survive.
The minimum is zero while the literal pair excess is four. Exact degree
parity can also be hard to estimate from noisy meeting frequencies.

Use cutoffs $N\ge4$ for the common comparison. At $N=3$ every full
degree is even. For $N\ge4$ there is always a non-square above $N/2$
(either $N$ or $N-1$), so the second normalization is positive.

## 4. Why the exponent is one half

Embed all the root vectors in the same coordinate space by padding
with zeros. Compare the same labels at two cutoffs $N,M$ through

```math
C_{N,M}=\langle v_N,v_M\rangle
=\sum_n\sqrt{p_N(n)p_M(n)}.
```

This is a nonnegative, real measurement. No phases are attached to a
history. To compare sizes multiplicatively let $M=\lfloor Ne^a\rfloor$.
Successive scale ratios multiply, so their logarithms add. Put

```math
b(y)=\lfloor y\rfloor-2\lfloor y/2\rfloor,\qquad
\ell=\int_1^\infty b(y)y^{-2}\;dy
=\sum_{j\ge0}\left(\frac1{2j+1}-\frac1{2j+2}\right)=\log 2.
```

The indicator $b(N/n)$ on odd rows above 1 is exactly Section 2.
Section 3 uses all rows with the square exceptions just described.
Write $\delta=1/2$ for the odd rows and $\delta=1$ for all rows. Then

```math
S_N=\delta N\ell+O(\sqrt N).
```

Indeed each interval $N/(2j+2)\lt n\le N/(2j+1)$ has its expected
count at density $\delta$ up to a bounded error. Use the first
$\lfloor\sqrt N\rfloor$ intervals. The remaining labels and remaining
total length are both $O(\sqrt N)$. Omitting 1 or changing the square
entries fits the same error.

**The limit.** With $u=n/N$, the Riemann sum for the intersection
of the two supports gives

```math
C(a)=\lim_{N\to\infty} C_{N,\lfloor Ne^a\rfloor}
=\frac{e^{-a/2}}{\ell}\int_0^\infty b(1/u)b(e^a/u)\;du.
```

For fixed $a$, either discard $0\lt u\lt\epsilon$ at cost
$O_a(\epsilon)$ and count the finitely many remaining intervals, or
use Riemann integrability directly. More quantitatively, omit
$n\lt\sqrt N$. The remaining product has
$O_a(\sqrt N)$ jumps, so the omitted terms, the interval counting
errors and the square exceptions together cost $O_a(N^{-1/2})$ after
normalization. Integer rounding of $M$ does not change
$\lfloor Ne^a/n\rfloor$.

Change variables to $x=-\log u$. The positive square root of the
density in this coordinate is

```math
g(x)=\frac{e^{-x/2}b(e^x)}{\sqrt{\ell}},\qquad
C(a)=\int_{\mathbb R}g(x)g(x+a)\;dx.
```

Here $b(e^x)=0$ for $x\lt0$ and $b^2=b$. The factor $e^{-x/2}$
is the square root of the Jacobian $e^{-x}$. It is forced by preserving
the probability norm in the new coordinate. This is where the half
enters, before any use of zeta.

**The spectrum.** Use the Fourier convention
$\widehat g(t)=\int g(x)e^{-itx}\;dx$. Since $g$ is integrable and
square integrable, the transform of its autocorrelation follows by
Fubini. With $s=1/2+it$, integrating over the occupied intervals gives

```math
\sqrt{\ell}\;\widehat g(t)
=\int_1^\infty b(y)y^{-s-1}\;dy
=\frac1s\sum_{j\ge0}\left((2j+1)^{-s}-(2j+2)^{-s}\right)
=\frac{\eta(s)}s.
```

Here $\eta(s)=(1-2^{1-s})\zeta(s)$ by grouping the even terms for
$\Re s\gt1$ and continuing the paired sum, locally absolutely
convergent for $\Re s\gt0$. Thus $\widehat C(t)=\lvert\widehat g(t)\rvert^2$
is the real cosine integral stated at the start. The factor
$1-2^{1-s}$ cannot vanish on this line since $\lvert2^{1-s}\rvert=\sqrt2$.

### A check before looking for zeros

For $a=\log 2$, both floors are odd on $[2j+3/2,2j+2)$ in the
variable $y=1/u$. Integrate $y^{-2}$ there. Separating the odd
reciprocals by residue modulo four gives, by the alternating harmonic
series and the series for $\pi/4$,

```math
C(\log 2)
=\frac{\sum_{j\ge0}(2/(4j+3)-2/(4j+4))}{\sqrt2\log 2}
=\frac{(3/2)\log 2-\pi/4}{\sqrt2\log 2}
\approx 0.2594445240.
```

The first-prime experiment at $N=10^6$ has 346603 occupied rows,
693092 at $2N$, and 127138 in common. Its measured affinity is
$0.2593963$. These counts need no zeta routine.

```pycon
>>> from verify_sieve_amplitudes import scale_counts
>>> scale_counts(12)
(3, 7, 1)
>>> a, b, common = scale_counts(1_000_000)
>>> a, b, common, round(common / (a*b)**0.5, 7)
(346603, 693092, 127138, 0.2593963)

```

## 5. A test using finite graphs in their original order

There is a way to ask the zero question without first taking a
continuum limit. For each cutoff, take its unmodified positive root
vector from Section 2 or 3. Accumulate a cosine and a sine sum over
the **cutoffs**, using $1/N$ for logarithmic spacing. The sum of
their squared lengths is

```math
E_K(t)=\left\lVert\sum_{N=4}^K N^{-1-it}v_N\right\rVert^2
=\sum_{N,M=4}^K\frac{C_{N,M}}{NM}\cos(t\log(N/M)).
```

This is computable from a real Gram matrix. At each fixed real $t$,

```math
E_K(t)=\frac{\lvert\eta(1/2+it)\rvert^2}
{(1/4+t^2)\log 2}\log K+O_t(1).
```

Thus the accumulated energy stays bounded exactly at a critical-line
zero. At every other fixed frequency it grows logarithmically. The
assertion is asymptotic. One small value at a finite cutoff cannot
certify a zero.

**Proof.** First use the ideal entries $b(N/n)$ on the chosen label
set and the normalization $(\delta N\ell)^{-1/2}$. The normalization
error per entry is $O(N^{-1})$ by Section 4, so after accumulation
it costs $O(1/n)$ on coordinate $n$. An exceptional square coordinate
in the full experiment costs an additional $O(1/\sqrt n)$ by summing
$O(N^{-3/2})$ from $n$ on.

For $s=1/2+it$ and $n\le K$ compare the sum with an integral,

```math
\sum_{N=n}^K N^{-1-s}b(N/n)
=n^{-s}\frac{\eta(s)}s+O_t(n^{-3/2}+K^{-1/2}).
```

Indeed $b(x/n)$ is constant on every interval $[N,N+1)$. Integrating
the derivative bound for $x^{-1-s}$ gives total discretization error
$O_t(n^{-3/2})$. Extending the integral to infinity costs
$O(K^{-1/2})$. Substitute $y=x/n$ and apply Section 4. Starting at 4
affects at most three fixed coordinates.

The accumulated vector therefore has leading term
$n^{-s}\eta(s)/(s\sqrt{\delta\ell})$ on the chosen labels through $K$.
The error per coordinate is bounded by a constant depending on $t$
times $n^{-1}+K^{-1/2}+\mathbf1_{n\text{ square}}n^{-1/2}$. Its
square sum and its total cross term against $n^{-1/2}$ are bounded
uniformly in $K$, since $K^{-1/2}\sum_{n\le K}n^{-1/2}\le2$ and
$\sum_{m\ge1}1/m^2\lt\infty$. Summing the leading squared magnitudes
uses $\sum_{n\le K}1/n=\delta\log K+O(1)$ on the chosen labels.
This proves the formula including its bounded remainder.

For the first-prime experiment the replay accumulates the roots over
the intervals where each row is occupied. These illustrative values
use a rounded frequency, so the exact zero criterion does not apply
to that decimal.

| Last cutoff | Energy at 0 | Energy at 14.134725141734694 |
|---:|---:|---:|
| 100 | 3.72164221 | 0.08787556 |
| 1,000 | 7.99387477 | 0.08612693 |
| 10,000 | 12.67034878 | 0.08566505 |

### A falsifiable change to the experiment

Remove the hub from the allowed origins in Section 2. The excess is
now $(R-1-D)^2=1-b(N/n)$ on the eligible rows. Normalize only for
sufficiently large cutoffs, since this event can be empty on small
graphs. The integral in Section 4
becomes $(1-\eta(s))/s$ and the normalizing mass becomes $1-\log 2$.
At every zeta zero on the line **this modified spectrum is positive**.
The hub in the declaration matters. The critical line, by itself,
does not guarantee cancellation.

## 6. A consequence beyond identifying zeros

The same binary residual gives a short route to the classical
[Hardy–Littlewood mean square](https://doi.org/10.1007/BF02395027),
using Fourier inversion and Plancherel. The conclusion is

```math
\int_0^T\lvert\zeta(1/2+it)\rvert^2\;dt\sim T\log T.
```

**Recover the fractional part.** The residual $b$ reads the low bit
of an integer part. Repeated doubling reads successive binary digits.
Writing the fractional part as $f(y)=y-\lfloor y\rfloor$, telescoping gives

```math
f(y)=\sum_{j\ge1}2^{-j}b(2^j y),\qquad
h(x)=e^{-x/2}f(e^x)=\sqrt{\ell}\sum_{j\ge1}2^{-j/2}g(x+j\ell).
```

The partial digit sum through $J$ is
$2^{-J}\lfloor2^Jy\rfloor-\lfloor y\rfloor$. The series for $h$
converges in $L^1$ and $L^2$ by the geometric weights.
In particular, at each odd row $n\gt1$ these are actual measurements
at the doubled cutoffs. The identity $f(N/n)=\sum_{j\ge1}2^{-j}B_{2^jN}(n)$
holds before passing to any limit. Taking transforms in the log coordinate
and using Section 4 removes the extra factor,

```math
\widehat h(t)=\frac{\eta(s)}s\frac{2^{s-1}}{1-2^{s-1}}
=-\frac{\zeta(s)}s,\qquad s=1/2+it.
```

**Count the jumps.** Let $D(a)=\lVert h(\cdot+a)-h\rVert_2^2$. We
claim that $D(a)=\lvert a\rvert\log(1/\lvert a\rvert)+O(\lvert a\rvert)$
near zero. By evenness take small $a\gt0$, set $\lambda=e^a=1+d$ and
$K=\lfloor1/d\rfloor$. Substitution and expansion of the square give

```math
J=\int_0^\infty\frac{(f(\lambda y)-f(y))^2}{y^2}\;dy
=\sqrt{\lambda}\;D(a)+(\sqrt{\lambda}-1)^2\lVert h\rVert_2^2.
```

On $0\lt y\lt K$ the difference is $d\cdot y$ minus the indicator of the
disjoint intervals $[n/\lambda,n)$ for $1\le n\le K$.
Each interval contributes $d/n$
from the squared indicator and $-2d\log\lambda$ from the cross term.
The tail beyond $K$ costs at most $1/K$. Hence

```math
J=d^2K+d\sum_{n=1}^K\frac1n-2dK\log\lambda+O(1/K)
=d\log(1/d)+O(d).
```

Since $d=a+O(a^2)$ this proves the claim. In particular the logarithm
in the mean square will come from counting the shifted jumps.

**Pass to the frequency side.** Plancherel gives

```math
D(a)=\frac1\pi\int_{\mathbb R}
(1-\cos(at))\frac{\lvert\zeta(1/2+it)\rvert^2}{1/4+t^2}\;dt.
```

Take an even real smooth compactly supported test function $\varphi$
and its inverse Fourier transform $k$. Twice integrating by parts gives
$\int_{\mathbb R}(1-\cos(uy))k''(y)\;dy=u^2\varphi(u)$.
Thus by Fubini, justified by integrability of the squared transform
and rapid decay of $k''$,

```math
\int_{\mathbb R}\varphi(t/T)
\frac{t^2\lvert\zeta(1/2+it)\rvert^2}{1/4+t^2}\;dt
=\pi T^2\int_{\mathbb R} D(y/T)k''(y)\;dy.
```

Insert the small-shift estimate. The main term is
$\pi T\log T\int_{\mathbb R}\lvert y\rvert k''(y)\;dy$.
The error is $O_\varphi(T)$ since
$\lvert y\rvert(1+\lvert\log\lvert y\rvert\rvert)\lvert k''(y)\rvert$
is integrable and $D\le4\lVert h\rVert_2^2$ globally. Rapid decay
controls the region where $\lvert y\rvert$ exceeds a fixed small
multiple of $T$. Integration by parts on the two half-lines
gives $\int_{\mathbb R}\lvert y\rvert k''(y)\;dy=2k(0)$.
By inversion $2\pi k(0)=\int_{\mathbb R}\varphi$. Dropping the
factor $t^2/(1/4+t^2)$ costs only $O_\varphi(1)$ by Plancherel.
We have proved

```math
\int_{\mathbb R}\varphi(t/T)\lvert\zeta(1/2+it)\rvert^2\;dt
=T\log T\int_{\mathbb R}\varphi(u)\;du+O_\varphi(T).
```

Bound the indicator of $[-1,1]$ above and below by smooth even
functions with integrals arbitrarily close to 2. First let $T$ grow
with those functions fixed, then close the gap. Evenness gives the
stated asymptotic on the positive half-line.

## 7. Scope and replay

The sieve fixes which arrows are kept. Once we ask for the balanced
binary report, the residual follows from integer counts. Probability
roots and comparison at equal scale ratios then determine the
one-half exponent. The question and the decision to study scale
are modeling choices. The walk supplies no hidden complex phase.
A zero means vanishing spectral density of the comparisons, while
each individual affinity is nonnegative.

The [triangle construction](sieve-zero-proofs.md) has a precise
relation to this residual. The difference $b(y)-b(y/2)$ takes the
successive values $0,1,-1,0$ on unit intervals of each period of four.
Its integral from zero to $x$ is exactly the triangle function $T(x)$
used there. This extra smoothing aids the disk proof. No smoothing
is needed for Sections 1–5.

The floor functions have a long history. See [Bober, Problem 1](https://arxiv.org/abs/0709.1977)
on Vasyunin's binary step functions in the Nyman–Beurling setting and
[DLMF §25.2](https://dlmf.nist.gov/25.2) on the alternating series.
The mean-square theorem is classical. No claim of priority, proof of
the Riemann hypothesis, or identification of all nontrivial zeros with
physical meetings is made.

From the repository root run

```bash
python -I -S -B verify_sieve_amplitudes.py
```

The [replay](../verify_sieve_amplitudes.py) enumerates predecessor pairs,
checks the hub change and square exceptions, counts scale intersections,
and compares the interval transform with an Euler-transformed series.
The [Lean file](../lean/LatticeFiltration/Sieve/Amplitude.lean) checks
the finite imbalance and integer coefficient implications. The limits,
integrals and Fourier arguments are written proofs.
