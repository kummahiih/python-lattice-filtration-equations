# CXCIII — Why does the zeta mean square grow like T log T?

[Ordered sieve](sieve-family.md) · [Paper](../paper/sieve-mean-square/sieve-mean-square.pdf) · [Literature study](../paper/sieve-mean-square/literature.md) · [Exact checks](../verify_sieve_mean_square.py)

Two walkers arrive at 3. The graph has twelve labels. Their origins are hidden.
Each can tell us whether the arrow they just used survives the first pruning.
How does this one bit change as the graph grows?

The answer explains a logarithm. A new origin enters every time the cutoff
passes a multiple of the arrival label. At the $k$th boundary, changing the
cutoff by a small proportion $d$ moves a weight of $d/k$. Summing those
weights gives the harmonic series. Continuing the count past the first
overlap also recovers the classical **linear term** in the zeta mean square.

## 1. Which probability has this root?

Draw every strict divisor arrow on the labels through $N$. Forget directions
for the original stationary walk. Retain them for the sieve. The hub 1 keeps
its arrows, and 2 claims the even targets of its arrows before later rows act.

At an odd arrival $n\ge3$ keep only the hub and the larger multiples of $n$
as eligible origins. The hub and odd multiples survive. The even multiples
are deleted. For arrival 3 at size 12 the four eligible origins in order
are 1, 6, 9 and 12.

```pycon
>>> from verify_sieve_mean_square import row_counts, digit_sum, jump_gram, jump_bounds
>>> from fractions import Fraction as F
>>> row_counts(12, 3)
(2, 2, 8, 8)
>>> row_counts(12, 3, hub=False)
(1, 2, 5, 4)

```

The entries count retained origins, deleted origins, matching ordered
pairs and differing ordered pairs. Dropping the hub changes the answer.
Seeing just the arrival leaves the origin unknown. Independence and uniform
stationary edge flux supply the square roots.

Write $H$ for the original degree sum. A prescribed oriented edge has
probability $1/H$. If $q_{RR}$ and $q_{DD}$ count the joint meeting
probabilities with both eligible reports retained or both deleted, then

```math
H(\sqrt{q_{RR}}-\sqrt{q_{DD}})=R-D
=b(N/n),\qquad b(y)=\lfloor y\rfloor-2\lfloor y/2\rfloor.
```

Pair each deletion with the retained origin immediately before it. The
event that both walkers use the leftover origin has probability
$b(N/n)^2/H^2$. The bit is its nonnegative root in edge units. The same
quantity is the excess of matches since $(R-D)^2=R-D$ here. A zero of
this bit means the origin list paired off completely.

## 2. Reading a fractional part

Halving the cutoff reads successive bits of the integer part. Doubling
reads the fractional digits. With a zero bit while a label is absent,

```math
\lfloor y\rfloor=\sum_{j\ge0}2^j b(y/2^j),
\qquad f(y)=y-\lfloor y\rfloor=\sum_{j\ge1}2^{-j}b(2^j y).
```

The first sum terminates, so $y=x/n$ and the smaller graphs suffice to
compute $f(y)$. The second gives increasing precision even when the data
are restricted to binary reports. At arrival 5 the first three digits at
cutoffs 24, 48 and 96 are 0, 1 and 1.

```pycon
>>> digit_sum(F(12, 5), 3)
Fraction(3, 8)
>>> F(12, 5) % 1 - digit_sum(F(12, 5), 3)
Fraction(1, 40)

```

## 3. A finite experiment with a frequency cutoff

Use a common coordinate for each odd $3\le n\lt2X$. Let the cutoff run
from $X$ to $2X$ and compare the vectors at different graph sizes by their
ordinary inner product. The log clock and common density normalization
are choices. For either measured bit $b$ or reconstructed signal $f$ put

```math
H_{g,n}(v)=\sqrt{2/X} g(Xe^v/n) \mathbf 1_{[0,\log 2)}(v),
\qquad \widehat H(t)=\int_{\mathbb R} H(v)e^{-itv} dv.
```

**Finite result.** For integer $X\ge4$, real $T\ge2$ and complex
coefficients take $g=\alpha b+\beta f$ and $\mu=|\alpha|^2+|\beta|^2$.
The paper proves, uniformly in both cutoffs,

```math
\int_0^T t^2\sum_n|\widehat H_{g,n}(t)|^2 dt
=\mu T\log\min(X,T)+O(\mu T).
```

Why does the smaller cutoff win? Rows with $X/n\gt T$ are too numerous
in jumps for the diagonal estimate. There are at most $X/T$ such rows.
Plancherel bounds their combined contribution by $O(T)$. Each remaining
row contributes about $X/n$ interior jumps before normalization.
Sections 3–4 of the paper bound the interactions between distinct jumps
and the two window endpoints. Summing over the remaining odd labels
gives the logarithm.

Here is the arithmetic inside the proof. Count only strict interior
crossings $X\lt kn\lt2X$ with $X/n\le T$. The first entry is the sum
of squared jumps of either signal. The second sums the products of the
two jumps. These integers omit the endpoint and off-diagonal terms.

```pycon
>>> [jump_gram(12, T) for T in (2, 4, 16)]
[(10, -4), (15, -5), (15, -5)]

```

The binary jumps alternate in sign. Each fractional jump is minus one.
Their squares agree, and their products cancel in successive pairs.
The mixed integral is only $O(T)$. For either signal, taking $X$ near
$\sqrt T$ captures half the leading term. Taking $X$ near $T/\log T$
captures the full leading coefficient. This compares integrated energies.
It gives no pointwise error estimate for zeta.

## 4. Where the half comes from

Over all odd labels, the Riemann sum in $n/X$ gives measure $dy/y^2$
after substituting $y=X/n$. In $u=\log y$ the square root of the
Jacobian preserves the squared norm. Hence $h(u)=e^{-u/2}f(e^u)$.
Summing the occupied intervals of the binary signal and then the
geometric series of doubled signals gives

```math
s=\tfrac12+it,\qquad
\int_0^\infty b(y)y^{-s-1} dy=\frac{(1-2^{1-s})\zeta(s)}{s},
\qquad \widehat h(t)=-\frac{\zeta(s)}{s}.
```

The half belongs to the norm. The complex phase enters with comparison
across scales. The zeros of the transform record cancellation over those
scales. An individual row can still have a positive meeting probability.

## 5. Counting the crossings

Take $a\gt0$, $d=e^a-1$ small and $K=\lfloor1/d\rfloor$. Up to $K$ the
difference $f((1+d)y)-f(y)$ equals $dy$ minus the indicators of disjoint
intervals from $k/(1+d)$ to $k$. Each interval has weight $d/k$. Squaring
also counts a drift and a cross term. In the next formula $d$ is a scalar
and the integration variable is $y$.

```math
J_K=\int_0^K (f((1+d)y)-f(y))^2\frac{dy}{y^2}
=d^2K+d\sum_{k=1}^K\frac1k-2dK\log(1+d).
```

```pycon
>>> K, lo, hi = jump_bounds(F(1, 10))
>>> K, F(202276465788, 10**12) < lo < hi < F(202276465789, 10**12)
(10, True)

```

Bounding the remaining integral by $1/K$ already gives the leading
term. To recover the next one, rescale by $u=d\cdot y$ and put $x=1/d$,
$z=f(u)$, $p=f(xu)$ and $q=f((x+1)u)$. The two possible carries give

```math
(q-p)^2=z(1-z)+(1-2z)(p-q).
```

The first part sums by Stirling's formula. In the second part the two
periodic primitives have matching phases at every integer endpoint,
because the two frequencies differ by exactly one. Section 7 proves
the extra order of cancellation this gives. For $r=|a|$ near zero and
$A_0=\log(2\pi)-\gamma$, the resulting squared distance is

```math
\lVert h(\cdot+a)-h\rVert_2^2
=r(\log(1/r)+1-A_0)+(1-A_0/4)r^2+O(r^3\log(2/r)).
```

## 6. Returning to the critical line

Plancherel turns the distance into a cosine integral with density
$|\zeta(1/2+it)|^2/(1/4+t^2)$ and factor $1/\pi$. The leading cusp
matches the cosine integral with density
$(\log|t|+2\gamma-\log(2\pi))/t^2$. Test the difference against two smooth
bounds on the frequency interval. The quadratic term costs a bounded
amount by integration by parts. A transition of width $\sqrt T$ balances
the two error estimates. Section 8 proves

```math
\int_0^T|\zeta(1/2+it)|^2 dt
=T\log(T/(2\pi))+(2\gamma-1)T+O(\sqrt T\log T).
```

This is a classical theorem. The derivation shows which part of the
answer the origin measurement supplies and where Fourier analysis
enters. Average energy cannot locate individual zeros or establish the
Riemann hypothesis. The [literature study](../paper/sieve-mean-square/literature.md)
traces earlier proofs and the [claim map](../paper/sieve-mean-square/CLAIM_MAP.md)
separates the paper arguments from the finite checks.

Run the chapter and replay from the repository root.

```bash
python -B -m doctest doc/sieve-mean-square.md
python -I -S -B verify_sieve_mean_square.py
```
