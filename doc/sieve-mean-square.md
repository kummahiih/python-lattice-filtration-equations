# CXCIII — Why does the zeta mean square grow like T log T?

[Ordered sieve](sieve-family.md) · [Lattice API example](probability-root.md) · [Paper](../paper/sieve-mean-square/sieve-mean-square.pdf) · [Literature study](../paper/sieve-mean-square/literature.md) · [Exact checks](../verify_sieve_mean_square.py)

**Version 2 · 21 December 2026** · [Paper and replay repository](https://github.com/kummahiih/Probability-root-prime-sieve)

Two walkers arrive at 3. The graph has twelve labels. Their origins are hidden.
Each can tell us whether the arrow they just used survives the first pruning.
How does this one bit change as the graph grows?

At 15 labels there is one more possible origin for arrival 3. At 18
there is another. Each arrival label has its own schedule. When the
graph grows by $X$ labels, arrival 3 gains about $X/3$ origins, arrival
5 about $X/5$, and so on. Adding those rates gives a harmonic sum.
That is where the logarithm first appears.

**What we learn.** The finite graph reproduces a predictable share of the
leading growth in the zeta mean square. We can measure that share by
watching the graph double. A second calculation uses all scales to
derive the classical formula, including the term proportional to $T$.
It also explains why the real part $1/2$ occurs in this measurement.

The experiment and the finite result are in Sections 1–3 below.
Sections 4–6 follow the connection to zeta. The paper gives the proofs.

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
stationary edge flux supply the square roots. The walkers are sampled
on the original graph. We ask whether each traversed edge would
survive the sieve.

Write $L_N$ for the original degree sum. A prescribed oriented edge has
probability $1/L_N$. If $q_{RR}$ and $q_{DD}$ count the joint meeting
probabilities with both eligible reports retained or both deleted, then
$q_{RR}=(R/L_N)^2$ and $q_{DD}=(D/L_N)^2$ by independence. Thus

```math
L_N(\sqrt{q_{RR}}-\sqrt{q_{DD}})=R-D
=b(N/n),\qquad b(y)=\lfloor y\rfloor-2\lfloor y/2\rfloor.
```

Pair each deletion with the retained origin immediately before it. The
event that both walkers use the leftover origin has probability
$b(N/n)^2/L_N^2$. The bit is its nonnegative root in edge units. The same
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

## 3. How much does a finite graph capture?

### 3.1 Follow one arrival through a doubling

Start at $X=12$. Vary the cutoff $x$ from 12 to just below 24.
There are $\lfloor x\rfloor$ labels in the graph. Every time a new
multiple of 3 enters, one more origin can reach 3.

| Cutoff | Eligible origins at 3 | Retained | Deleted | Bit |
|---|---|---:|---:|---:|
| 12 to just below 15 | 1, 6, 9, 12 | 2 | 2 | 0 |
| 15 to just below 18 | 1, 6, 9, 12, 15 | 3 | 2 | 1 |
| 18 to just below 21 | 1, 6, 9, 12, 15, 18 | 3 | 3 | 0 |
| 21 to just below 24 | 1, 6, 9, 12, 15, 18, 21 | 4 | 3 | 1 |

Try counting from the original edges. The first two outputs are the
numbers retained and deleted. The function below subtracts them.

```pycon
>>> def bit(N, n):
...     retained, deleted, _, _ = row_counts(N, n)
...     return retained - deleted
>>> [bit(N, 3) for N in (12, 15, 18, 21)]
[0, 1, 0, 1]
>>> [bit(N, 5) for N in (12, 15, 20)]
[0, 1, 0]

```

Both bits start at zero. The fractional readings are already different,
since $f(12/3)=0$ and $f(12/5)=2/5$. To recover a fractional reading
we need the scale and the other bits from Section 2.

There are two ways to look at the change near 15. Sampling graph sizes
14 and 15 gives fractional readings $4/5$ and 0 at arrival 5. If we follow
the continuous cutoff up to 15, the fraction approaches 1 and then resets
to 0. Its jump is therefore $-1$. The known scale $x/5$ varies continuously
between integer graph sizes.

### 3.2 Read the equation as a sequence of measurements

**Choose a clock.** Going from 12 to 15 and going from 16 to 20 are both
increases of 25%. They occupy equal lengths on the clock $v=\log(x/X)$.
Every doubling runs from zero to $\log 2$. The clock measures graph size.
Each walker makes just one observed step.

**Record each arrival.** Use a fixed coordinate for every odd
$3\le n\lt2X$. Choose one signal $g$ at a time, either the bit $b$ or
the fractional reading $f$. Record it during the doubling and set it to
zero outside that window.

```math
H_{g,n}(v)=\sqrt{2/X} g(Xe^v/n) \mathbf 1_{[0,\log 2)}(v).
```

The square root compensates for the density of odd labels. Once squared,
each active bit contributes $2/X$, which is $1/6$ in our example. Keep
the divisor fixed throughout the observation. Before a label enters, its
bit is zero and its fractional reading is simply the known ratio $x/n$.

**Compare frequencies.** Fourier analysis measures how strongly each
row varies at different rates as the graph grows.

```math
\widehat H_{g,n}(t)=\int_0^{\log 2} H_{g,n}(v)e^{-itv} dv.
```

Here $t$ is an angular frequency in radians per unit of log size.
The complex phase compares scales. No phase is assigned to an individual
walker. In the paper's double integral we compare the same arrival at
two sizes, multiply one reading by the conjugate of the other, sum over
arrivals and weight by the phase of the separation. This gives the same
answer as transforming each row, squaring its magnitude and then adding.

**Measure changes.** A jump of size $\Delta$ at $v_0$ contributes
$\Delta e^{-itv_0}$ to $it\widehat H_{g,n}(t)$. Squaring explains the
factor $t^2$. The other terms come from the observation endpoints, the
continuous part of the signal and interactions among these contributions.
The paper derives them in Section 4.

**Add up to a frequency cutoff.** At frequency $t$ add the squared
strengths of the rows. Integrate the result up to the largest
frequency $T$ being examined.

```math
\mathcal E_g(X,T)=\int_0^T t^2\sum_n|\widehat H_{g,n}(t)|^2 dt.
```

This quantity is called energy. It is a measure of variation and can be
larger than one.

### 3.3 Why the answer contains the smaller cutoff

**Theorem 1 for a single signal.** For either choice and every integer
$X\ge4$ and real $T\ge2$,

```math
\mathcal E_g(X,T)=T\log\min(X,T)+O(T).
```

When $X$ reaches $T$, the main term is $T\log T$. When the frequency
cutoff exceeds the graph scale, the logarithm stops at $\log X$. The
energy can still grow linearly in $T$. The error is bounded by an
absolute constant times $T$ over both ranges.

Each row contains about $X/n$ jumps. In the proof we first count jumps
on rows with $X/n\le T$. Their individual squared contributions give a
harmonic sum starting near $\max(1,X/T)$. The factor 2 in the normalization
cancels the density of odd labels. The other rows still enter the energy.
There are at most $X/T$ of them. Plancherel bounds their combined
contribution by $O(T)$. The paper also bounds the interactions and
endpoint terms.

### 3.4 Reproduce the table in the paper

Count strict interior crossings $12\lt kn\lt24$. At each crossing the bit
changes by $+1$ or $-1$ and the fraction jumps by $-1$. Their squares
are both one. The products alternate in sign.

```pycon
>>> def changes(n):
...     return [N for N in range(13, 24) if bit(N, n) != bit(N-1, n)]
>>> changes(3), changes(5)
([15, 18, 21], [15, 20])
>>> [jump_gram(12, T) for T in (2, 4, 16)]
[(10, -4), (15, -5), (15, -5)]

```

The first entry counts squared jumps of either signal on the rows in
the jump estimate. The second sums their signed products. At $T=2$,
the smallest odd label in that estimate is 7. At $T=4$ two rows join it.

| Arrival | Interior changes of the bit | Squared jumps | Signed products summed |
|---|---|---:|---:|
| 3 | +1, −1, +1 | 3 | −1 |
| 5 | +1, −1 | 2 | 0 |

This accounts for both changes, from 10 to 15 and from −4 to −5. The
table leaves out the endpoints and interactions. It is one part of the
calculation of the energy.

For readers following the general theorem, combine the two signals as
$g=\alpha b+\beta f$. With complex weights and
$\mu=|\alpha|^2+|\beta|^2$, the result is

```math
\mathcal E_g(X,T)=\mu T\log\min(X,T)+O(\mu T).
```

The mixed integral is only $O(T)$ even though the same origins determine
both signals. The alternating jump products explain the cancellation.

### 3.5 How much of the leading term survives?

Divide the single-signal result by $T\log T$ and let $T$ grow.
Rounding graph sizes up to integers gives the following limits.

| Starting graph scale | Limiting share of the leading term |
|---|---:|
| $T^{1/4}$ | 25% |
| $\sqrt T$ | 50% |
| $T^{3/4}$ | 75% |
| $T/\log T$ | 100% |
| $T$ | 100% |

These are limits of ratios of integrated energies. They give no estimate
of the value of zeta at a particular frequency. The next calculation
works over all scales and derives the zeta formula separately.

## 4. Where the half comes from

Over all odd labels, the Riemann sum in $n/X$ gives measure $dy/y^2$
after substituting $y=X/n$. In $u=\log y$ the square root of the
Jacobian preserves the squared norm. In detail, $dy/y^2=e^{-u}du$.
Putting half the exponent in the signal gives $h(u)=e^{-u/2}f(e^u)$,
so squaring the signal restores exactly the required weight.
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

Divide by $T$ and the average squared magnitude grows like $\log T$.
The term proportional to $T$ in the integral depends on the continuous
change between jumps and on the overlap calculation. Counting jumps
alone already explains the logarithm.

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
