# CXCIII — Why does the zeta mean square grow like T log T?

[Ordered sieve](sieve-family.md) · [Lattice API example](probability-root.md) · [Exact checks](../verify_sieve_mean_square.py) · [Paper and replay repository](https://github.com/kummahiih/Probability-root-prime-sieve) · [v3 manuscript](../paper/sieve-mean-square/sieve-mean-square.pdf) · [Literature study](../paper/sieve-mean-square/literature.md)

[certXiv:2612.00135v3](https://certxiv.org/abs/certxiv:2612.00135v3) · [Published v3 PDF](https://certxiv.org/pdf/certxiv:2612.00135v3.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.25516861) · [Version 2](https://certxiv.org/abs/certxiv:2612.00135v2) · [Review of v2](https://certxiv.org/abs/certxiv:2612.00135v2#ai-review) · [Version 1](https://certxiv.org/abs/certxiv:2612.00135v1) · [Research repository](https://github.com/kummahiih/python-lattice-filtration-equations)

**Version 3.** The local paper and this chapter correct the quadratic
coefficient in the comparison with earlier work. Section 9 derives it
in two ways. The earlier review covers v2.

## 1. What changes when the graph grows?

Two walkers arrive at 3. The graph has twelve labels. Their origins are
hidden. Each reports whether the edge just crossed survives the first
step of a prime sieve. What can we learn from those reports?

At 15 labels there is one more possible origin for arrival 3. At 18
there is another. Each arrival label has its own schedule. When the
graph grows by $X$ labels, arrival 3 gains about $X/3$ origins, arrival
5 about $X/5$, and so on. Adding those rates gives a harmonic sum.
That is where the logarithm first appears.

**What has been formally proved?** For two walkers, the
[Lean proof](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89/lean)
counts the eligible origins and their report pairs. It proves that
reading the resulting bits at successively halved graph sizes recovers
the length of the origin list at every odd arrival $n\ge3$. The
probability model, the rule for an arbitrary number of walkers, the
limit of the meeting histogram and both energy estimates have written
proofs. The [certXiv replay report](https://certxiv.org/objects/verifications/job-02e2a0f6b1ba/FYKODVEZEEMGTO2RGHS4YF2MG2/report.json)
records the Lean check and Python runs for v2 only. The two steps
[readBits_eq](https://certxiv.org/abs/certxiv:2612.00135v2#claim-readBits_eq)
and [unpack_eq](https://certxiv.org/abs/certxiv:2612.00135v2#claim-unpack_eq)
have individual verification records. The
[combined claim](https://certxiv.org/abs/certxiv:2612.00135v2#claim-walker-reconstruction)
is listed separately with paper-level evidence.

**Contribution of the setup.** The [earlier sieve paper](https://certxiv.org/abs/certxiv:2612.00128v3)
inferred the pruning stage from where walks on the pruned graph met.
Here the walks stay on the original graph. A recorder filters steps
and classifies them by the sieve. We can then ask what the reports
determine even if the observer never sees the previous vertices.
[Chapter CXCII](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md) (Sections 2, 4 and 6) gave the two-walker rule, the limiting transform and the leading crossing count.
Section 2.1 shows why the same rule works for any fixed number.
Section 5.1 quantifies how closely a finite graph approximates the
complex transform of the limiting probability root.

**The two main energy results.** Over a single doubling of the graph, two
signals extracted from selected origins each have leading weighted
energy $T\log\min(X,T)$. Their mixed term loses the logarithm.
A separate calculation across all scales recovers the classical zeta
mean square, including the term proportional to $T$. The two calculations
count the same boundaries in different ways.

**Where probability enters.** Section 2 derives the signals from joint
probabilities. Section 5.1 asks a second question. If we keep only
meetings at the one origin left over after pairing, how are the arrival
labels distributed? On a logarithmic scale, taking the square root of
the limiting density produces the exponent $1/2$ in the critical line.
This gives a direct link between the walker and a zeta transform.

## 2. Which probability has this root?

On the labels 1 through $N$, draw an arrow $i\to j$ if $i$ is a proper
divisor of $j$. Forget directions for the walks. Each walker starts
independently, with probability proportional to the vertex degree,
and takes one step to a uniformly chosen neighbour.

For the sieve keep the directions. The hub 1 retains its arrows.
The first prime, 2, claims the even targets of its arrows. This
deletes arrows from later rows to those same targets. Stop here.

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
The walkers take their steps on the original graph. We then ask whether
each traversed edge would survive the sieve.

**The filter matters at a composite label.** Take $n=9$ and $N=12$.
There are two incoming origins on the original graph, 1 and 3. Both
arrows survive the first sieve step. Only the hub 1 is eligible because
3 is a proper divisor other than 1. Including it would give a retained
count of 2. The selected count is 1.

```pycon
>>> row_counts(12, 9)
(1, 0, 1, 0)

```

Write $L_N$ for the original degree sum. A prescribed oriented step from
$i$ has probability $(\deg i/L_N)/\deg i=1/L_N$. Write $R$ and $D$
for the retained and deleted counts among eligible origins.
Let $q_{RR}$ be the probability that both walkers arrive at this $n$
on eligible retained edges. Define $q_{DD}$ in the same way for deleted
edges. These are **unconditional joint probabilities**. The denominator
counts all ordered pairs of oriented steps on the original graph, including
pairs that arrive at different labels. Independence gives $q_{RR}=(R/L_N)^2$ and
$q_{DD}=(D/L_N)^2$. Thus

```math
L_N(\sqrt{q_{RR}}-\sqrt{q_{DD}})=R-D
=b(N/n),\qquad b(y)=\lfloor y\rfloor-2\lfloor y/2\rfloor.
```

Pair each deletion with the retained origin immediately before it. The
event that both walkers use the leftover origin has probability
$b(N/n)^2/L_N^2$. The bit is its nonnegative root in edge units. The same
quantity is the excess of matches since $(R-D)^2=R-D$ here. A zero of
this bit means the origin list paired off completely.

The same bit can also be found by counting. If $m=\lfloor N/n\rfloor$,
the $m$ eligible origins alternate between retained and deleted, starting
with a retained edge. Thus $R-D$ is 1 for odd $m$ and 0 for even $m$.
The square roots recover those counts from measured probabilities.

### Reading a fractional part

Halving the cutoff reads successive bits of the integer part. Doubling
reads the fractional digits. With a zero bit while a label is absent,

```math
\lfloor y\rfloor=\sum_{j\ge0}2^j b(y/2^j),
\qquad f(y)=y-\lfloor y\rfloor=\sum_{j\ge1}2^{-j}b(2^j y).
```

For example, at arrival 3 the cutoffs 12, 6 and 3 give list lengths
4, 2 and 1. Their bits are 0, 0 and 1, so we recover
$0+2\cdot0+4\cdot1=4$. This is the finite identity proved by
`Sieve.MeanSquare.walker_reconstruction`.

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

### 2.1 Why subtract disagreements?

Give a retained report the sign $+1$ and a deleted report the sign $-1$.
Multiply the signs for each ordered meeting. For two walkers the product
is positive on agreements and negative on disagreements. Try three
walkers at arrival 3 with nine labels. The eligible origins 1 and 9
are retained and 6 is deleted. There are 27 triples.

```pycon
>>> from itertools import product
>>> from math import prod
>>> scores = [prod(triple) for triple in product((1, -1, 1), repeat=3)]
>>> len(scores), scores.count(1), scores.count(-1), sum(scores)
(27, 14, 13, 1)

```

The total is one. There is also exactly one triple in which all three
walkers used the leftover origin 9. These two counts agree even though
a negative score cannot be the indicator of an event.

**Why is this rule forced?** Fix $k\ge1$ independent walkers. A symmetric
rule gives the same real score $a_i$ whenever $i$ reports are deleted.
Use the same scores for every row and size. Give a row with one eligible
origin one point. Require the total over ordered histories to stay
bounded as the number of eligible origins grows. Applying this bound to
the expectation alone would impose no restriction.

```math
P(R,D)=\sum_{i=0}^k\binom{k}{i}a_iR^{k-i}D^i.
```

Every odd row length $2j+1$ gives $P(j+1,j)$. This polynomial in $j$
is bounded on the nonnegative integers, so it is constant. At $j=0$ it
equals one. If $x\ne y$, substitute $j=y/(x-y)$ into the polynomial
identity and multiply by $(x-y)^k$. Each term has total degree $k$,
so this gives $P(x,y)=(x-y)^k$. Continuity gives the same result at
$x=y$. The binomial coefficients now force $a_i=(-1)^i$.

Thus every fixed number of walkers gives the same total, since
$(R-D)^k=R-D$ for the selected sieve rows. The expected signed score
at arrival $n$ is $b(N/n)/L_N^k$, which also equals the probability
that all walkers used the one unpaired origin. The factor $L_N^{-k}$
cancels when we normalize over arrivals. We can recover this distribution
from the exact report probabilities without knowing which particular
meetings came from that origin.

## 3. What can we measure during one doubling?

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

### 3.5 From a jump count to the full energy

Take the bit row before multiplying by $\sqrt{2/X}$. List its signed
jumps $d_j$ at clock readings $v_j$, including the two ends of the window
whenever the signal switches on or off there. For row 3 at $X=12$, the
bit starts at zero, changes three times and finishes at one. Switching
it off when the observation ends gives a fourth jump.

For each row, squaring the sum of jump contributions gives a constant
term and cosine terms from pairs of jumps. Integrating gives

```math
\mathcal E_b(X,T)=\frac2X\sum_n\left[
T\sum_j d_j^2+2\sum_{i\lt j}d_i d_j
\frac{\sin(T(v_j-v_i))}{v_j-v_i}\right].
```

Across all rows, there are 15 interior jumps and 11 endpoint jumps,
3 at the start and 8 at the end.
At $T=16$ the first term alone would give $16\times26/6$. The pair
terms reduce this value. Here is the full calculation in the
[numerical examples](../check_sieve_revision.py).

```pycon
>>> from check_sieve_revision import bit_energy
>>> interior, endpoints, energy = bit_energy(12, 16)
>>> interior, endpoints, round(energy, 8)
(15, 11, 55.53786555)

```

For fixed $X=12$ the pair terms stay bounded as $T$ grows. Thus
$\mathcal E_b(12,T)/T$ tends to $26/6=13/3$. This illustrates why
we keep the $O(T)$ error in Theorem 1 when the graph size is fixed.

### 3.6 How much of the leading term survives?

Divide the single-signal result by $T\log T$ and let $T$ grow.
Rounding graph sizes up to integers gives the following limits.

| Starting graph scale | Limiting share of the leading term |
|---|---:|
| $T^{1/4}$ | 25% |
| $\sqrt T$ | 50% |
| $T^{3/4}$ | 75% |
| $T/\log T$ | 100% |
| $T$ | 100% |

These ratios compare integrated growth rates. Theorem 1 does not
give pointwise values of zeta or prove that its finite spectra converge
to the full-scale zeta spectrum.

### 3.7 Can this sum of squared transforms vanish?

For every integer $X\ge4$ and every real $t$, the sum
$\sum_n|\widehat H_{b,n}(t)|^2$ is strictly positive.
To see this, choose two distinct odd labels $m,n$ strictly between
$X$ and $2X$. There are always at least two. A label in that range
first enters during the doubling and never gains a second eligible origin.
Its bit is a single pulse of length $L_n=\log(2X/n)$.

At zero frequency the integral of each pulse is positive. At any other
frequency integrating the exponential over the pulse gives a factor
$1-e^{-itL_n}$. This vanishes only when $tL_n$ is an integer multiple
of $2\pi$. A simultaneous zero would force the ratio of the two pulse
lengths to be rational. Exponentiating gives
$(2X/n)^p=(2X/m)^q$ for some positive integers $p,q$. Count the factors
of two on each side after clearing denominators. Since $m,n$ are odd,
we must have $p=q$, which forces $m=n$. That contradicts our choice.

Squaring the rows separately prevents cancellation between arrivals.
The weight $t^2$ in the energy integral does vanish at $t=0$.
In Section 5 we add contributions with their phases before taking
a magnitude. That order of operations allows a different kind of zero.

## 4. How does the error stay uniform?

Set $Y=X/n$. Two successive crossings at indices $k$ and $k+1$
are $\log(1+1/k)$ apart on the clock. When $Y$ is large, many
crossings occur in a short time. This is why the proof treats
$Y\gt T$ separately, bounding those rows by their total squared length.

For $Y\le T$, integration by parts separates the interior jumps, the
two ends of the observation and the smooth change between multiples.
The sum of squared jumps is $Y+O(1)$ for weights satisfying
$|\alpha|^2+|\beta|^2=1$. The products of the jumps of the two
signals alternate, so the constant in this estimate is uniform over
those weights. A finite Hilbert inequality bounds the interaction of
different interior jumps.

The proof then sums the error terms over the rows with $Y\le T$.
For example, the normalized sum of $Y^2$ is bounded by

```math
\frac{2}{X}\sum_{n\ge\max(1,X/T)}\left(\frac Xn\right)^2
\ll \frac{X}{\max(1,X/T)}\le T.
```

Allowing all positive integers in this bound only increases the sum.
The remaining powers are handled by the same integral comparison.
This is how a single constant covers all graph sizes and cutoffs.

## 5. Where does the half come from?

Use all odd labels and put $y=X/n$. In the limit, equally spaced
samples of $n/X$ give measure $dy/y^2$. The substitution $u=\log y$
turns this into $e^{-u}du$. To preserve the integral of a squared
signal, include the square root of that weight in the signal itself.

```math
h_g(u)=e^{-u/2}g(e^u),\qquad
\widehat h_g(t)=\int_0^\infty g(y)y^{-s-1} dy,\qquad s=\tfrac12+it.
```

The bit $b$ equals one on $[1,2),[3,4),[5,6),\ldots$. Integrate
over each occupied interval and add the contributions in order.

```math
s\widehat h_b(t)
=\sum_{j\ge1}\left[(2j-1)^{-s}-(2j)^{-s}\right]
=\eta(s)=(1-2^{1-s})\zeta(s).
```

Here $\eta$ is the alternating Dirichlet series. The identity with
zeta follows first by separating the series for $\Re s\gt 1$ and then
by analytic continuation. Applying the binary expansion of Section 2
and summing a geometric series yields $\widehat h_f(t)=-\zeta(s)/s$.
Since $|2^{1-s}|=\sqrt2$ on the critical line, both transforms vanish
exactly at its zeta zeros.

### 5.1 From a distribution of meetings to a zeta transform

**Condition on a specific meeting.** Fix a single graph size $N\ge3$.
Keep a pair of walker steps if the two arrive together at an eligible
odd label, both using that label's leftover origin from Section 2.
Each label with $b(N/n)=1$ contributes exactly one such pair, with
probability $1/L_N^2$. The events for different labels are disjoint.
Conditional on keeping the meeting, each of those labels is equally likely.

For instance, when $N=12$, the only possibilities are 7, 9 and 11,
each with conditional probability $1/3$.

```pycon
>>> [n for n in range(3, 13, 2) if bit(12, n)]
[7, 9, 11]

```

**Make a histogram.** The data are discrete. Give each arrival an interval
centred on the ratio $n/N$ and spread its probability uniformly across
that interval. Odd labels are spaced by 2, so the intervals have width
$2/N$ and consecutive ones meet at their ends. For odd $N$, keep the
last interval intact even though it extends slightly beyond 1. This
smoothing is a choice we make when interpreting the observations.

Use $r$ for the ratio coordinate. With the sum over odd $3\le n\le N$,
the occupied intervals and their total length are

```math
I_n=[(n-1)/N,(n+1)/N),\qquad
B_N(r)=\sum_n b(N/n)\mathbf 1_{I_n}(r),\qquad
M_N=\frac{2}{N}\sum_n b(N/n).
```

At $N=12$ the three occupied intervals together cover $[1/2,1)$, so
$M_{12}=1/2$. The histogram density there is $1/M_{12}=2$.

Now set $u=-\log r$. The density of $u$ and its nonnegative square root
are especially simple because $B_N$ only takes the values zero and one.

```math
p_N(u)=\frac{e^{-u}B_N(e^{-u})}{M_N},
\qquad
\sqrt{p_N(u)}=\frac{e^{-u/2}B_N(e^{-u})}{\sqrt{M_N}}.
```

**The histogram limit.** Let $B_\infty(r)=b(1/r)$ for $r\gt 0$. Its occupied
intervals are $(1/(2j),1/(2j-1)]$ for $j=1,2,\ldots$. Adding their
lengths gives the alternating harmonic sum $\log 2$. The limiting
density is $p(u)=e^{-u}b(e^u)/\log 2$. Its square root is exactly
$h_b(u)/\sqrt{\log 2}$.

To see how fast the finite picture approaches this limit, let $S$ be
the set on which $B_N$ and $B_\infty$ differ. For $N\ge4$, split the
length of this set into two parts.

- Below $1/\sqrt N$, even a complete mismatch costs at most $1/\sqrt N$
  in length.
- Above this cutoff, a mismatch requires a jump of $B_\infty$ between a cell
  centre and the observed ratio. The distance is at most $1/N$.
  Any relevant jump $1/k$ is therefore at least $1/(2\sqrt N)$.
  There are at most $2\sqrt N$ such jumps, each with a neighbourhood
  of length $2/N$.

Consequently $|M_N-\log 2|\le |S|\le5/\sqrt N$. Before normalization,
the square of the $L^2$ error of the roots equals $|S|$. Their $L^1$
error is $\int_S r^{-1/2} dr$, at most $2\sqrt{|S|}$ because the
weight decreases. Normalization preserves the resulting $O(N^{-1/4})$
bound in each norm. The $L^1$ bound also controls the Fourier error
at every frequency, since the phase has magnitude one.

**What cancels?** Integrating over the occupied cells gives a finite
sum and a uniform approximation for all real $t$, with $s=1/2+it$.

```math
\begin{aligned}
A_N(t)&=\int_{\mathbb R}\sqrt{p_N(u)} e^{-itu} du \\
&=\frac{N^{-s}}{s\sqrt{M_N}}\sum_n b(N/n)\big[(n+1)^s-(n-1)^s\big] \\
&=\frac{\eta(s)}{s\sqrt{\log 2}}+O(N^{-1/4}).
\end{aligned}
```

Taking the transform of $p$ itself would give
$\eta(1+it)/[(1+it)\log 2]$, with value 1 at $t=0$. The square root
moves the real part from 1 to $1/2$. The walkers supply the probabilities.
The Fourier transform supplies the phases that can cancel.

Try the known first positive critical-line zero at $t\approx14.134725$.
The calculation takes its height as input.

```pycon
>>> from check_sieve_revision import FIRST_ORDINATE, occupied_cells, root_transform
>>> def magnitude(N):
...     return abs(root_transform(N, FIRST_ORDINATE, occupied_cells(N)))
>>> [round(magnitude(N), 6) for N in (1200, 12000, 120000)]
[0.033313, 0.010844, 0.001271]

```

At every fixed critical-line zero these magnitudes tend to zero.
The bound does not require the finite values to vanish or decrease at
every step. It controls the **weighted** transform. Solving for zeta
introduces a factor of order $|s|$ in the error. This is a result about
the histogram at one graph size at a time. The sum of squared bit transforms in
Section 3 remains strictly positive.

## 6. Counting the crossings

The mean-square calculation uses the full fractional signal $h=h_f$.
Write $D(a)=\lVert h(\cdot+a)-h\rVert_2^2$. It measures how much the
signal changes under a shift in log size. An integer boundary produces
a large change even when the shift is small.

For a small positive shift put $d=e^a-1$ and $K=\lfloor1/d\rfloor$.
First measure the change in the fractional part alone. Call the resulting
integral $J(d)$. Write $J_K$ for its part up to $K$. Below $K$ the
difference $f((1+d)y)-f(y)$ equals $d\cdot y$ minus the indicators of disjoint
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

Take the upper limit to infinity in the integral defining $J_K$ to
obtain $J(d)$. The extra part is at most $1/K$, since the difference
of two fractional parts has magnitude at most one. To restore the
weight in $h$, expand both squares and change variables. With
$A_0=\lVert h\rVert_2^2=\log(2\pi)-\gamma$ and Euler's constant
$\gamma$, this gives

```math
D(a)=e^{-a/2}J(d)-(e^{a/2}+e^{-a/2}-2)A_0.
```

The harmonic sum in $J_K$ already explains the leading term
$a\log(1/a)$ in $D(a)$. Getting the linear term in the zeta mean
square requires a more accurate calculation of what lies beyond $K$.

## 7. What changes when crossings overlap?

Rescale by $u=d\cdot y$ and put $x=1/d$, $z=f(u)$, $p=f(xu)$ and
$q=f((x+1)u)$. The interval now starts at $\varepsilon=dK$, which is
close to 1. Adding $z$ to $p$ either crosses an integer or stays below
one. The two possible carries give

```math
(q-p)^2=z(1-z)+(1-2z)(p-q).
```

The first part sums by Stirling's formula. For the oscillating part,
let $B(v)=(f(v)^2-f(v)+1/6)/2$ denote the periodic polynomial here.
An antiderivative of $p-q$ is
$P(u)=B(xu)/x-B((x+1)u)/(x+1)$. At every integer $n$ the two arguments
of $B$ differ by an integer. Also $x\varepsilon=K$ is an integer.
Consequently

```math
P(n)=\frac{B(xn)}{x(x+1)},\qquad
P(\varepsilon)=\frac{1}{12x(x+1)}
+\frac{\varepsilon(1-\varepsilon)}{2(x+1)}.
```

Each summand in the definition of $P$ can be of order $1/x$.
Their difference at these endpoints is only $O(1/x^2)$ because
$1-\varepsilon\le1/x$. The paper integrates by parts twice to show
that this extra power survives summation. With $r=|a|$ near zero,
the resulting squared distance is

```math
\lVert h(\cdot+a)-h\rVert_2^2
=r(\log(1/r)+1-A_0)+(1-A_0/4)r^2+O(r^3\log(2/r)).
```

## 8. Returning to the critical line

### 8.1 Matching the singular term

Plancherel expresses $D(a)$ as an integral of $1-\cos(at)$ against
$|\widehat h(t)|^2/\pi$. The comparison function
$G(t)=\log|t|+2\gamma-\log(2\pi)$ gives exactly the first term of
the expansion when we replace $|\widehat h(t)|^2$ by $G(t)/t^2$.
This identifies the constant that will accompany the logarithm.

### 8.2 Quantitative smoothing lemma

The goal is to integrate $F(t)=t^2|\widehat h(t)|^2$ up to a sharp
cutoff $T$. The paper's smoothing lemma uses the expansion in Section 7
to compare this integral with that of $G$. The key observation is that
$F$ is nonnegative. It lets us bound its integral between two smoothly
weighted integrals, one ending a little earlier and one a little later.
The function $G$ can be negative near zero. We use it only after
forming the bounds.

Integration by parts twice keeps the quadratic term's contribution
bounded. The remaining error grows if the transition becomes too
narrow. Widening the transition increases the error at the edge of
the interval. A width of order $\sqrt T$ balances these two costs.

Finally $|\zeta(1/2+it)|^2=F(t)+|\widehat h(t)|^2/4$. The last term
has bounded integral by Plancherel. Integrating $G$ gives Theorem 2.

```math
\int_0^T|\zeta(1/2+it)|^2 dt
=T\log(T/(2\pi))+(2\gamma-1)T+O(\sqrt T\log T).
```

Divide by $T$ and the average squared magnitude grows like $\log T$.
The term proportional to $T$ in the integral depends on the continuous
change between jumps and on the overlap calculation. Counting jumps
alone already explains the logarithm.

[Hardy and Littlewood (1916), §§2.41–2.44](https://doi.org/10.1007/BF02422942)
proved the leading $T\log T$ asymptotic.
[Ingham (1928), Theorem A′, p. 294](https://doi.org/10.1112/plms/s2-27.1.273)
gives the two terms with the error bound displayed above.
[Atkinson (1949), pp. 353–354](https://doi.org/10.1007/BF02395027)
credits Littlewood with the linear term and describes Titchmarsh's
later improvement to the error bound. Atkinson's own formula expresses
the error using oscillating sums involving the divisor function.

## 9. What the calculation establishes

The finite theorem controls the energy of two signals during one
doubling. The histogram result explains how selected meetings produce
a transform on the critical line. The crossing calculation recovers a
classical mean square by a separate argument. All three use the same
sieve boundaries. None locates an unknown zero or proves the Riemann
hypothesis.

### 9.1 Why is the quadratic coefficient −3/4?

The same shift has three useful descriptions. $J$ measures the squared
change in the fractional part. $A$ measures the overlap of the two
fractional parts. $D$ includes the changing weight of the signal on
the logarithmic scale. Keeping these separate lets us check the
coefficient before we change scales.

**From the crossing count to the overlap.** Write

```math
A(\lambda)=\int_0^\infty f(y)f(\lambda y)\frac{dy}{y^2},
\qquad A(1)=A_0.
```

Expand the square in $J(d)$ from Section 6. The unshifted square
integrates to $A_0$. Substituting $u=(1+d)y$ in the shifted square
gives $(1+d)A_0$. The product contributes $-2A(1+d)$. Hence

```math
J(d)=(2+d)A_0-2A(1+d).
```

Before changing scales, the overlap estimate in Section 7 of the paper
gives, for small $d\gt0$,

```math
J(d)=d\bigl(\log(1/d)+1-A_0\bigr)+\frac32 d^2+O(d^3).
```

Solve for the product integral by subtracting $J(d)/2$ from
$(1+d/2)A_0$. The $3/2$ becomes $-3/4$.

```math
A(1+d)=A_0+\frac d2\log d+
\left(A_0-\frac12\right)d-\frac34d^2+O(d^3).
```

**Check against the original formula.** In
[Báez-Duarte, Balazard, Landreau and Saias (2003), Proposition 98, p. 44](https://arxiv.org/pdf/math/0306251v1#page=44),
the expansion at $p/q$ contains the term

```math
-\frac{q(p+q\pm1)}{4p^2}t^2.
```

Here $p$ and $q$ denote the numerator and denominator. Take $p=q=1$
and $t=d\gt0$. The plus sign applies, so the numerator is
$1(1+1+1)=3$. The cotangent sums are empty, and the linear
coefficient is $A_0/2+(A_0-1)/2=A_0-1/2$. This gives the same expansion
as the crossing calculation. The comparison in Section 9 of the v2
paper used $-1/4$ for the quadratic coefficient. The correction leaves
the independent calculation in Sections 6–7 and the mean square unchanged.

**From the overlap to the weighted distance.** By symmetry of the
distance take $r=|a|$ and put $d=e^r-1$. Substituting the identity for
$J$ into the distance gives

```math
D(a)=2A_0-2e^{-r/2}A(1+d)
=e^{-r/2}J(d)-(e^{r/2}+e^{-r/2}-2)A_0.
```

Keep the cubic term in the first factor because it multiplies a logarithm.

```math
e^{-r/2}d=e^{r/2}-e^{-r/2}=r+\frac{r^3}{24}+O(r^5),
\qquad \log d=\log r+\frac r2+O(r^2).
```

Since $e^{-r/2}d^2=r^2+O(r^3)$, the quadratic term in $J$ contributes
$3r^2/2$. Expanding $\log(1/d)$ subtracts $r^2/2$. The weight subtracts
$A_0r^2/4$. Together these give $(1-A_0/4)r^2$. The logarithm also
produces a term of order $r^3\log(1/r)$.

```math
D(a)=r\bigl(\log(1/r)+1-A_0\bigr)
+\left(1-\frac{A_0}{4}\right)r^2
+\frac{r^3}{24}\log(1/r)+O(r^3).
```

Grouping the last two terms gives the remainder used in Section 7.
Here is the arithmetic for $A$, $J$ and the rational part of the
quadratic coefficient in $D$, in that order.

```pycon
>>> from fractions import Fraction as F
>>> p = q = 1
>>> c_A = -F(q * (p + q + 1), 4 * p**2)
>>> c_J = -2 * c_A
>>> c_A, c_J, c_J - F(1, 2)
(Fraction(-3, 4), Fraction(3, 2), Fraction(1, 1))

```

### 9.2 Does the full integral give the same coefficient?

The six examples in Section 6 stop at the last disjoint crossing.
Here we keep the infinite tail. Subtract the known lower-order
terms and divide by the scale of the term we want to measure.

```math
C(d)=\frac{A(1+d)-(1+d)A(1)-\tfrac12 d\log d+\tfrac12 d}{d^2}.
```

If the expansion above holds, then $C(d)=-3/4+O(d)$. Using the old
coefficient would predict a limit of $-1/4$. The
[independent check](../check_autocorrelation.py) integrates both
$A(1+d)$ and $A(1)$ from the definition. It uses no value of Euler’s
constant, no crossing formula and no asymptotic expansion for $A$.

**One period at a time.** For positive integers $p,q$, put
$y=q(k+u)$ with $k$ a nonnegative integer and $0\le u\lt1$.
Adding a period leaves both fractional parts unchanged. Write
$h(u)=\lbrace qu\rbrace\lbrace pu\rbrace$. The denominator is the
only part that changes from one period to the next.

```math
q A(p/q)=\int_0^1\frac{h(u)}{u^2} du
+\sum_{k\ge1}\int_0^1\frac{h(u)}{(k+u)^2} du .
```

Split the unit interval at the multiples of $1/p$ and $1/q$. On each
piece the two floors $i=\lfloor qu\rfloor$ and $j=\lfloor pu\rfloor$
are constant. The first integrand becomes
$pq-(pi+qj)/u+ij/u^2$. Both floors vanish next to zero. Elsewhere we
only need rational arithmetic and logarithms of endpoint ratios.

**How to keep the tail.** For $k\ge1$, expand the reciprocal square
about the midpoint. The expansion parameter $(2u-1)/(2k+1)$ has
absolute value at most $1/3$. With the first 40 powers this gives

```math
H_m=\int_0^1 h(u)(2u-1)^m du,\qquad
S_s=\sum_{k\ge1}(2k+1)^{-s},
```

```math
q A(p/q)=\int_0^1\frac{h(u)}{u^2} du
+4\sum_{m=0}^{39}(-1)^m(m+1)H_m S_{m+2}+R .
```

The moments are exact integrals of polynomials on the same pieces.
Odd powers matter. For example, when $p=q=1$, $h(u)=u^2$ and
$H_1=1/6$. Since $0\le h\le1$, we have $|H_m|\le1/(m+1)$.
A decreasing integral bound gives $S_s\le(5/2)3^{-s}$ for $s\ge2$.
The sum of absolute bounds converges, so we may integrate and sum
term by term. The omitted terms satisfy

```math
|R|\le\sum_{m\ge40}\frac{10}{3^{m+2}}=\frac5{3^{41}} .
```

For $S_2$ use $(2k+1)^{-2}=(1-(2k+1)^{-2})/(4k(k+1))$.
Bounding the numerator leaves a telescoping sum. For higher powers
the integral bounds differ by just the first omitted term. To bound
$\log x$ for $1\le x\le2$, put $z=(x-1)/(x+1)$ and sum 32 terms of
$2\sum_{j\ge0}z^{2j+1}/(2j+1)$. Since $z\le1/3$, a geometric tail
bound applies. The code includes the rounding error of every division
that uses a fixed denominator.

**What the numbers show.** Each row gives outward bounds, rounded
to six decimal places.

```pycon
>>> from check_autocorrelation import coefficient
>>> for n in (10, 100, 1000):
...     lo, hi = coefficient(n)
...     assert 0 <= hi - lo < F(4, 10**11)
...     lower = (lo * 10**6) // 1
...     upper = -((-hi * 10**6) // 1)
...     print(f"{lower/10**6:.6f} < C(1/{n}) < {upper/10**6:.6f}")
-0.706172 < C(1/10) < -0.706171
-0.745331 < C(1/100) < -0.745330
-0.749530 < C(1/1000) < -0.749529

```

At the smallest step the value is within $0.000471$ of $-3/4$
and more than $0.49$ from $-1/4$. These three finite intervals
are a useful check on the substitution. The proof in Section 7
controls the limit for all sufficiently small positive steps.

The [literature study](../paper/sieve-mean-square/literature.md) traces earlier proofs. The
[source guide](../paper/sieve-mean-square/EVIDENCE.md) links to the relevant passages and replay records.
The [claim map](../paper/sieve-mean-square/CLAIM_MAP.md) sets out what the written argument,
formal proofs and computational checks establish.

### Reproduce the examples

From the [paper repository](https://github.com/kummahiih/Probability-root-prime-sieve) run `python -B -m doctest chapter.md`.
From the research repository use
`python -B -m doctest doc/sieve-mean-square.md`.
From either repository root, run the exact checks and numerical examples
separately with Python 3.10 or later.

```bash
python -I -S -B verify_sieve_mean_square.py
python -I -S -B check_sieve_revision.py
python -I -S -B check_autocorrelation.py
```

The published v1 [verifier snapshot](https://github.com/kummahiih/Probability-root-prime-sieve/blob/19b1a7071dc4aa542197787511c8ec9dc003402d/verify_sieve_mean_square.py)
and [journal replay](https://github.com/kummahiih/Probability-root-prime-sieve/blob/836aa8ec2e570f52679bc5c7260406986146afca/verify_sieve_mean_square.py)
used identical Python verifier files. The 145 window evaluations cover
144 distinct parameter pairs because the loop visits $(5,5)$ twice.
The v1 replay covers selected finite calculations. The estimates for
all graph sizes and the limiting integrals require the proofs.
