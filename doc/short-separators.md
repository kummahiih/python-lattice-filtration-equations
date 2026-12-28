# CCXXII — How rare are ambiguous sieve readings?

[Next chapter · CCXXIII](primitive-slopes.md) ·
[Previous chapter](cutoff-recovery.md) · [Choosing a row](observation-decisions.md) ·
[Integer targets](record-torsion.md) · [Translate estimates](overlap-audit.md#4-what-the-arithmetic-adds) ·
[Python](../src/lattice_filtration_equations/short_separators.py) ·
[Tests](../tests/test_short_separators.py) · [Lean scope](../lean/README.md#ccxxii--short-separators) ·
[Sources](../neighbors.md#arithmetic-of-repeated-readings)

The [tied-roots paper, Theorem 4](../paper/tied-roots/tied-roots.tex)
already proves that **one fixed row recovers almost every cutoff**. For
each fixed live odd row the fraction of cutoffs through $X$ that have
any other inverse tends to zero, even if the other inverse may exceed
$X$. This leaves room for infinitely many failures. Whether a fixed
collection always suffices from cutoff 9 remains open.

Consider the ambiguous row-3 reading $3/404$. The candidates are
174097 and 174151. The earlier rule chose row 87047. **Row 55**
works just because the candidates are 54 apart. Row 61 guarantees a
tie with the same count throughout the interval. Row 5 works if we
use the arithmetic of these particular candidates.

```pycon
>>> from fractions import Fraction as Q
>>> from itertools import combinations
>>> from lattice_filtration_equations.cutoff_recovery import PairEquation, root_tests
>>> from lattice_filtration_equations.tied_roots import recover, pair
>>> from lattice_filtration_equations.short_separators import (
...     short_row, interval_rows, grid_collisions)
>>> xs = recover(3, Q(3, 404))
>>> interval_rows(xs), short_row(xs[0])
((55, 61), 3347)
>>> [x//61 for x in xs]
[2854, 2854]
>>> tests = root_tests((3, 5, 9, 55, 61))
>>> PairEquation(combinations(xs, 2), tests).minimum()
[(5,), (55,), (61,)]

```

The difference between 55 and 3347 is the information used to choose
the row. The second construction needs **only the least candidate**.
It guarantees a tie even without computing the other end.

## 1. Which slopes repeat?

At cutoff $N$, let $E(N)=\sum_{d=2}^N\lfloor N/d\rfloor$. The two
[probability roots](probability-root.md) at a live odd row $j\ge3$
are the ceiling and floor of $\lfloor N/j\rfloor/2$, each divided
by $2E(N)$. An unequal pair determines $E(N)$ from the gap. This
determines $N$ since a new vertex always adds at least one edge.

A tie has $N=2jk+r$, $k\ge1$, $0\le r\lt j$ and root $k/(2E(N))$.
For several rows with equal scaled roots multiply the least common
multiple by two to obtain the period $M$. Use the smallest row as
width $h$. By [CCXXI](cutoff-recovery.md#a-bound-on-the-change-of-scale),
for any subset of the four original rows a collision must be of this
form. The reduction uses its finite small-cutoff check as well as a proof.

| Observations | $M$ | $h$ | Slopes to compare |
| --- | ---: | ---: | --- |
| 3 | 6 | 3 | $E(6k+r)/k$ |
| 5 and 9 | 90 | 5 | $E(90k+r)/k$ |
| 3, 5, 7 and 9 | 630 | 3 | $E(630k+r)/k$ |

The two remainders can be different. The following arguments work
for any fixed integers $M\ge2$ and $1\le h\le M$ in the slope
problem, whether or not they describe live rows. Write

```math
x=Mk+r,\quad y=Ml+s,\quad 0\le r,s\lt h,\quad
\frac{E(x)}k=\frac{E(y)}l=\frac pd,\qquad \gcd(p,d)=1.
```

Take $x\lt y$. Strict increase gives $k\lt l$. Both indices are
multiples of $d$. For $l-k=dt$ we have the exact local condition

```math
\sum_{x\lt u\le y}(\tau(u)-1)=pt,\qquad y-x=Mdt+s-r,
```

where $\tau$ counts divisors. Each new edge ends at a multiple of
its other endpoint. Given the left hit this condition is sufficient
as well. Also $E(x)+x$ counts ordered factor pairs through $x$.
Swapping factors leaves just $\lfloor\sqrt{x}\rfloor$ diagonal
pairs. Therefore at $k=da$ we can discard any proposed $x$ unless
$pa+x\equiv\lfloor\sqrt{x}\rfloor\pmod 2$.

```pycon
>>> grid_collisions(6, 3, 517)[Q(65, 2)]
((506, 517),)
>>> grid_collisions(30, 3, 13980, max_denominator=1)
{Fraction(261, 1): ((13951, 13980),)}

```

The first pair has indices 84 and 86, remainders 2 and 1, and
exactly 65 new edges. In the second the remainders are 1 and 0.
A search at just one remainder or just integer slopes loses witnesses.

## 2. A smaller search before measuring any edges locally

**Proposition.** Put $c=2\gamma-2$, where $\gamma$ is Euler's
constant. Suppose for all blocks with endpoint at most $X$ we have

```math
|E(Mk+r)-Mk(\log(Mk)+c)|\le A.
```

Then every repeated slope has denominator $d\le3A/M$.
If $Mk\gt3A$, also $M(l-k)\le3A$.

**Proof.** Divide by the respective block starts and subtract. The
common slope cancels. Using $\log(l/k)\ge1-k/l$ gives

```math
M(l-k)\le Ml\log(l/k)\le A(1+l/k).
```

If $Mk\le3A$, use $d\le k$. Otherwise rearrangement gives
$l/k\lt2$ and hence $Md\le M(l-k)\le3A$.

This gives a divisibility test at **one** endpoint. A repeat with
$Mk\gt3A$ requires $\gcd(k,E(x))\ge Mk/(3A)$. It also explains why
short fluctuations matter. With $F(z)=z(\log z+c)$ the main-term
increment between block starts exceeds $(l-k)F(Mk)/k$ by exactly
$Ml\log(l/k)$. A repeat needs the signed errors, including the
remainder shifts, to cancel that excess.

### Locating the indices without a table of edge counts

Divide the positive indices into intervals $K\le k\lt2K$ for powers
of two $K$. Write $B=MK$. For a proposed reduced slope $p/d$ let

```math
v=\frac{p}{Md}-\frac{E(B)}B,\qquad
\left|\log(k/K)-v\right|\le 2A/B.
```

The inequality follows by subtracting the approximation at $B$.
Use a local error bound through the top of this interval for this
step. The denominator cap still uses the global bound, so a partner
in a later interval cannot be lost. There is only one anchor edge
count per interval. Neither $\gamma$ nor a floating logarithm enters
the search.

1. Enumerate $d$ up to the cap and positive coprime $p$ with
   $-2A/B\le v\le1+2A/B$.
2. Clip $v$ to $[0,1]$ to get $u$. This can only improve its distance
   to $\log(k/K)$. The exponential has derivative below 3 there.
   Thus $|k-Ke^u|\le6A/M$.
3. Compute a lower Taylor sum through degree $b+1$, with $b$ the
   binary length of $K$. Using $i!\ge2^{i-1}$, the omitted tail
   times $K$ is at most $K/2^b\lt1$. Rounding down costs less than
   another unit. The integer radius $2+\lfloor6A/M\rfloor$ suffices.
4. Keep just multiples of $d$ in the resulting interval. For each
   one, test all allowed remainders against $p(k/d)$, using parity
   first. At most one can work. Group the hits **across** intervals.

For small $K$ up to the denominator cap the program enumerates the
blocks directly. This avoids proposing many slopes for the same index.

**Explicit input.** Write $E(n)=n(\log n+c)+\Delta(n)$ by subtracting
$n$ from the divisor summatory function. [Berkane, Bordellès and
Ramaré](../neighbors.md#arithmetic-of-repeated-readings) bound the
absolute error by $0.961\sqrt n$ from 1, $0.397\sqrt n$ from 5560,
and $0.764n^{1/3}\log n$ from 9995. For a uniform bound through $X$
the code uses the minimum of three integer upper bounds. The lower limits
of 75 and 100 cover the earlier ranges. With binary length $b_X$,
$0.764\log X\le0.54 b_X$ since $\log 2\lt0.7$.
Add $(h-1)(b_X+1)$ for the change in $F$ from the block start,
using $|F'(z)|\le1+\log X$ for $1\le z\le X$.
All the arithmetic in the routine is integral or rational.

### How many bad cutoffs can there be?

**Theorem.** For fixed $M,h$ and any $\varepsilon\gt0$ the number
of colliding unordered pairs through $X$ is

```math
O_{M,h,\varepsilon}\left(X^{131/208+\varepsilon}\right).
```

**Proof.** First take any error bound $A=O(X^\theta)$ with
$0\lt\theta\lt1$. On one dyadic interval beginning above the
denominator cap, the range of $v$ has bounded length. For each
$d=O(A)$ there are $O(d)$ numerators. The short interval for each
numerator contains $O(1+A/d)$ multiples of $d$. Hence the number
of candidate blocks, counting proposals with multiplicity, is
$O(A^2)$ per interval. The initial direct part costs $O(A)$ blocks.
For a fixed reduced slope all intervals together supply at most
$O((1+A/d)\log X)$ hits, including the direct part since its
indices must also be multiples of $d$. Multiply the number of
proposals at denominator $d$ by this partner bound and sum.

```math
O\left((\log X)^2\sum_{d\le3A/M}d(1+A/d)^2\right)
=O\left(A^2(\log X)^3\right).
```

Now use [Huxley's divisor bound](../neighbors.md#arithmetic-of-repeated-readings)
with $\theta=131/416+\eta$ for arbitrarily small positive $\eta$,
absorbing logarithms into the stated $\varepsilon$. The explicit
code instead uses the preceding numerical bounds. This counts
proposals and pairs. Computing one exact edge count by the
hyperbola method still takes order $\sqrt X$ divisions in the
worst case. No sublinear wall-clock bound follows for that code.

**Global ambiguity.** For a fixed odd row $j$, the scale bound of
CCXXI gives $l/k\le2$ as soon as $\lfloor\sqrt x\rfloor\ge2j$.
Thus a collision starting through $X$ ends by $2X+j$ apart from
finitely many fixed first endpoints. Each of those has a finite
inverse by [CCVI](tied-roots.md). Applying the theorem to this
enlarged range proves the opening claim.

**What the lattice detects.** For the indicator lattice of this row
on the finite range, a fiber of size $m\ge2$ contributes $m$ states
outside the unit stage, rank deficit $m-1$ against the full coordinate
lattice and $\log m$ to the log squared covolume. All three are at
most $2\binom m2$. Thus the first canonical stage already has rank
$|X_{\mathrm{states}}|-O(X^{131/208+\varepsilon})$. The log squared
covolume has the same sublinear upper bound. Even the mean number
of **other** candidates under a uniform cutoff is
$O(X^{-77/208+\varepsilon})$ by the
[unresolved-pair identity](observation-lattices.md#reading-unresolved-pairs-from-the-canonical-filtration).
These estimates leave the worst fiber open.

## 3. Short second rows

**Width rule.** If distinct cutoffs give identical pairs at a live
row $j$, both counts $\lfloor N/j\rfloor$ must be even. They must
increase strictly since $E$ does. Gaining at least two multiples of
$j$ requires a gap of at least $j+1$. Thus **every** live odd row at
least the diameter of a candidate set separates the whole set.
On a row-3 fiber the diameter is smaller than the minimum by
[CCXXI](cutoff-recovery.md#a-second-row-that-always-works).

**A guaranteed tie from one endpoint.** Put $s=\lfloor\sqrt x\rfloor$
for the least candidate $x$ after a row-3 tie. Below 1024 use
CCXXI. Otherwise take $h=\lfloor s/16\rfloor$ and let $j$ be the
largest odd integer at most $x/(2h)$. Then

```math
5s\le j\le18s,\qquad \lfloor y/j\rfloor=2h
```

for every candidate $y$. In fact, for block indices $k,l$ at 3 the
scale bound gives $(l-k)(s-2)\le4k$. Hence
$y-x\le4x/(s-2)+2\le5s$ using $x\le s^2+2s$ and $s\ge32$.
The inequalities $16h\le s$ and $36h\ge s+3$ give
$8s-1\le j\le18s$. Rounding to an odd row loses less than two
units, so $2hj\le x\lt2hj+4h$. Since $4h+5s\le j$, all candidates
have the same count. Their tied roots $h/(2E(y))$ are distinct.
[Lean](../lean/LatticeFiltration/ShortSeparators.lean) checks these
integer estimates. The earlier inverse still supplies the minimum.

### Even shorter ties for large cutoffs

**Written theorem.** For any $\varepsilon\gt0$, a live second row
with one positive even count throughout the row-3 fiber exists at
index $O_\varepsilon(x^{131/416+\varepsilon})$.

Here is an elementary way to find an even quotient once we know a
short interval contains all the candidates. Choose
$131/416\lt\alpha\lt1/3$ with $\alpha\lt131/416+\varepsilon$.
The diameter is $o(x^\alpha)$ by §2 with a smaller exponent, using
the scale bound to take the upper limit $2x+3$. Put $J=x^\alpha$.
On the odd integers from $J$ to $2J$ consider $f(j)=x/j$.
Use forward differences with step two.

```math
\Delta^2 f(j)=\frac{8x}{j(j+2)(j+4)},\qquad
\Delta^3 f(j)=\frac{-48x}{j(j+2)(j+4)(j+6)}.
```

The second differences decrease through a range of length tending
to infinity because $x/J^3$ grows. The step size tends to zero
because $x/J^4$ tends to zero. This holds even on the first half of
the interval. Choose a crossing of an even integer plus $0.01$ there.
For all sufficiently large $x$, **300 consecutive** second differences
starting at that crossing lie between this same even integer plus
$0.009$ and plus $0.011$. Indeed 301 times the maximum step tends to zero.

Modulo two the successive first differences therefore advance in
steps between $0.009$ and $0.011$. Within the first 250 steps they
must cross $0.25$ modulo two. For the next eight first differences,
starting just after that crossing, the residues lie in $[0.25,0.35]$.
Their sum is at least two. Consequently at one of these odd indices
(including the final endpoint), $f(j)$ lands in $[0,0.35]$ modulo two.
Since $(y-x)/j=o(1)$, the entire interval keeps that even floor.
It is positive since $j\le2J=o(x)$. This proves existence with no
effective starting threshold claimed. The exact `interval_rows`
search needs no asymptotic constant.

**Why this matters.** A tied row reads just one scalar. Requiring
a tie changes the small optima, yet it still allows a sub-square-root
upper bound. A [finite menu](observation-decisions.md#when-does-a-finite-menu-exist)
for unrestricted second pairs exists exactly when some odd modulus
is absent from the common divisors of colliding row-3 indices. This
equivalence is formalized. Existence itself remains open.

### What if a row costs its index?

The [tied-roots paper, Theorem 4](../paper/tied-roots/tied-roots.tex)
already bounds the number of **ambiguous states** for fixed row 3
by $O(\sqrt X\log^3 X)$ through $X$, summing its dyadic estimate.
It uses a short-interval mean square in addition to the pointwise
divisor bound. This gives a stronger estimate for the rank missing
from the unit stage and for log squared covolume than §2 alone.
It does not count all the pairs within a large fiber.

**Corollary.** Charge $j$ for row $j$, including its index, with
no charge for computation. A strategy correct on the whole domain,
evaluated at a uniform integer from 9 through $X$, has mean cost

```math
3+O_\varepsilon(X^{-77/416+\varepsilon}).
```

Ask row 3 and stop on a unique global inverse. Only the ambiguous
states pay for the extra row. Its cost is at most
$O_\eta(X^{131/416+\eta})$ by the tied construction. Multiply by
the ambiguous fraction and absorb the logarithms. Every successful
strategy has to make a first query costing at least 3. Thus this
one is asymptotically optimal for that price rule. Even charging
$j^\lambda$ gives vanishing extra mean cost for
$0\lt\lambda\lt208/131$. The cost of computing a complete inverse
can still dominate in practice.

## 4. Search record

**Exhaustive through 20,000,000,000.** The
[segmented replay](../research/cutoff_scan.cpp) recovers the following
controls and finds no repeated slope for 5 and 9. These are inclusive
limits on both endpoints. All five controls search from the first
block, with no restriction that the remainders agree.

| Rows | Limit | Repeated slopes and endpoints |
| --- | ---: | --- |
| 3, 5 | 463020 | 261 at 13951, 13980 and 366 at 462992, 463020 |
| 3, 9 | 174151 | 202 at 174097, 174151 |
| 5, 7 | 2197233 | 963 at 2197164, 2197233 |
| 7, 9 | 9509347 | 1918 at 9509225, 9509347 |
| 3, 7 | 502971799 | 806 at 502971673, 502971799 |
| 5, 9 | 20000000000 | none among 115767 retained endpoints |

The scan updates by $\tau(n)-1$, correcting squares once, and checks
every segment total with an independent hyperbola sum. It uses just
the [CCXXI filter](cutoff-recovery.md#further-witnesses-beyond-one-million),
rounded outward to the top of the segment. It keeps every endpoint
below 961. To check a pair straddling this threshold, the same
estimate $dM\le2(h+1)\sqrt x$ holds already at $x\ge196$ since
$h\le7$. Below 196 use $dM\le Mk\le x\lt196\lt2(h+1)\sqrt y$ for
$y\ge961$. The [tests](../tests/test_short_separators.py) use
constant-quotient intervals for the individual counts and direct
local divisor counts for the increments.

**Exhaustive within a denominator restriction through one trillion.**
For $M=90$, $h=5$, $X=10^{12}$ and $d\le7$, the rational construction
in §2 gives 36670 nonempty progressions. A second mode of the replay
tests these intervals. It finds 544 hits and no two with the same
slope. The hit count refers to retained proposals. A singleton
outside the intervals is irrelevant to the collision test.
This result uses the explicit divisor bounds, unlike the first scan.

**All four rows.** A repeat at period 630 gives one at period 90
with indices $7k,7l$ and the same remainders. Its slope is divided
by seven. Thus the first search covers **all** four-row collisions
through 20 billion. The second also excludes every **integer**
four-row slope through one trillion. It makes no claim to cover
all other slopes beyond the first limit.

**Exploration only.** An earlier search centered short intervals on
the estimate $\exp(p/(Md)-c)$, using rational Taylor approximations
and a radius of four integer fourth roots. It tried selected small
denominators up to 12 at period 90 and up to 3 at 630. It recovered
positive controls on other periods and found no counterexample for
either target. Such intervals need not contain the whole inverse.
No negative conclusion here depends on that heuristic.

### Replay

Install the Python project as in the [README](../README.md). The
optional large runs need a C++17 compiler. OpenMP only distributes
independent segments. The first run compares all retained ratios.
The second consumes integer windows generated by Python.

```bash
python -m lattice_filtration_equations.short_separators
python -m unittest discover -s tests -p test_short_separators.py -v
python -m doctest -v doc/short-separators.md
lake build
lake env leanchecker -v LatticeFiltration.ShortSeparators
g++ -std=c++17 -O3 -fopenmp research/cutoff_scan.cpp -o /tmp/cutoff-scan
OMP_NUM_THREADS=4 /tmp/cutoff-scan
python research/ratio_windows.py > /tmp/ratio-windows
OMP_NUM_THREADS=4 /tmp/cutoff-scan windows < /tmp/ratio-windows
```

## 5. What can we recover together?

- [One row for a whole fiber](observation-decisions.md) gives an
  exact test for small second rows, a four-point obstruction, optimal
  finite decision trees, and an example where extra precision loses a
  distinction after rounding.
- [Integer sums of proper records](record-torsion.md) gives a different
  obstruction. All pairs together identify the triple, yet the sum
  of integer tables on the pairs can have any prescribed finite abelian
  quotient. A computer-assisted reduction gives the first odd example
  at 24 records. Two examples even have the same individual histograms
  and abstract quotient but different canonical stages.
- [Missing directions in a translate argument](overlap-audit.md#4-what-the-arithmetic-adds)
  uses a projection to measure the unobserved part of a target. Earlier
  arithmetic hypotheses exclude the scaled inclusion from CCXXI.
  The conditional estimate is separate from all sieve counts.

[Open questions and next checks](continuation-prompt.md#short-separators-and-integer-targets)
