# CCXXIII — Which rows can still agree?

[Previous chapter](short-separators.md) · [Large fibers and tied rows](large-fibers.md) ·
[Python](../src/lattice_filtration_equations/primitive_slopes.py) ·
[Tests](../tests/test_primitive_slopes.py) · [Lean scope](../lean/README.md#ccxxiii--primitive-slopes) ·
[Sources](../neighbors.md#primitive-slopes-and-large-fibers)

Row 3 gives the same answer at 174097 and 174151. **Exactly which
other live odd rows could make that mistake?** Divide both cutoffs
by six, discard the remainders and take the gcd. It is nine.
The failing rows are precisely the odd divisors of $3\cdot9$ from
three up, namely **3, 9 and 27**.

This rule works for every ambiguous row-3 reading, even when the
second row is as large as the least candidate. It connects three
questions. A gcd gives every failed test on a pair. Intersecting
the failed sets describes a decision tree. On this particular
family, every recoverable integer target even splits as a sum of
functions of single readings.

## 1. The primitive direction of a collision

Use $E(n)=\sum_{d=2}^n\lfloor n/d\rfloor$. At live odd row $j\ge3$
the [ordered roots](probability-root.md) are the ceiling and floor of
$\lfloor n/j\rfloor/2$, each divided by $2E(n)$. An unequal pair
fixes the edge count by its gap and hence fixes the cutoff. On a
row-3 tie write $n=6k+r$ with $0\le r\le2$. The scalar is $k/(2E(n))$.

First allow any period $P\ge2$ and width $1\le w\le P$. Take
$x=Pk+r\lt y=Pl+s$ with positive indices and $0\le r,s\lt w$.
Suppose $E(x)/k=E(y)/l=p/d$ in lowest terms. Write

```math
g=\gcd(k,l),\qquad k=ga,\quad l=gc,\quad c=a+b.
```

Strict increase gives $b\ge1$. Since $\gcd(a,c)=1$, the same
primitive column $(a,c)$ generates the two edge counts. Equivalently
there is an integer $H$ such that

```math
E(x)=aH,\qquad
\sum_{x\lt n\le y}(\tau(n)-1)=bH,\qquad
d=g/\gcd(g,H).
```

Indeed the first two conditions give $E(y)=cH$ and slope $H/g$.
Conversely cancel $g$ and use coprimality. Each new edge at $n$
corresponds to a divisor greater than one. Swapping ordered factors
also gives the [square parity test](short-separators.md#1-which-slopes-repeat)

```math
bH+s-r+Pgb\equiv\lfloor\sqrt y\rfloor-\lfloor\sqrt x\rfloor\pmod2.
```

For example at 13951 and 13980, period six gives $g=5$, $a=465$,
$b=1$ and $H=261$. The indices differ by five. At 174097 and
174151 they differ by nine but $d=3$. The denominator alone need
not tell us the failing rows.

There is also a useful uniqueness test **before** computing $E(x)$.
For fixed $P,w$, let $F(u)=u(\log u+2\gamma-2)$ and let $A$ bound
$|E(Pk+r)-F(Pk)|$ through $X$. For a repeat with $Pk\gt3A$,
[CCXXII](short-separators.md#2-a-smaller-search-before-measuring-any-edges-locally)
gives $Pg\le P(l-k)\le3A$. Hence

```math
|H-Pg(\log(Pk)+2\gamma-2)|\le A/a\le 3A^2/(Pk).
```

For $Pk\asymp X$ and $A=O(X^\theta)$ with $\theta\lt1/3$
the right side tends to zero. Even allowing **all** $g$, two
different reduced slopes would differ by at least $P^2/(9A^2)$
but lie within $2A/k$ of one another. Thus one large block can
participate in at most one repeated slope across all its remainders.
This is the rational spacing argument of the [earlier paper, §8](../paper/tied-roots/tied-roots.tex).
It does not exclude several hits on that slope.

## 2. Every live second row

**Theorem.** Suppose $9\le x\lt y$ agree at row 3. Use the indices
above with $P=6,w=3$. For every odd $3\le j\le x$,

```math
P_j(x)=P_j(y)\quad\Longleftrightarrow\quad j\mid3g.
```

Here $P_j$ denotes the ordered pair. [CCXXII](observation-decisions.md#one-possible-nonsingleton-block)
required $2j\le\lfloor\sqrt x\rfloor$ for necessity.

**The arithmetic step.** We will verify $3(l-k)^2\le2l$ below.
Then $3g^2\le2l$, so $3g\le2c$. If row $j$ agrees, its counts
are even. Their halves must have the same ratio $a:c$ as the edge
counts. They are $at,ct$ with $t\ge1$ by liveness. Compare two
representations of the upper endpoint.

```math
y=2(3g)c+s=2(jt)c+v,\qquad 0\le s\le2,\qquad 0\le v\lt j.
```

Since $c\ge2$, taking $jt\gt3g$ would cost at least four units.
Taking $jt\lt3g$ gives $v\ge2c\ge3g\ge j$, impossible as well.
Hence $jt=3g$. Conversely a divisor gives both even counts directly,
since the two remainders are smaller than $j$. Their common root
is $3/j$ times the first reading.

**The gap bound.** For $x\ge5560$ write
$E(x)=F(6k)+e_x$. [Berkane, Bordellès and Ramaré, Theorem 1.1](../neighbors.md#arithmetic-of-repeated-readings)
and the mean value theorem give
$|e_x|\le0.397\sqrt x+2(1+\log x)\le0.7\sqrt x$.
The ratio of the logarithmic term to $\sqrt x$ decreases here.
Use the same estimate at $y$. By [CCXXI](cutoff-recovery.md#a-second-row-that-always-works)
$l/k\lt3/2$. Cancel the common slope to get

```math
6(l-k)\le 6l\log(l/k)=(l/k)e_x-e_y
\le1.75\sqrt y\lt2\sqrt{6l}.
```

Squaring proves the claim. For $x\lt5560$ the same ratio bound
puts $y\le8342$. The [unfiltered check](../tests/test_primitive_slopes.py)
of this prefix finds just $(38,42),(332,336),(506,517),(920,930)$
with $x$ in range. All four satisfy the quadratic bound.
[Lean](../lean/LatticeFiltration/PrimitiveSlopes.lean) checks the
implication from the quadratic bound, including the root arithmetic.
The explicit divisor estimate and prefix computation are separate.

### Fixed rows, menus and a tied obstruction

On any row-3 fiber $S$ starting at $x$, put
$B_j=\lbrace n\in S:j\mid3\lfloor n/6\rfloor\rbrace$.
Every state outside $B_j$ has its own answer. A tuple of live rows
has block $B_J$ for their least common multiple $J$. This is an
intersection rule even if $J\gt x$ and row $J$ cannot be queried.

- A specified menu separates every pair iff $|B_J|\le1$.
  One row in that menu separates the whole fiber iff some
  $|B_j|\le1$. For a guaranteed tie also require every $\lfloor n/j\rfloor$
  even. These tests are on the rows live throughout $S$.
- Suppose an odd $M\ge3$ never divides a colliding gcd.
  Use $J=M$ if $3\nmid M$ and $J=3M$ otherwise,
  so that $J/\gcd(J,3)=M$. It works from minimum $J$ onward.
  Below $J$, the [two-origin rule](cutoff-recovery.md#a-second-row-that-always-works)
  uses at most $x/2$. Thus **rows at most $3M$ suffice**, improving
  $96M$. Conversely an omitted modulus is necessary by the
  [finite-menu theorem](observation-decisions.md#when-does-a-finite-menu-exist).
- For $M=15,105$ the single rows are 45 and 315 respectively.
  Their joint tests with row 3 are equivalent on their live domains
  to rows $(3,5,9)$ and $(3,5,7,9)$ respectively. The corresponding
  widths at periods 90 and 630 are both three. Rows **5 and 9 alone**
  require width five. The distinction matters for remainders 3 and 4.
- For a **finite tied menu** let $L$ be the lcm of $j/\gcd(j,3)$
  for its rows $j\ge5$. If even one member $6k+r$ of an ambiguous
  fiber has $L\mid k+1$ and $r=1$ or $2$, every such row fails the
  tie requirement. Indeed the residue modulo $2j$ is $2j-6+r\ge j$.
  This is an obstruction on one shifted index, in addition to the
  common-divisor obstruction on two indices.

[One endpoint at a time](tied-endpoints.md) gives a converse for a weaker
question about a useful tie, with two shifted congruences.

The only fixed follow-ups live from cutoff 9 are 5, 7 and 9 apart
from reusing 3. Each fails with 3 somewhere. Existence of an omitted
modulus remains open.

## 3. A decision tree from the ranks

Consider any finite nonempty state set and deterministic tests each
having at most one nonsingleton answer. Name its block $B_i$, taking
the empty set for an injective test. On a common frame of state labels
use the category equation $S-(S-B_i)$ to form the only possible
continuing branch. All other answers identify their state at once.
Thus an optimal tree is an **ordered list with early stopping**.

For positive prices, discard tests that do not shrink the current
group $S$. Stop when the target is constant there, including on an
empty group. Otherwise minimize the price plus the continuation cost
on $S\cap B_i$. For the uniform mean multiply the continuation cost
by $|S\cap B_i|/|S|$. This follows by conditioning on the next answer.
In particular the optimum worst price equals the least total price
of a sufficient fixed subset. All tests are available from the start.

For each subset of tests, let $r$ be the rank of the indicator
lattice of the joint reading on the original $n$ states. Its continuing
block has size $n-r+1$ whenever $r\lt n$. At rank $n$ we are done.
For a target, stop exactly when adjoining that target leaves the rank
unchanged. Thus the **joint ranks**, with and without the target,
suffice for the optimization. Individual ranks cannot label the
remaining states. Compare [general decision trees](observation-decisions.md#decision-trees-with-uncertain-readings).

```pycon
>>> from lattice_filtration_equations.primitive_slopes import BlockMenu, least_row
>>> xs = (385922344802, 385922344831, 385922345292, 385922345604)
>>> menu = BlockMenu.sieve(xs, (5, 11))
>>> [sorted(t.sources) for t in menu.blocks.values()]
[[385922344802, 385922344831], [385922344831, 385922345292]]
>>> sorted(menu.remaining([5, 11]).sources)
[385922344831]
>>> menu.plan(costs={5: 5, 11: 11}), menu.plan(costs={5: 5, 11: 11}, objective="mean")
((Fraction(16, 1), (5, 11)), (Fraction(21, 2), (5, 11)))
>>> menu.plan(lambda x: x == xs[0])
(Fraction(1, 1), (11,))
>>> least_row(xs), least_row(xs, ties_only=True)
(7, 75)

```

**Why integer sums suffice here.** Any integer target recovered by
a nonempty collection is constant on the intersection. Assign that
constant to the first test everywhere, using zero if the intersection
is empty. Give each state outside the intersection its remaining
value on the first test that isolates it. That singleton indicator
belongs to that test's lattice. Thus the ordinary integer sum equals
the joint lattice, with no index loss. Compare
[general supports](record-torsion.md#two-minima-without-enumerating-supports).

```pycon
>>> pieces = menu.split(lambda x: xs.index(x)+1)
>>> [[t[x] for x in xs] for t in pieces.values()]
[[2, 2, 3, 4], [-1, 0, 0, 0]]

```

For a deterministic test, zero immediate reduction of conflicting
pairs on a group with two target values forces a constant reading.
Even two states with the same target must both match a state with
a different target. Such a test stays useless on every subgroup.
Other scores behave differently. On two fair bits, either coordinate
alone gives zero mutual information about XOR, and after reading one
the other determines it.

Even in this simple family, pairwise compatible proposed answers can
fail jointly. On $m\ge3$ states take $B_i$ to omit just state $i$.
The proposal that every test gives its block answer is impossible,
but every proper subcollection is realized.

```pycon
>>> m = 5
>>> example = BlockMenu(range(m), {i: set(range(m))-{i} for i in range(m)})
>>> [len(example.remaining(range(i)).sources) for i in range(m+1)]
[5, 4, 3, 2, 1, 0]

```

## 4. How much should a row cost?

For an ambiguous row-3 fiber of size $m$ and minimum $x$, the least
unrestricted odd separator is $O(m\log x)$. Let $B$ be one less
than that row and let $L$ be the lcm of all odd numbers through $B$.
Such a row exists by CCXXI. Every odd prime power through $B$
divides at least two of the $3k_i$ by §2, so

```math
L^2\mid\prod_i3k_i,\qquad
\frac{2^B}{B(B+1)}\le L.
```

For the second inequality each binomial coefficient of order $B$
divides the full lcm through $B$. In the factorial valuation formula,
each prime power through $B$ contributes at most one carry. Take the
largest coefficient and remove the power of two, at most $B$.
Since every $3k_i\lt x$ by the ratio bound, taking logs proves the
claim. For a two-point fiber the exact answer is the least odd
nondivisor of $3g$, hence even $O(\log(2g))$.

**Mean cost.** Charge $j^\lambda$ for row $j$. For any fixed
$\lambda\ge1$ a strategy correct on the entire domain, evaluated
uniformly from 9 through $X$, has mean

```math
3^\lambda+O_\varepsilon\left(X^{(1+\lambda)131/416-1+\varepsilon}\right).
```

Indeed ask row 3 and use the least unrestricted row if necessary.
On each dyadic range of minima, [the diameter estimate](large-fibers.md#two-counts-at-one-diameter)
gives $m\ll X^\theta/d$ for nonsingletons and $O(d)$ possible
numerators per denominator, for $131/416\lt\theta\lt1/3$. Thus
$\sum m^{1+\lambda}\ll X^{(1+\lambda)\theta}\sum_{d\ll X^\theta}d^{-\lambda}$
on that range. Take $\theta$ sufficiently close to $131/416$ and
absorb log factors. Even a **quadratic price** gives vanishing extra
mean cost. For linear price the exponent of the error is $-77/208$
up to arbitrarily small loss. This excludes computation. In particular
the cost of finding the complete inverse can exceed the price of
the observations.

[Tied queries](large-fibers.md#2-a-tied-row-from-the-actual-diameter)
have a separate effective guarantee of $O(D+x^{1/4})$ for diameter
$D$ and a mean cost estimate using a short-interval moment.

## 5. One short progression per slope

We want to search $E(Pk+r)/k=p/d$ **without knowing any hits**.
The [new windows](../src/lattice_filtration_equations/primitive_slopes.py)
cover both block starts $u=Pk$ from $10^4$ and both endpoints through
$X\le10^{12}$, for $w\le7$. The finite restrictions make the rounding
proof simple. The user of the routine chooses the denominator cap.

Set $C=2\gamma-2$, $e=E(u+r)-F(u)$ and
$Z=\exp(p/(Pd)-C)$. At a hit,

```math
Z=u\exp(e/u),\qquad |Z-u-e|\lt2.
```

Indeed $|e|\le0.4\sqrt{u+6}+6(1+\log(u+6))\le1.1\sqrt u$
by the same explicit bound as §2. Divide by $\sqrt u$ and check the
decreasing terms at $10^4$. Thus $|e|/u\le0.011$, and the exponential
remainder is bounded by $e^2\exp(0.011)/(2u)$. In particular
$9\lt\log Z\lt28$ and $8\lt p/(Pd)\lt28$.

Compute an integer $z$ within four units of $Z$ as below. Then
$u\le1.02z$. Use the [CCXXII integer error bound](short-separators.md#locating-the-indices-without-a-table-of-edge-counts)
$A$ at $\min(X,\lceil1.02z\rceil+w)$. Keep just the multiples
of $Pd$ within $A+6$ of $z$, clipped to the block range. One
progression covers all remainders and both ends, so we can drop it
if it contains fewer than two starts. Strict increase precludes
a repeat within a block.

### Exact rounding budget

The code scales by $S=10^{24}$ and rounds down. Here are bounds
including the errors in the constants.

1. For $\log2$ use $2\sum 1/(i3^i)$ for odd $i$ through 49.
   The geometric tail is smaller than $1/S$. The integer sum
   $L$ of the scaled floors therefore satisfies
   $L\le S\log2\le L+26$.
2. With $n=2^{20}$, the trapezoid rule gives
   $0\le\gamma-(H_n-\log n-1/(2n))\le1/(8n^2)$.
   In fact on each unit interval the error for $f(t)=1/t$ is the
   integral of $f''$ times half the product of distances to the
   endpoints, at most $1/8$ times the derivative increase. Sum
   from $n$ to infinity. Use $L+26$ for the log and $n$ rounded
   reciprocals. The resulting lower approximation to $C$ is in
   error by at most $1/(4n^2)+(2n+40\cdot26)/S$.
3. Divide the scaled exponent by $L$, obtaining an integer binary
   shift $h$ and residual $v$ after rescaling, with $0\le v\lt1$.
   At a hit $0\le h\le41$, so the error in $h\log2+v$ is below
   $10^{-12}$ including one division floor and $26h/S$.
   Since $Z\le1.02\cdot10^{12}$, this changes the center by less
   than two. In the Taylor recurrence through degree 24, each
   term loses at most one new scaled unit, so the sum loses at
   most $300/S$ plus tail $2/25!$. Even multiplied by $2^{41}$
   this is less than one. The final floor loses less than one more.

```pycon
>>> from lattice_filtration_equations.primitive_slopes import slope_windows
>>> from lattice_filtration_equations.tied_roots import edges
>>> indices = dict(slope_windows(30, 3, 13980, 1))[261]
>>> list(indices)
[463, 464, 465, 466]
>>> [n for k in indices for n in range(30*k, min(30*k+3, 13981))
...    if edges(n) == 261*k]
[13951, 13980]

```

### Search record

**Exhaustive under the stated denominator cap.** For $P=90,w=5$
the new progression search through $10^{12}$ finds **no repeated
slope of reduced denominator at most 14**. The C++ replay counts
$\tau(n)-1$ over each window, anchors by the hyperbola identity
and checks the other end independently. It retains 643 exact hits
in the proposed windows. This is not a census of singleton hits.

| Windows through one trillion | Progressions | Proposed indices |
| --- | ---: | ---: |
| CCXXII through denominator 7 | 36,670 | 35,648,205 |
| Same, clipped to block starts from 10,000 | 30,349 | 35,628,009 |
| New through denominator 7 | 24,441 | 5,281,903 |
| New through denominator 14 | 77,779 | 9,991,247 |

The counts sum progression lengths, before checking remainders.
They measure candidate work, not elapsed time. To handle a first
start below 10000 use row 5 and the [scale estimate](cutoff-recovery.md#a-bound-on-the-change-of-scale).
Since $x\ge90$, it gives $l/k\le11/5$. Then $y\le22500$,
covered by an unfiltered prefix check. Tests also recover the
[six control pairs on five other periods](short-separators.md#4-search-record)
and verify their masses by independent constant-quotient intervals.

For $P=630,w=3$ a reduced slope $p/d$ maps to $p/(7d)$ at period
90 with indices multiplied by seven. This excludes **all denominators
through two** at period 630, and through 14 when $7\mid p$.
The earlier unrestricted scan through 20 billion still applies.
Neither result answers global injectivity or the finite-menu question.

```bash
python -m lattice_filtration_equations.primitive_slopes
python -m doctest doc/primitive-slopes.md doc/large-fibers.md
python -m unittest discover -s tests -p test_primitive_slopes.py -v
lake build LatticeFiltration.PrimitiveSlopes
g++ -std=c++17 -O3 -fopenmp research/cutoff_scan.cpp -o /tmp/cutoff-scan
python research/primitive_windows.py > /tmp/primitive-windows
OMP_NUM_THREADS=4 /tmp/cutoff-scan windows < /tmp/primitive-windows
```

## Other consequences of overlap

- [Large fibers](large-fibers.md) bound the sum of the $3/2$ powers
  of list sizes. A uniform bound on one list remains open.
- [Integer sums on general supports](record-torsion.md#two-minima-without-enumerating-supports)
  give direct proofs of the minima 16 and 24. The 28-record minimum
  for two factors includes a finite exclusion. On just 21 records
  equal histograms and equal finite quotients can hide different flags.
- [Random subspaces](overlap-audit.md#6-a-finite-budget-for-random-subspaces)
  generalize the expected number of uncovered pairs. The application
  to arithmetic translates is conditional and independent of all
  cutoff experiments.

[Open questions](continuation-prompt.md#primitive-slopes-and-what-a-row-can-miss)
