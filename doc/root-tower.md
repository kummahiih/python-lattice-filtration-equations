# CXCV — Which sieve probability roots enter the lattice first?

[Previous chapter](probability-root.md) · [certXiv:2612.00136v2](https://certxiv.org/abs/certxiv:2612.00136v2) · [Zenodo v2](https://doi.org/10.5281/zenodo.25516844) · [PDF](../paper/root-tower/root-tower.pdf) · [Proof guide](../paper/root-tower/README.md) · [Example module](../src/lattice_filtration_equations/root_tower.py) · [Tests](../tests/test_root_tower.py)

How can two probabilities tell us when a binary counter resets?
The square roots recover the last digit of a count. Halve the graph
size and the same experiment recovers the next digit. Every time the
count increases by one, the digits that change tell us which powers
of two divide the new count.

We will see a Mersenne number twice, as the reading just before a
reset and as the size of the drop. The lattice records the drop even
when that number is composite. We will also see why a single extra
digit can split a two-dimensional block, and exactly when it leaves
the test for that block unchanged.

For a first example use graph sizes strictly between 24 and 48 and
take $T=8$, so every odd row from 3 onward is eligible. The quarter-size
signal enters the canonical filtration first. The half-size signal
follows. The original signal and the fractional-part jump enter
together. The filtration is the sequence of blocks selected by the
geometry of the integer combinations. We will calculate this sequence
from just four counts.

```bash
python -m lattice_filtration_equations.root_tower
```

## 1. Read the same row at three sizes

Take an odd arrival $n\ge3$. At size $N\ge n$ keep the hub origin 1
and the larger multiples of $n$. In the first prime-sieve step the hub
and odd multiples survive. The even multiples are deleted. Other proper
divisors are excluded. Write $R,D$ for the two counts and $L_N$ for
the degree sum of the original undirected divisibility graph.

Two independent stationary walkers each take one step. Every oriented
edge has probability $1/L_N$. The unconditional probabilities that both
arrive at this row on eligible retained or deleted edges are
$q_{RR}=(R/L_N)^2$ and $q_{DD}=(D/L_N)^2$. The difference of their
square roots in edge units is

```math
b(N/n)=L_N(\sqrt{q_{RR}}-\sqrt{q_{DD}})
=R-D=\lfloor N/n\rfloor\bmod 2.
```

Read zero before the row exists. [CXCIV](probability-root.md) recovers
this bit from the entry stages of two marked axes. Here we use the same
reader at sizes $\lfloor N/2^j\rfloor$. For a concrete change take
arrival 3 as the graph grows from 35 to 36.

```pycon
>>> from lattice_filtration_equations.probability_root import root_filter, ranks
>>> def readings(N):
...     return tuple(root_filter(N >> j, [3]).bit(3) for j in range(3))
>>> readings(35), readings(36)
((1, 1, 0), (0, 0, 1))

```

The three jumps are $(-1,-1,1)$. The cofactor $36/3=12$ is divisible
by four but not by eight. Its two trailing zero bits tell us which
lower bits were reset when 11 became 12.

### Discover the row length from two walkers

Can the walker observations themselves tell us when the row has
Mersenne length? Fix the destination at 5 and start at graph size
35. The eligible steps come from $1,10,15,20,25,30,35$. The four
retained origins are $1,15,25,35$. The other three are deleted.

The walkers are distinguishable. Each of the four retained steps
can be paired with any of the four, including itself. This gives
16 ordered pairs. The deleted steps give nine. There are 192 directed
steps in the graph, so the two probabilities are $16/192^2$ and
$9/192^2$. Taking the square roots and multiplying their difference
by 192 gives $4-3=1$.

Halve the graph size, round down and repeat at the same destination.
Each graph has its own degree sum $L_N$. In the table $RR$ and $DD$
count ordered pairs of steps, and the reading is
$\sqrt{RR}-\sqrt{DD}$ in edge units.

| Graph size | Row length | Retained | Deleted | $RR$ | $DD$ | Reading |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 35 | 7 | 4 | 3 | 16 | 9 | 1 |
| 17 | 3 | 2 | 1 | 4 | 1 | 1 |
| 8 | 1 | 1 | 0 | 1 | 0 | 1 |
| 4 | 0 | 0 | 0 | 0 | 0 | 0 |

Here is the forward calculation directly from the directed edges.
The two pair counts are perfect squares, so integer square roots
give the exact reading.

```pycon
>>> from itertools import product
>>> from math import isqrt
>>> def walker_row(N, n):
...     vertices = range(1, N+1)
...     edges = [(u, v) for u, v in product(vertices, repeat=2)
...              if u != v and (u % v == 0 or v % u == 0)]
...     origins = [u for u, v in edges if v == n and (u == 1 or u > n)]
...     pairs = list(product(origins, repeat=2))
...     rr = sum(u % 2 == v % 2 == 1 for u, v in pairs)
...     dd = sum(u % 2 == v % 2 == 0 for u, v in pairs)
...     return len(edges), origins, rr, dd, isqrt(rr) - isqrt(dd)
>>> walker_row(35, 5)
(192, [1, 10, 15, 20, 25, 30, 35], 16, 9, 1)
>>> for size in (35, 17, 8, 4):
...     _, row, rr, dd, reading = walker_row(size, 5)
...     print(size, len(row), isqrt(rr), isqrt(dd), rr, dd, reading)
35 7 4 3 16 9 1
17 3 2 1 4 1 1
8 1 1 0 1 0 1
4 0 0 0 0 0 0
>>> def observe(N, n):
...     digits = []
...     while N >= n:
...         digits.append(walker_row(N, n)[-1])
...         N //= 2
...     return digits
>>> observe(35, 5), observe(75, 5)
([1, 1, 1], [1, 1, 1, 1])

```

**Read the process backwards.** Write $m_j$ for the row length
after $j$ halvings and $b_j$ for the reading there. Halving the
graph halves the row length, rounded down. The reading supplies
the discarded remainder, so

```math
m_j=2m_{j+1}+b_j.
```

When the row disappears, its length is zero. Start there and
work backwards through the three ones. The lengths run
$0\to1\to3\to7$. Each step doubles the previous length and
adds one. After $d$ ones the length is $2^d-1$. Conversely, starting
from $2^d-1$, each halving gives the next shorter string of ones
until the row disappears. This proves the equivalence in both
directions.

```pycon
>>> def recover(digits):
...     length = 0
...     for b in reversed(digits):
...         length = 2*length + b
...     return length
>>> [recover(observe(N, 5)) for N in (35, 75, 115)]
[7, 15, 23]
>>> observe(115, 5)
[1, 1, 1, 0, 1]

```

**The stopping condition matters.** Seven is prime and fifteen
is composite. Both give three initial ones. At size 75, after three
halvings the size is still 9 and row 5 is present. Even a zero
reading can come from a nonempty row, as the length 23 example
shows. Stopping after $d$ ones tells us only that the original
length is congruent to $2^d-1$ modulo $2^d$. Observing that the row
has disappeared at that point fixes the length exactly.

In [Walker.lean](../lean/LatticeFiltration/Sieve/Walker.lean), `all_ones_iff` gives the
fixed-prefix result and `walker_iff_mersenne` includes the stopping
condition.

### Why a Mersenne number appears

Think of the lowest $d$ digits as a counter with $P=2^d$ readings.
Its reading after step $k$ is $k$ modulo $P$. The largest reading
is $P-1$, a [Mersenne number](https://mathworld.wolfram.com/MersenneNumber.html).
Its binary expansion has $d$ ones. When all the digits drop to zero,
their combined change is $-(P-1)$. At every other step their combined
change is 1, even when several individual bits flip.

Use $J_j$ for the change in digit $j$, starting at the units digit.
The signed sum with the binary place values is

```math
S_d(k)=\sum_{j=0}^{d-1}2^jJ_j(k)
=(k\bmod P)-((k-1)\bmod P)
=1-P\mathbf{1}_{P\mid k}.
```

```pycon
>>> def jumps(k, d):
...     def digit(m, j):
...         return (m >> j) % 2
...     return tuple(digit(k, j) - digit(k-1, j) for j in range(d))
>>> def change(k, d):
...     return sum((1 << j)*v for j, v in enumerate(jumps(k, d)))
>>> [change(k, 3) for k in range(1, 9)]
[1, 1, 1, 1, 1, 1, 1, -7]
>>> [(k, jumps(k, 3), change(k, 4)) for k in (8, 16)]
[(8, (-1, -1, -1), 1), (16, (-1, -1, -1), -15)]

```

Both $7\to8$ and $15\to16$ give the three-bit reset `111` to `000`.
The fourth bit separates them. At 8 it turns on, contributing $+8$
to the previous $-7$. At 16 it turns off, contributing $-8$.
Seven is a [Mersenne prime](https://mathworld.wolfram.com/MersennePrime.html)
and $15=3\cdot5$ is composite. The reset rule asks only about the
low digits of the predecessor.

### Which polynomial row lengths give a complete run?

Try two rows of lengths 7 and 47. Both are prime. Both give three
initial ones. After three halvings the first row disappears and the
second still has length 5. We can see that difference on a single
axis of the lattice.

Write $\mathcal L_d$ for the integer combinations of the digit
jumps and the constant signal over a full period of $2^d$ steps,
with $d\ge1$. Class $i\lt d$ consists of steps divisible by $2^i$
but not by $2^{i+1}$. Class $d$ is the full reset. Each signal
has a single value $z_i$ on each class. [Section 2](#2-count-events-before-taking-inner-products)
derives the membership test

```math
\sum_{i=0}^{d-1}2^{d-1-i}z_i+z_d\equiv0\pmod{2^d}.
```

Let $e_d$ be the unit vector on the last axis. The positive points
of $\mathcal L_d$ on that axis are $2^d e_d,2\cdot2^d e_d,\ldots$.
For a row of length $m$, the first $d$ readings are ones exactly
when $(m+1)e_d$ belongs to this lattice. Given those ones, the row
disappears at that step exactly when this is the **first positive
point**. At depth three, 8 is the first positive multiple of 8
and 48 is the sixth.

#### Choose the coefficients at depth one

Fix an odd arrival $n\ge3$. At graph size $N=nF(t)$ the row has
length $m=F(t)$. The same length persists at $N=nF(t)+s$ for
$0\le s\lt n$. Choose nonnegative integers $a,b,t$, a positive
integer $c$ and an integer $r\ge2$. Use the family

```math
F(t)=at^r+bt+c.
```

The first reading is one for **every** input exactly when $c$ is
odd and $(a,b)\in\mathcal L_1$, meaning $2\mid a+b$. Test $t=0$
and $t=1$ to see why both conditions are necessary. They suffice
because $t^r\equiv t\pmod2$. The lattice tests the coefficients.
We choose the powers. Take $c$ odd and use the smallest positive
pair $a=b=1$. The first nonlinear degree gives $Q_c(t)=t^2+t+c$.
At $t=2$, $Q_1(2)=7$ and $Q_{41}(2)=47$.

Count the retained and deleted origins at each size directly.
Their counts are the integer square roots of the ordered pair
counts. This avoids listing the edges even for large inputs.

```pycon
>>> def row_digits(m, n=5):
...     size = n*m
...     while size >= n:
...         length = size // n
...         retained, deleted = (length + 1) // 2, length // 2
...         yield retained - deleted
...         size //= 2
>>> def quadratic(t, c=1):
...     return t*t + t + c
>>> [list(row_digits(quadratic(2, c))) for c in (1, 41)]
[[1, 1, 1], [1, 1, 1, 1, 0, 1]]

```

#### Extend the prefix one bit at a time

For the quadratic, put $g(t)=Q_c(t)+1$. Both residues modulo 2
solve $g(t)\equiv0\pmod2$. Each solution modulo $2^d$ has two
possible lifts, $t$ and $t+2^d$. Their values differ by

```math
g(t+2^d)-g(t)=2^d(2t+1)+2^{2d}\equiv2^d\pmod{2^{d+1}}.
```

Exactly one lift works, and it keeps the same parity. Thus at
every depth there is one even and one odd input class giving that
many initial ones. This is [Hensel lifting for a simple root](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=1).
The input can change as we extend the prefix.

```pycon
>>> def prefix_classes(c, depth):
...     roots = (0, 1)
...     for d in range(1, depth):
...         step = 2**d
...         roots = tuple(t for x in roots for t in (x, x + step)
...                       if (quadratic(t, c) + 1) % (2*step) == 0)
...     return sorted(roots)
>>> [(prefix_classes(1, d), prefix_classes(41, d)) for d in (3, 4, 5)]
[([2, 5], [2, 5]), ([5, 10], [2, 13]), ([5, 26], [13, 18])]

```

#### Which prefixes end exactly on time?

For $c=1$, completing the square gives

```math
Q_1(t)=2^d-1\quad\Longleftrightarrow\quad (2t+1)^2+7=2^{d+2}.
```

In his [proof of the Ramanujan–Nagell theorem](https://doi.org/10.1007/BF02592006),
Nagell determines all positive solutions.
[Mordell, p. 455, equations (1)–(2)](https://doi.org/10.1007/BF02591625)
lists the pairs $(2t+1,d+2)$ as $(1,3),(3,4),(5,5),(11,7),(181,15)$.
So the only inputs are $0,1,2,5,90$. Check the readings at each
one, recording the input, depth and row length.

```pycon
>>> def complete_runs(polynomial, inputs):
...     for t in inputs:
...         m = polynomial(t)
...         digits = list(row_digits(m))
...         if digits and all(digits):
...             yield t, len(digits), m
>>> list(complete_runs(quadratic, (0, 1, 2, 5, 90)))
[(0, 1, 1), (1, 2, 3), (2, 3, 7), (5, 5, 31), (90, 13, 8191)]
>>> from math import isqrt
>>> all(p % k for p in (3, 7, 31, 8191) for k in range(2, isqrt(p) + 1))
True

```

Trial division confirms that all four lengths above 1 are prime.
[Nesterenko and Shorey, §1](https://matwbn.icm.edu.pl/ksiazki/aa/aa83/aa8345.pdf#page=1)
derive 31 and 8191 as numbers written with all ones in base 2 and
with three ones in a different base $t\gt1$. Their conditions
exclude $t=1$ and $t=2$. [Banwait](https://arxiv.org/abs/2604.09808)
previously formalized the Ramanujan–Nagell theorem in Lean.
The paper gives an elementary proof following Theorem 1c.

[Euler’s quadratic](https://www.math.uni-bielefeld.de/~sieben/Rechnen/Bernoulli.pdf#page=69)
$Q_{41}$ gives primes for $t=0,\ldots,39$ after shifting Euler’s
input by one. Yet **no input gives a complete run**. That would
require $x^2+167=2^k$ with $x=2t+1$ and $k=d+2$. Modulo 7,
$x^2\equiv2^k+1$. Of the possibilities $2,3,5$ only 2 is a
square modulo 7, so $3\mid k$. Then $2^k\equiv\pm1\pmod9$.
Subtracting $167\equiv5\pmod9$ leaves 3 or 5, neither a square
modulo 9. So at any chosen depth either parity can give the
requested initial ones, yet the row must still be present.

#### What changes in degree three?

Keep $a=b=c=1$ and raise $r$ to 3. For $C(t)=t^3+t+1$ a
complete run requires

```math
C(t)+1=(t+1)(t^2-t+2)=2^d.
```

Both positive factors must be powers of two. If $t+1\ge8$, then
$t\equiv7\pmod8$, so the second factor is 4 modulo 8 and exceeds
4. No power of two does that. The remaining possibilities
$t+1=1,2,4$ all work.

```pycon
>>> def cubic(t):
...     return t**3 + t + 1
>>> list(complete_runs(cubic, (0, 1, 3)))
[(0, 1, 1), (1, 2, 3), (3, 5, 31)]

```

Adding the missing square term gives the geometric sum
$1+t+t^2+t^3=(t+1)(t^2+1)$. Both factors exceed 1 for $t\ge1$.
At $t=2$ this gives 15, a composite length with four ones and a
complete run. The prime length 47 fails the stopping test. Neither
property implies the other.

#### Where Lean checks the argument

[Lines.lean](../lean/LatticeFiltration/Sieve/Lines.lean) proves the coefficient and axis tests.
[Polynomial.lean](../lean/LatticeFiltration/Sieve/Polynomial.lean) checks the lifting rule
and rules out Euler’s quadratic modulo 63. For the three-term sum,
[Repunit.lean](../lean/LatticeFiltration/Sieve/Repunit.lean) proves the list and the four
primality claims using [Nagell.lean](../lean/LatticeFiltration/Sieve/Nagell.lean). That proof
combines [descent on integer pairs](../lean/LatticeFiltration/Sieve/Descent.lean) with
[lifting modulo powers of seven](../lean/LatticeFiltration/Sieve/Seven.lean).
[Cubic.lean](../lean/LatticeFiltration/Sieve/Cubic.lean) proves the cubic classification.

## 2. Count events before taking inner products

Use every pair $(n,k)$ with $n$ odd, $n\ge3$, $nT\ge X$ and
$X\lt kn\lt2X$. The endpoints are excluded. Changes at the same
size in two rows have separate coordinates. Write $J_j$ for the jump
of $b(x/(2^j n))$ and $F$ for the jump of the fractional part of $x/n$.
The latter is measured from the left limit, so it always equals $-1$.
We omit the drift between events.

Group the events by $i=\min(v_2(k),d)$, where $v_2(k)$ counts the
factors of two in $k$. With $X=24$, $T=8$ and depth $d=3$ we get

| Class | Example cofactor | Events | $J_0$ | $J_1$ | $J_2$ | $F$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Odd | 1 | 25 | 1 | 0 | 0 | −1 |
| Twice odd | 2 | 10 | −1 | 1 | 0 | −1 |
| Four times odd | 4 | 4 | −1 | −1 | 1 | −1 |
| Multiple of eight | 8 | 1 | −1 | −1 | −1 | −1 |

```pycon
>>> from fractions import Fraction
>>> from lattice_filtration_equations.root_tower import root_tower
>>> t = root_tower(24, 8, 3)
>>> t.weights
(25, 10, 4, 1)
>>> t.inclusion.is_isometric_embedding, t.inclusion.is_isometric_isomorphism
(True, False)
>>> t.inclusion.source.det_squared / t.inclusion.target.det_squared
Fraction(64, 1)

```

The class indicators generate the saturation. A class-value vector $z$
has squared norm $25z_0^2+10z_1^2+4z_2^2+z_3^2$. The four measured
columns generate exactly those integer vectors satisfying

```math
4z_0+2z_1+z_2+z_3\equiv0\pmod 8.
```

For instance the final indicator costs only 1 in the saturation.
In the measured lattice a pure final indicator must be multiplied
by eight, so its least nonzero squared length is 64. The contrast
$J_2=(0,0,1,-1)$ costs just 5.

**Why a single congruence?** The last two values $a,b$ have even sum.
Replace them by $z=(a+b)/2$ and divide the congruence by two. This
gives the preceding depth. To undo the step, duplicate $z$ and add
$(a-z)(1,-1)$ on the final two coordinates. Starting with an arbitrary
integer constant proves sufficiency as well as necessity. At depth $d$
the quotient is cyclic of order $2^d$ whenever every class occurs.

### Read the congruence as an average

Take one complete period with cofactors 1 through 8. The class labels
are 0, 1, 0, 2, 0, 1, 0, 3. Count them.

```pycon
>>> classes = [jumps(k, 3).count(-1) for k in range(1, 9)]
>>> classes
[0, 1, 0, 2, 0, 1, 0, 3]
>>> tuple(classes.count(i) for i in range(4))
(4, 2, 1, 1)

```

These four counts are exactly the coefficients of the congruence.
For integer class values, membership means that the **average over a
complete period is an integer**. Each digit returns to its starting
value, so its jumps sum to zero. The fractional-part jump contributes
$-1$ each time. The compression argument above proves the converse.

At depth $d$, there are $2^{d-1-i}$ occurrences of class $i\lt d$ and
one full reset in a complete period. The last indicator has mean
$1/2^d$. Its multiples give every possible fractional part of a mean.
The quotient of the saturation by the measured lattice is therefore
the cyclic group of order $2^d$. Its only prime divisor is 2. The
$2^d-1$ nonzero elements do not form a subgroup, since they omit zero.

Keep the two lists of counts separate. The period counts $(4,2,1,1)$
tell us which vectors are allowed. The observed counts $(25,10,4,1)$
tell us how long those vectors are.

## 3. What remains after the first direction?

The canonical filtration orders semistable quotient lattices by
increasing covolume per dimension, using the geometric mean. A quotient
uses orthogonal projection. It is tempting to replace the last
weights 4 and 1 by their sum. That would give the squared norm of the
unchanged lift, before projection.

Instead hold $(a+b)/2=z$ fixed and minimize $4a^2+b^2$ over real
lifts. At $z=1$ the minimum occurs at $(2/5,8/5)$ and equals $16/5$.
The coordinate $z$ is still an integer on the quotient. Only the
orthogonal representative is allowed to be real.

```math
r_d=w_d,\qquad
r_j=\frac{4w_jr_{j+1}}{w_j+r_{j+1}}\quad(1\le j\lt d).
```

Here $w_j$ counts events in class $j$. For our data, $J_1$ now
costs $10+16/5=66/5$. After it enters, the last two weights
are 25 and $320/33$. Allowed pairs have the same parity.

```pycon
>>> t.effective
(Fraction(320, 33), Fraction(16, 5), Fraction(1, 1))
>>> t.ratio, ranks(t.stages), ranks(t.saturated_stages)
(Fraction(165, 64), (0, 1, 2, 4), (0, 1, 2, 3, 4))
>>> [s.quotient_det_squared for s in t.stages[1:]]
[Fraction(5, 1), Fraction(66, 5), Fraction(32000, 33)]

```

The last number is a squared **area**. Taking its square root puts it
on the same scale as the preceding squared lengths. Multiplying the
three numbers gives $64000=8^2\cdot25\cdot10\cdot4\cdot1$.

## 4. A rule for every depth

The following rule assumes that every class occurs. The module rejects
an empty final class. In that case the surviving jump columns already
span the saturated class lattice, as the paper explains.

Start at $p=d$. Put $u=w_{p-1}$, $v=r_p$, $H=4^p v$ and $D=u+v$.
The last two coordinates with zero prefix satisfy
$a+b\equiv0\pmod{2^p}$. Their least nonzero squared length is
$\min(D,H)$ and their squared area is $uH$.

1. If $D^2\lt uH$, take $J_{p-1}$, project as above and repeat at $p-1$.
2. If $H\lt u$, take the pure tail, then the remaining coordinate lines from right to left.
3. Otherwise take the whole pair, then the earlier coordinate lines from right to left.

Merge equal slopes. Why do the other coordinates wait? In every window,
$w_i$ is at least the sum of all later weights. At scale $y=X/2^i$,
any eligible odd row $n\lt y$ can have at most one excess even
cofactor. Match it to $n+2\lfloor y/2\rfloor$, an eligible odd row
strictly between $y$ and $2y$ with just one odd cofactor. This injection
is the counting step behind the [full proof](../paper/root-tower/root-tower.pdf).

**When does the original pair survive?** Exactly when $w_0/r_1\le4$.
The paper proves this for all full-rank windows with $T\ge2^d$.
Smaller cutoffs can give a different answer even when no class is empty.

```pycon
>>> for X, m in ((23, 11), (63, 31), (71, 35)):
...     t = root_tower(X, Fraction(X, m), 2)
...     print(t.weights, t.stop, t.exit_kind, ranks(t.stages))
(14, 5, 1) 1 axis (0, 1, 2, 3)
(37, 15, 1) 2 pair (0, 2, 3)
(42, 17, 1) 2 axis (0, 1, 2, 3)

```

The first and last rank sequences coincide. The first direction in
the first example is $J_1$. In the last example it is
$-F-J_0-2J_1=(0,0,4)$ in class coordinates. Its squared length is 16,
below the contrast cost of 18. Ranks alone hide this change.

## 5. Does one more digit change the final pair?

Fix $X$ and $T$. Observe exactly the same events at depths $d$ and
$d+1$, assuming all classes occur at both depths. Only the last class
splits. Write $a$ for the number of its cofactors divisible by $2^d$
but not $2^{d+1}$, and $b$ for those divisible by $2^{d+1}$.

Consider $X=25$ and $T=9$. Among the 41 events, the only multiples
of eight occur at size 40 in row 5 and size 48 in row 3. Their
cofactors are 8 and 16. The fourth digit divides the two events evenly.

```pycon
>>> for depth in range(1, 5):
...     u = root_tower(25, 9, depth)
...     print(depth, u.weights, u.ratio, ranks(u.stages))
1 (25, 16) 25/16 (0, 2)
2 (25, 10, 6) 5/3 (0, 1, 3)
3 (25, 10, 4, 2) 115/64 (0, 1, 2, 4)
4 (25, 10, 4, 1, 1) 115/64 (0, 1, 2, 3, 5)

```

The index doubles from 8 to 16. A new direction enters first, but the
ratio for the original pair stays at $115/64$. The reason is that
compressing two weights of 1 gives back their sum of 2.

There is an exact rule. Write $R(d)=w_0/r_1$ at depth $d$. Taking
reciprocals in the projection formula gives
$1/r_j=(1/w_j+1/r_{j+1})/4$. The new split replaces $1/(a+b)$
by $(1/a+1/b)/4$. Each of the $d-1$ preceding steps divides the
difference by four. Thus

```math
R(d+1)-R(d)=\frac{w_0(a-b)^2}{4^d ab(a+b)}.
```

The ratio can only increase or stay fixed. It stays fixed exactly
when $a=b$. Once the ratio exceeds 4, reading more bits cannot bring
the original pair back as the last block while the window stays fixed
and all classes occur.

For an unequal split, use $X=23$ with smallest row 11. The six even
events split into five and one. The additional bit takes the ratio
across the boundary.

```pycon
>>> old, new = (root_tower(23, Fraction(23, 11), d) for d in (1, 2))
>>> old.weights, new.weights, old.ratio, new.ratio
((14, 6), (14, 5, 1), Fraction(7, 3), Fraction(21, 5))
>>> new.ratio - old.ratio == Fraction(14*(5-1)**2, 4*5*1*6)
True

```

## 6. How close to the last class can we go?

Put $M=2^{d-1}$. A cofactor divisible by $2^d$ can occur only
when $T\gt M$. Let $d$ increase with $T=M+c\log M$ for fixed $c\gt0$,
and suppose $X\log M/M^2$ tends to infinity. The original pair
survives eventually for $c\gt1/6$ and fails eventually for $c\lt1/6$.
The reason is that the ratio approaches
$1+1/(2c)$. The contribution from the rare full resets is $1/(2c)$.
Equating the limit to 4 gives $c=1/6$. At equality the integer
endpoints can decide the outcome. The
[paper](../paper/root-tower/root-tower.pdf) derives the constant and
exhibits both possibilities at equality.

The jump columns are classical normalized Ramanujan sums. The question
here is how their **integer span**, with multiplicities from the sieve,
changes with the window. No inference about zeta zeros is needed.

## 7. Why five to one changes the answer

Imagine keeping every even event but hiding which even class it
belongs to. The ratio of odd to even counts is then all we see.
Revealing the classes adds a second piece of information. How far
do their proportions depart from a complete binary cycle?

Assume every class occurs. Among the $E=w_1+\cdots+w_d$ even
events, the observed proportions are $q_i=w_i/E$. In a full
cycle the corresponding proportions are $p_i=2^{-i}$ for
$1\le i\lt d$ and $p_d=2^{1-d}$. The final class includes every
higher power of two. Expanding the reciprocal recursion in Section 5
gives $R(d)=w_0\sum_{i=1}^d p_i^2/w_i$. Since both sets of
proportions sum to one, we can rewrite this as

```math
R(d)=\frac{w_0}{E}\left(1+\chi^2(p\Vert q)\right),
\qquad \chi^2(p\Vert q)=\sum_{i=1}^d\frac{(p_i-q_i)^2}{q_i}.
```

This is Pearson's divergence with the **observed** proportion in
the denominator. A scarce class can therefore have a large effect.
The loss of information when classes are merged is studied by
[Sason](https://doi.org/10.3390/e21101022).

In the window with 14 odd and six even events, a complete cycle
predicts an even split within the six. We see five and one.

```pycon
>>> from fractions import Fraction
>>> cycle = (Fraction(1, 2), Fraction(1, 2))
>>> observed = (Fraction(5, 6), Fraction(1, 6))
>>> chi2 = sum((p-q)**2/q for p, q in zip(cycle, observed))
>>> before = Fraction(14, 6)
>>> before, chi2, before * (1 + chi2)
(Fraction(7, 3), Fraction(4, 5), Fraction(21, 5))

```

The imbalance alone pushes the ratio past 4 and splits the final pair.

## 8. Prepare a walker row by measuring one flag

Return to one walker. At graph size 35, condition on arrival at 5
along an eligible edge. The possible origins are
$1,10,15,20,25,30,35$. Every edge had equal probability, so each
origin now has probability $1/7$. Label the hub by 1 and each larger
multiple $hn$ by $h$. The labels are precisely the three-bit words
except `000`.

More generally let $P=2^d$ and choose a row with
$m=\lfloor N/n\rfloor=P-1$. We can encode its labels in a quantum
state. The symbol $\lvert h\rangle$ denotes the binary label $h$.
Choose all amplitudes positive, giving

```math
\lvert\psi_d\rangle=\frac{1}{\sqrt m}\sum_{h=1}^m\lvert h\rangle.
```

The squared amplitudes reproduce the walker probabilities. Their
relative phases are a choice we make when preparing the state.
Ordinary walker samples leave those phases unspecified.

1. Start with $d$ data qubits and one extra qubit called a flag, all set to zero.
2. Apply a Hadamard gate to each data qubit. Every word has amplitude $1/\sqrt P$.
3. Reversibly flip the flag when the data word is nonzero.
4. Measure only the flag. Keep the data on outcome 1 and restart on 0.

The accepted words keep their relative amplitudes. Renormalizing
gives the state above by the [measurement rule in de Wolf's notes](https://arxiv.org/pdf/1907.09415v6#page=20).
The success probability is $m/P$.

```pycon
>>> def success(d):
...     return Fraction(2**d - 1, 2**d)
>>> success(3), 1 / success(3), success(4)
(Fraction(7, 8), Fraction(8, 7), Fraction(15, 16))

```

The seven-label case needs $8/7$ attempts on average. The same
procedure works for 15 labels even though 15 is composite.

## 9. Prepare the same state without retries

[Shukla and Vedula, Algorithm 1](https://arxiv.org/pdf/2306.11747v2#page=4)
prepares a uniform state on labels 0 through $m-1$. Here is its
specialization to $m=2^d-1$. Number the qubits from $q_0$ at the
units bit. Starting with zeros, flip $q_1$ through $q_{d-1}$ with
Pauli $X$ gates. This gives label $P-2$.

At stage $r$, each label still to be split carries $2^{d-r}-1$ units of
probability, one unit being $1/m$. The rotation leaves one unit
in place and the Hadamard divides the rest equally between two
new labels. For $r=0,\ldots,d-2$ use two gates in order.

1. Rotate $q_{r+1}$ about the $y$ axis by $\theta_r=-2\arccos(1/\sqrt{2^{d-r}-1})$. At $r=0$ always rotate. Later rotate only when $q_r=0$.
2. Apply a Hadamard to $q_r$ only when $q_{r+1}=0$.

For seven labels, start at `110`. The angles are
$-2\arccos(1/\sqrt{7})$ and $-2\arccos(1/\sqrt{3})$.
Track probabilities in units of $1/7$.

| After | Labels with nonzero mass | Units per label, in order |
| --- | --- | --- |
| Initial flips | 6 | 7 |
| Rotation on $q_1$ | 4, 6 | 6, 1 |
| Hadamard on $q_0$ | 4, 5, 6 | 3, 3, 1 |
| Controlled rotation on $q_2$ | 0, 1, 4, 5, 6 | 2, 2, 1, 1, 1 |
| Hadamard on $q_1$ | 0 through 6 | 1 each |

Whenever the rotation is enabled its input bit is 1. The output
amplitudes for 0 and 1 are $-\sin(\theta_r/2)$ and $\cos(\theta_r/2)$, both
positive. Each enabled Hadamard splits a zero bit into two positive
terms. Thus all seven final amplitudes have the same phase.

**Switch to the walker labels.** Flip all $d$ bits.
This sends $j$ to $P-1-j$, reversing the order and giving exactly
1 through $m$. For $d=1$ the two-gate loop is empty.

For the converse, keep the width $d$ fixed and take any
$1\le m\lt P$. Flipping all $d$ bits sends labels 0 through $m-1$
to labels $P-m$ through $P-1$. The lowest output is 1 exactly when
$m=P-1$. With three bits we can see the difference between six
labels and seven.

```pycon
>>> def complement(m, d):
...     return [(2**d - 1) ^ j for j in range(m)]
>>> complement(6, 3), complement(7, 3)
([7, 6, 5, 4, 3, 2], [7, 6, 5, 4, 3, 2, 1])
>>> all((sorted(complement(m, d)) == list(range(1, m+1)))
...     == (m == 2**d - 1) for d in range(1, 7) for m in range(1, 2**d))
True

```

This restriction concerns the final full complement. The original
preparation algorithm also handles lengths outside this family.

### Why the gates work for any positive length

The input is one basis state, $\lvert 0\rangle$ on the whole
register. How do the gates create equal amplitudes when the binary
expansion of $m$ has gaps? Write down the positions of its one
bits in increasing order. Flip all those bits except the lowest,
at position $\ell$. Apply Hadamards below $\ell$ to create the
first block of $2^\ell$ labels.

**Ten labels.** For $10=2^1+2^3$, flip $q_3$ and apply a Hadamard
to $q_0$. Labels 8 and 9 now each have probability $1/2$. Rotate
$q_3$ by $-2\arccos\sqrt{2/10}$. Each label keeps a fifth of
its probability. The rest goes to labels 0 and 1. When $q_3=0$,
apply Hadamards to $q_1$ and $q_2$. Each of the two lower labels
now contributes to four labels. The gap between positions 1 and 3
explains why this step needs two Hadamards.

```pycon
>>> kept = Fraction(1, 2) * Fraction(2, 10)
>>> moved = Fraction(1, 2) - kept
>>> kept, moved, moved / 4
(Fraction(1, 10), Fraction(2, 5), Fraction(1, 10))
>>> [moved / 4] * 8 + [kept] * 2 == [Fraction(1, 10)] * 10
True

```

**The same step repeats.** Suppress the common factor $1/\sqrt m$,
so the desired amplitude on each label is 1. At position $\ell$
write $a=2^\ell$, let $b$ be the sum of the higher powers in $m$
and let $e$ be the sum of the lower ones. Thus $m=b+a+e$.

The proof tracks $a$ labels starting at $b$, each with amplitude
$\sqrt{(a+b)/a}$. The next $e$ labels already have amplitude 1.
All other amplitudes vanish. The initial flips and Hadamards give
this pattern with $e=0$.

If the next set bit is $k$, rotate $q_k$ with
$c=\sqrt{a/(a+b)}$ and $s=\sqrt{b/(a+b)}$. The angle is
$\theta=-2\arccos c$. The first rotation is unconditional. Later
rotations require $q_\ell=0$. The $a$ labels starting at $b$ have
this bit clear. The next $e$ have it set, since $e\lt a$, so the
finished labels stay put. In order of target bit 0 then 1, the
rotation and Hadamard act on amplitude pairs by

```math
R_y(\theta)(x,y)=(cx+sy,-sx+cy),
\qquad H(x,y)=\frac{1}{\sqrt{2}}(x+y,x-y).
```

At each of the $a$ positions, only the input with $q_k=1$ is
occupied. Putting $x=0$ and $y=\sqrt{(a+b)/a}$ in the rotation
leaves amplitude 1 there and gives amplitude $\sqrt{b/a}$ to
the label $2^k$ places lower.
When $q_k=0$, Hadamards from $q_\ell$ through $q_{k-1}$ spread that
lower block over $2^k$ labels starting at $b-2^k$. Each now has
amplitude $\sqrt{b/2^k}$. This is the same pattern with $k$ as
the new position and $e+a$ finished labels. At the highest set bit
$b=0$, so all $m$ amplitudes are 1. Restoring the common factor
gives the desired state.

### What the formal proof checks

The Lean model represents each unnormalized amplitude by a list
of signed square roots of nonnegative rational numbers. The list means their
sum. An empty list means zero. The initial list at label zero
represents $\sqrt m$, and every other list starts empty. The $X$ gate
swaps lists. Each rotation or Hadamard scales terms, keeps or
reverses their signs according to the matrix entries above, and
concatenates lists to add amplitudes.

In `ShuklaVedula.lean`,
[`prepare_uniform`](../lean/LatticeFiltration/Sieve/ShuklaVedula.lean#L500) proves that each
output list on labels 0 through $m-1$ contains exactly one positive
unit term and every other list is empty. The proof derives the
uniform state from the gates.
For $m=2^d-1$, [`from_gates`](../lean/LatticeFiltration/Sieve/ShuklaVedula.lean#L558) checks that
after all $d$ flips, each signed amplitude numerator agrees with
the accepted branch in [Preparation.lean](../lean/LatticeFiltration/Sieve/Preparation.lean).
In `Complement.lean`, [`same_state`](../lean/LatticeFiltration/Sieve/Complement.lean#L87)
compares the two normalized states. The equality includes the entries
of the density matrix between different labels, which record their
coherence.

## 10. Read the sieve sign through interference

Return to the row with $m=P-1$ and labels 1 through $m$.
Apply a Hadamard to each prepared data qubit. For an output mask $s$,
take the parity $s\cdot h$ of the bits that are 1 in both words.
The amplitude is the [Walsh sum of Bouyukliev and coauthors, equation (3)](https://arxiv.org/pdf/1809.07090#page=5)
divided by $\sqrt{mP}$.

```math
W(s)=\sum_{h=1}^{P-1}(-1)^{s\cdot h},
\qquad \Pr(s)=\frac{W(s)^2}{mP}.
```

At zero every contribution is positive, giving probability $m/P$.
For any other mask, temporarily include label zero. Flipping one selected bit pairs
opposite signs. Removing zero then takes away a single $+1$.
Every nonzero mask therefore has probability $1/(mP)$.

```pycon
>>> def walsh(s, d):
...     return sum((-1)**((s & h).bit_count()) for h in range(1, 2**d))
>>> coefficients = [walsh(s, 3) for s in range(8)]
>>> coefficients
[7, -1, -1, -1, -1, -1, -1, -1]
>>> law = [Fraction(x*x, 7*8) for x in coefficients]
>>> law[0], law[1], sum(law)
(Fraction(7, 8), Fraction(1, 56), Fraction(1, 1))

```

The units mask counts even labels positively and odd labels negatively.
Since $n$ is odd, each label has its origin's parity. This recovers
the signed count from the original two walkers.

```math
W(1)=D-R=-L_N(\sqrt{q_{RR}}-\sqrt{q_{DD}})=-1.
```

The measurement gives the squared magnitude. The sign follows from
our phase choice and the counts. A random mixture of the same seven
basis labels would give probability $1/8$ at every mask. Observing
$7/8$ at zero instead shows what the shared phase contributes.

### Further checks and reading

[Lean](../lean/LatticeFiltration/Sieve/RootTower.lean) checks the
binary reset, the full-period mean test, the recursive congruence,
the local pair test, the metric identity and the change in the ratio.
The global filtration and limiting arguments are written proofs.
Run the finite part of the window estimate separately with
`python -I -S -B verify_root_tower.py`. See the [verification record](../paper/root-tower/README.md).

The [observable checks](../verify_observables.py) repeat the Pearson
and Walsh calculations and test the gates using exact arithmetic. Run
`python -I -S -B verify_observables.py` from the directory containing
the script. The [literature guide](../paper/root-tower/literature.md) connects these calculations
to the original papers.
