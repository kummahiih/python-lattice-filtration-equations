# Choosing one row for an entire fiber

[CCXXII](short-separators.md) · [Earlier two-query rule](cutoff-recovery.md) ·
[All live rows](primitive-slopes.md#2-every-live-second-row) ·
[Observation lattices](observation-lattices.md) · [Python](../src/lattice_filtration_equations/observation_decisions.py) ·
[Tests](../tests/test_observation_decisions.py) · [Lean](../lean/LatticeFiltration/ObservationDecisions.lean) ·
[Research neighbors](../neighbors.md#choosing-observations)

Suppose the first reading leaves four possible cutoffs. Row 5 confuses
the first two. Row 11 confuses the middle two. Together they work, but
we can afford only one more row. Which should we choose?

**Neither.** This happens on an actual row-3 fiber. Row 7 works. And
the least common multiple, 55, works for a structural reason that
extends to arbitrary finite menus once the cutoffs are large enough.

## One possible nonsingleton block

Write $P_j(N)$ for the ordered pair of exact roots on live odd row
$j\ge3$. On a common row-3 fiber of size at least two, every cutoff
has the form $N=6k_N+r_N$ with $0\le r_N\le2$, and $E(N)/k_N$ is
constant. Throughout, cutoffs are at least 9.

**Proposition.** Suppose $x\lt y$ are in this fiber and
$2j\le s=\lfloor\sqrt{x}\rfloor$. Then

```math
P_j(x)=P_j(y)\quad\Longleftrightarrow\quad
j\mid 3k_x\quad\text{and}\quad j\mid 3k_y.
```

**Proof.** Equality requires ties at both endpoints. Put
$u=E(x)$, $v=E(y)$ and

```math
a_N=\left|3k_N-j\lfloor N/(2j)\rfloor\right|.
```

Twice this gap is the absolute difference of the remainders modulo
3 and $j$, hence $2a_N\lt j$. Both terms inside the absolute value
scale by $v/u$ from $x$ to $y$. If the gap is positive it increases by
at least one. Therefore $a_y(v-u)=(a_y-a_x)v\ge v$.
The [scale bound](cutoff-recovery.md#a-bound-on-the-change-of-scale)
gives $(v-u)s\le 2u+2v\le4v$. Combining gives $s\le4a_y\lt2j$,
a contradiction. Both gaps vanish. Conversely, if $j\mid3k_N$,
the quotient at $j$ is exactly $2(3k_N/j)$ since $r_N\lt j$.
Thus both roots equal $3k_N/(2jE(N))$. This direction needs no
size bound.

On a fiber $F$ with $\min F\ge4j^2$ the only possible nonsingleton
block is

```math
B_j=\lbrace N\in F : j\mid 3k_N\rbrace.
```

In particular **one row works exactly when it divides at most one
of the numbers** $3k_N$. For $b=|B_j|\ge2$ the indicator lattice has
$|F|-b$ axes of squared length one and one of squared length $b$.
Its rank is $|F|-b+1$, squared covolume $b$, and it leaves
$\binom{b}{2}$ pairs. If $b\le1$ it is the full coordinate lattice.
Count divisible starts to test these rows without computing more
edge sums.

## An actual failure of the pairwise test

For the common root $1/310$ the complete inverse on row 3 is as follows.

| State | Cutoff | Block index | Edges |
| --- | ---: | ---: | ---: |
| A | 385922344802 | 64320390800 | 9969660574000 |
| B | 385922344831 | 64320390805 | 9969660574775 |
| C | 385922345292 | 64320390882 | 9969660586710 |
| D | 385922345604 | 64320390934 | 9969660594770 |

An exploratory search used short intervals at small denominators of
$E(N)/k_N$. This search had no completeness guarantee. The separate
[CCVI inverse](tied-roots.md#the-exact-inverse) at this one rational
value returned precisely the four cutoffs. The tests independently
sum over intervals of constant quotient for each edge count.
The slower full inverse can be replayed separately.

```python
from fractions import Fraction
from lattice_filtration_equations.tied_roots import recover

assert recover(3, Fraction(1, 310)) == [
    385922344802, 385922344831, 385922345292, 385922345604]
```

```pycon
>>> from fractions import Fraction as Q
>>> from itertools import combinations
>>> from lattice_filtration_equations.cutoff_recovery import PairEquation, profile
>>> from lattice_filtration_equations.observation_decisions import (
...     least_second, optimal, quantized, row_three_fibers)
>>> from lattice_filtration_equations.tied_roots import edges, recover
>>> f = (385922344802, 385922344831, 385922345292, 385922345604)
>>> all(x % 6 < 3 and edges(x) == 155*(x//6) for x in f)
True
>>> def partition(j):
...     return lambda x: None if (3*(x//6)) % j == 0 else x
>>> menu = {j: partition(j) for j in (5, 11)}
>>> [profile(f, read) for read in menu.values()]
[{1: 2, 2: 1}, {1: 2, 2: 1}]
>>> eq = PairEquation(combinations(f, 2), menu)
>>> [next(iter(eq.remaining([j]).sources)) for j in menu]
[(385922344802, 385922344831), (385922344831, 385922345292)]
>>> eq.minimum()
[(5, 11)]
>>> profile(f, partition(55))
{1: 4}
>>> least_second(f), least_second(f, True)
(7, 75)

```

Here the functions encode partitions. Actual fractions need not equal
their block labels. Each reading has the same canonical ranks and
quotient volumes, but the **embedded** axes of squared length two are
$e_A+e_B$ and $e_B+e_C$. Their supports tell us that no pair
survives both. With rows 5 and 15 instead, the two axes coincide.

## When does a finite menu exist?

Take a finite nonempty set of odd second rows and let $J$ be its
least common multiple. For $\min F\ge4J^2$, the simultaneous
partition on $F$ is exactly the partition of row $J$, because
$B_J$ is the intersection of the individual blocks. The actual row
$J$ may be outside the menu. For instance rows 5, 7 and 9 compress
to row 315 on a row-3 fiber from minimum 396900 onward.

**Theorem.** For full exact pairs, the following existence questions
are equivalent.

1. Does a finite menu supply one live row separating each ambiguous
   row-3 fiber?
2. Does a finite menu supply a live separator for each pair in each
   such fiber, allowing a different choice for every pair?
3. Does some finite fixed set of odd rows recover all sufficiently
   large cutoffs?
4. Is there an odd integer $M\ge3$ for which the following values
   never repeat at distinct inputs?

```math
\frac{E(6Mk+r)}{k},\qquad k\ge1,\quad r\in\lbrace0,1,2\rbrace.
```

**Proof.** The first condition implies the second. For either the
second or third, choose $M$ an odd multiple of every available row,
large enough that $6M$ is in the asserted range. A repetition in
the fourth condition would make row 3 and every supplied row tie
with matching readings at two distinct cutoffs. This is impossible.

Conversely, given such an $M$, use $J=3M$. A collision on 3 and $J$
from lower endpoint $4J^2$ forces $M\mid k_x,k_y$ by the proposition,
hence a forbidden repetition. This proves the third condition and
supplies a single row for all fibers starting there.

For a smaller least candidate $x$, put $s=\lfloor\sqrt x\rfloor\lt2J$.
When $s\ge32$, [CCXXII](short-separators.md) bounds the diameter
by $5s$. The smallest odd row at least $5s$ is live, separates
the entire interval and is below $10J$. When $s\lt32$, we have
$x\lt(s+1)^2\le32\cdot2J$.
[CCXXI](cutoff-recovery.md#a-second-row-that-always-works)
supplies a row at most $x/2$. Thus a menu bounded by
$32J=96M$ suffices for the first condition.

The third condition only concerns a tail. Requiring every fixed row to
be live already at 9 restricts it to 3, 5, 7 and 9. Also, the proof
changes the menu and allows the second pair to be unequal. The theorem
does not settle whether a suitable $M$ exists. A negative answer needs
repetitions for **every** odd modulus, although testing a family
containing a multiple of each odd modulus would suffice.

The Lean proofs `row_three_divisibility`, `menu_iff` and `finite_menu_iff`
use a bound on the row numbers and the condition that some odd $M$
never divides both row-3 block indices at a collision. Replacing $M$
by an odd multiple preserves that condition. For $M\ge3$ it is exactly
the fourth condition after writing both cutoffs in blocks of length $6M$.

## Exact census with a bound on the first candidate

The following table covers **all complete ambiguous** row-3 fibers
whose *least* candidate is at most one million. The last two columns
give the smallest odd live second row separating the entire fiber,
first allowing any exact pair, then requiring a tie on every candidate.

| Complete fiber | Any pair | Ties only |
| --- | ---: | ---: |
| 38, 42 | 5 | 9 |
| 332, 336 | 5 | 11 |
| 506, 517 | 5 | 21 |
| 920, 930 | 5 | 5 |
| 5863, 5868 | 5 | 19 |
| 13951, 13980 | 7 | 11 |
| 15950, 15972 | 5 | 5 |
| 51272, 51290, 51296 | 5 | 29 |
| 137282, 137347 | 5 | 15 |
| 174097, 174151 | 5 | 13 |
| 194587, 194617 | 5 | 7 |
| 462992, 463020 | 7 | 11 |
| 909386, 909434 | 5 | 9 |

The ratio bound $2k_y\lt3k_x$ from CCXXI puts every other candidate
below $3x/2+2$. The scan therefore continues through 1500002, keeping
all ties below 961. For $x\ge961$ keep the ratio $E(x)/k_x$ only
if its reduced denominator $d$ satisfies $3d\le4\lfloor\sqrt{x}\rfloor$.
Indeed $d\mid k_y-k_x$, so at the lower endpoint
$d(s-2)\le4k_x\le2x/3$ by the scale bound. For $s\ge6$ we have
$x\le s(s+2)\le 2s(s-2)$. Thus the filter keeps
both endpoints by monotonicity of $s$. If only the upper endpoint
is at least 961 the ratio bound still gives $s\ge6$ at the lower one.

```pycon
>>> row_three_fibers(38)
[(38, 42)]
>>> triple = recover(3, Q(1, 120))
>>> triple
[51272, 51290, 51296]
>>> least_second(triple), least_second(triple, True)
(5, 29)

```

Row 7 alone suffices on this census for unrestricted pairs. With
ties required, the minimum menu size is **three**, for example
17, 31 and 71. Rows need to be live only when chosen.
To rule out two, choose the row for the first fiber. Its only tied
separators are 9, 15, 17 and 19. For each choice take the first
unresolved fiber. Any second menu member serving it must be at most
half its least cutoff. The [tests](../tests/test_observation_decisions.py)
exhaust these finite ranges, recompute all minima by direct fractions
and check each full inverse. No global optimum follows.

## Decision trees with uncertain readings

For each state $x$ and test $i$ give a nonempty finite set $A_i(x)$
of possible answers. Every sequence of choices compatible with one
fixed state is allowed. No probabilities are assumed. For a finite
menu, existence of a tree guaranteeing recovery of $q$ is equivalent to

```math
q(x)\ne q(y)\quad\Longrightarrow\quad
\exists i,\quad A_i(x)\cap A_i(y)=\varnothing.
```

Otherwise two conflicting states can follow the same branch at
every step, even with repeated queries. This is `common_answers`
in Lean. Conversely, asking every test once leaves no conflicting
pair. When answers overlap, sharing a possible answer need not
be transitive, so a single partition per test no longer describes it.

**Exact optimization on a small residual set.** Given the surviving
states $S$, write $H_{ia}$ for the states permitting answer $a$ on
test $i$. Use bare category labels. Branch by intersecting the current
term with the answer term, using $S-(S-H_{ia})$. Stop when subtracting
one target class leaves the empty term. With positive costs $c_i$,
the least worst cost is zero there and otherwise is

```math
V(S)=\min_i\left(c_i+\max_a V(S\cap H_{ia})\right).
```

Ignore empty branches. Reject any test with a possible branch equal
to $S$, since using that subtree immediately costs less in the worst
case. Thus every recursive call shrinks the state set. An empty
minimum means failure. Induction proves optimality by conditioning
on the first test. The same proof for deterministic tests and uniform
states replaces the maximum by an average weighted by the sizes of
the children. This is [standard decision-tree optimization](../neighbors.md#choosing-observations).
The example searches up to $2^{|S|}$ subsets and returns one attaining
tree. Category operations check the branches. Cost minimization is
a separate finite calculation.

### Rounding can reverse the order of information

Let one tick be $1/L$ and return $\lfloor Lp+\phi+e\rfloor$ for each
root $p$. Phase $1/2$ rounds halfway up and phase zero rounds down.
The default error is zero. On the triple above, **19 fractional bits
distinguish more states than 20** at row 5.

```pycon
>>> for b in (19, 20):
...     print([quantized(5, x, 2**b)[0] for x in triple])
[(2621, 2621), (2622, 2622), (2622, 2621)]
[(5243, 5243), (5243, 5243), (5243, 5242)]
>>> L = 2**19
>>> cheap = {"nearest": lambda x: quantized(15, x, L),
...          "down": lambda x: quantized(15, x, L, 0)}
>>> for read in cheap.values():
...     print([read(x)[0] for x in triple])
[(874, 874), (874, 874), (874, 873)]
[(873, 873), (874, 873), (873, 873)]
>>> tests = dict(cheap, direct=lambda x: quantized(5, x, L))
>>> prices = dict(nearest=1, down=1, direct=Q(7, 4))
>>> for goal in ("worst", "mean"):
...     plan = optimal(triple, tests, costs=prices, objective=goal)
...     print(goal, plan.test, plan.cost)
worst direct 7/4
mean nearest 5/3

```

Nearest-grid boundaries move when the spacing halves. Repeating an
identical deterministic query gives nothing. Repeating with a shifted
grid can help. For zero error the two row-15 readings together give
$\lfloor2Lp\rfloor$ by adding the two ticks. The illustrative prices
make the direct reading cheaper in the worst case, but the cheap
tests can stop after one answer on one state out of three.

Allow independent errors of magnitude at most $\rho$ ticks. The
two cheap tests still suffice at $\rho=38/2137$. Indeed the first
component at 51290 in ticks is $874+38/2137$, so rounding down
keeps it at 874. Both other states remain below 874 and nearest
rounding separates them by the second component. For any larger
radius the first two states can give identical answers on both
tests. The 51290 state can now report 873 in the first component
when rounding down and can keep all other ticks unchanged.

```pycon
>>> def with_error(radius):
...     return {p: lambda x, p=p: quantized(15, x, L, p, radius)
...             for p in (0, Q(1, 2))}
>>> optimal(triple, with_error(Q(38, 2137))).cost
Fraction(2, 1)
>>> optimal(triple, with_error(Q(1, 50))) is None
True

```

### How much precision must be available?

**Finite settings.** Even allowing any live row, a finite set of
fixed scales and phases suffices after exact row 3 on the entire
domain **if and only if** row 3 has only finitely many ambiguous
fibers. Here rounding is deterministic. Indeed each root is at most
$(N/3+1)/(4E(N))$, tending to zero uniformly in the chosen live row
by harmonic divergence. Every setting eventually outputs zero.
Above a common threshold no sequence of these tests can break a tie.
Only finitely many fibers meet the remaining prefix. Conversely,
given finitely many ambiguous fibers, each finite by CCVI, take a
separating row on each. A single tick size smaller than all nonzero
component gaps in these finite lists preserves all their distinctions.
Whether there are infinitely many such fibers remains open.

**Adjustable thresholds.** If the phase can instead be set exactly
after each answer, one scalar from the guaranteed two-origin row is
enough for binary search. Its distinct possible values are $1/(2E(N))$.
With additive error bounded by $\varepsilon$ in root units, tests
of the form “is the reported value at least $t$?” work precisely
when all consecutive gaps exceed $2\varepsilon$. Otherwise two closed
error intervals meet, allowing a common answer forever. If they
are disjoint, place a threshold strictly between the middle intervals
and recurse. This attains $\lceil\log_2 |F|\rceil$ calls in the worst
case, optimal by counting binary leaves. In the zero-error case a
threshold $0\lt t\lt1$ is just $L=1$, $\phi=1-t$. The ability to set
an arbitrarily precise threshold is part of this model.

```bash
python -m lattice_filtration_equations.observation_decisions
python -m unittest discover -s tests -p test_observation_decisions.py -v
python -m doctest -v doc/observation-decisions.md
lake build LatticeFiltration.ObservationDecisions
lake env leanchecker -v LatticeFiltration.ObservationDecisions
```
