# CCXXI — How many sieve rows recover the cutoff?

[Starting example](overlap-information.md#two-sieve-rows-recover-one-cutoff) ·
[Observation lattices](observation-lattices.md) ·
[Proof applications](overlap-audit.md) ·
[Python](../src/lattice_filtration_equations/cutoff_recovery.py) ·
[Tests](../tests/test_cutoff_recovery.py) ·
[Lean scope](../lean/README.md#ccxxi--cutoff-recovery) ·
[Research neighbors](../neighbors.md#choosing-observations)

At 42, two ambiguous fractions fit together perfectly. Can we trust the
same two rows on the next experiment?

**Only with a range restriction.** Among cutoffs 9 through 4095, any two
of rows 3, 5, 7 and 9 suffice. No single row does. But at **174097 and
174151**, row 3 gives the same pair both times, and so does row 9.
Even the complete inverses of these two readings agree.

```pycon
>>> from fractions import Fraction as Q
>>> from itertools import combinations
>>> from lattice_filtration_equations.tied_roots import pair, recover
>>> from lattice_filtration_equations.cutoff_recovery import (
...     ROWS, PairEquation, collisions, fibers, joint_ties, profile, record,
...     root_tests, row_three_followup, two_step, unresolved)
>>> joint_ties({3: Q(1, 36), 9: Q(1, 126)})
[42]
>>> recover(3, Q(3, 404)), recover(9, Q(1, 404))
([174097, 174151], [174097, 174151])

```

**Two measurements still suffice for every cutoff at least 9** if we
can choose any live odd row after reading row 3. We can even guarantee
a tie on the second row. See the [proof](#a-second-row-that-always-works).

## The finite experiment

One measurement returns both exact roots at one live odd row $n\ge3$.
We know the row labels and that all readings refer to the same cutoff $N$.
As in [CXCIV](probability-root.md), the first sieve step gives

```math
E(N)=\sum_{d=2}^{N}\lfloor N/d\rfloor,\quad
m_n=\lfloor N/n\rfloor,\quad
P_n(N)=\frac{(\lceil m_n/2\rceil,\lfloor m_n/2\rfloor)}{2E(N)}.
```

Here $E$ counts undirected edges. A fiber is the set of states producing
one record. Grouping all 4,087 states by their exact fractions gives

| Row | Singleton fibers | Doubletons | Triples | Unresolved pairs |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 4079 | 4 | 0 | 4 |
| 5 | 4067 | 10 | 0 | 10 |
| 7 | 4081 | 3 | 0 | 3 |
| 9 | 4067 | 7 | 2 | 13 |

```pycon
>>> xs = range(9, 4096)
>>> tests = root_tests()
>>> table = {x: record(x) for x in xs}
>>> [profile(xs, tests[n]) for n in ROWS]
[{1: 4079, 2: 4}, {1: 4067, 2: 10}, {1: 4081, 2: 3}, {1: 4067, 2: 7, 3: 2}]
>>> missed = collisions(4095)
>>> [s for s in combinations(ROWS, 2) if not missed[s[0]] & missed[s[1]]]
[(3, 5), (3, 7), (3, 9), (5, 7), (5, 9), (7, 9)]

```

These are all minimum fixed sets. Every triple and the full set work by
refinement. The [tests](../tests/test_cutoff_recovery.py) also check all
15 nonempty subsets directly. A second implementation visits each edge
at insertion of its larger endpoint and reconstructs every marked flag.

### How much of the marked lattice should we keep?

Use the eight tagged axes of [CXCIV](probability-root.md) in row order,
retained then deleted. The squared lengths are the counts plus one.
All axes of the same length enter the diagonal canonical filtration
together. Record either the within-row comparisons, the eight marked
entry stages, the eight squared lengths, or the roots.

| All four rows | Records | Largest fiber | Unresolved cutoff pairs |
| --- | ---: | ---: | ---: |
| Comparison bits | 16 | 391 | 582445 |
| Marked entry stages | 42 | 390 | 567448 |
| Marked squared lengths | 2219 | 3 | 2452 |
| Exact root pairs | 4087 | 1 | 0 |

```pycon
>>> for field in ("bits", "entry", "diagonal", "roots"):
...     sizes = profile(xs, lambda x: getattr(table[x], field))
...     print(field, sum(sizes.values()), max(sizes),
...           sum(c*s*(s-1)//2 for s, c in sizes.items()))
bits 16 391 582445
entry 42 390 567448
diagonal 2219 3 2452
roots 4087 1 0
>>> table[10].diagonal == table[11].diagonal, table[10].roots == table[11].roots
(True, False)

```

The lengths here exclude the population $2E(N)$, which by itself
identifies $N$ since each new vertex adds an edge. On a marked block
of width $s$ and squared length $d$, the quotient squared covolume is
$d^s$. Thus the marked blocks with these determinants give the same
data as the diagonal. Counts stay fixed between consecutive multiples
of the selected rows. Their normalization can still change.

Conversely, sorting all roots from one run gives the marked stages
because the denominator and the padding are common. Roots need not give
the lengths. At 38 and 42, row 3 has the same roots but squared lengths
7 and 8 respectively. For any live row, one retained squared length and
its positive root give the population by dividing the unpadded count by
the root. The [ticket construction](population-counts.md) explains
this scale ambiguity more generally.

## Inverting several tied readings

An unequal pair has gap $1/(2E(N))$. For two different cutoffs to
collide, every selected row must tie at both. Let $q_n$ be the common
root on such a row. Write $r_n=N\bmod n$. Then

```math
4E(N)nq_n=n m_n=N-r_n,\qquad 0\le r_n\lt n,\qquad 2n\mid N-r_n.
```

**Different scaled roots.** If $\Delta=bq_b-aq_a\gt0$, then
$4E(N)\Delta=r_a-r_b$ is a positive multiple of $2\gcd(a,b)$ strictly
below $a$. Try each such multiple. Keep positive integral edge counts,
invert the strictly increasing $E$ by bisection and recheck all
readings. This is necessary and sufficient. There are at most
$\lfloor(a-1)/(2\gcd(a,b))\rfloor$ candidates. For the original 42
example $b=3$, $a=9$, the only possible difference is 6. It gives
$E=126$ without enumerating either inverse.

**Equal scaled roots.** Suppose every $nq_n=c$. Put $h=\min n$ and
$L=\mathrm{lcm}(n)$ over the selected rows. All the remainders coincide.
Their common value $r$ satisfies $r\lt h$ and $N-r$ is divisible by $2L$.
Conversely these conditions give simultaneous ties. The entire inverse
is the [single-row inverse](tied-roots.md) at the virtual row $L$ with
root $c/L$, restricted to $N\bmod L\lt h$. This is an arithmetic
calculation on proposed records. No extra physical measurement occurs.

```pycon
>>> joint_ties({3: Q(3, 404), 9: Q(1, 404)})
[174097, 174151]
>>> joint_ties({3: Q(1, 36), 9: Q(1, 108)})
[38]
>>> joint_ties({3: Q(1, 36), 9: Q(1, 127)})
[]

```

Thus a singleton after the specified checks is an exact uniqueness
criterion, including when both inputs are ambiguous. A tiny root or a
large least common multiple can still be expensive to invert.

### Why rows 3 and 9 sometimes repeat

For rows $n$ and $3n$, simultaneous ties force
$m_n-3m_{3n}$ to be either 0 or 2. In the latter case the difference
$q_n-3q_{3n}=1/(2E(N))$ fixes the population. In the former, the
two rows reduce to a single reading on cutoffs $6nk+r$ with
$0\le r\lt n$. Two such cutoffs collide exactly when $E(N)/k$ agrees.

| Cutoff | $k$ for $n=3$ | Remainder | $E(N)$ | $E(N)/k$ |
| ---: | ---: | ---: | ---: | ---: |
| 174097 | 9672 | 1 | 1953744 | 202 |
| 174151 | 9675 | 1 | 1954350 | 202 |

The [Lean proof](../lean/LatticeFiltration/RootCollisions.lean)
includes this general criterion and both edge counts. The following
**finite search** locates the first collision by upper endpoint. It
keys ties by the reduced ratio $m_n/E(N)$ and skips unequal rows.

```python
scan = collisions(1_000_000)
for a, b in combinations(ROWS, 2):
    print(a, b, sorted(scan[a] & scan[b]))
```

Through one million the only repeated pairs of rows are

| Rows | Indistinguishable cutoffs |
| --- | --- |
| 3 and 5 | (13951, 13980), (462992, 463020) |
| 3 and 9 | (174097, 174151) |

The first 3 and 5 example already appears in the
[tied-root paper, §10](../paper/tied-roots/tied-roots.tex).
The other four row pairs remain sufficient through this bound.
Three of them fail later, as the [larger examples](#further-witnesses-beyond-one-million) show.

## A bound on the change of scale

**Proposition.** Suppose $9\le x\lt y$ collide on row $a$, set
$t=E(y)/E(x)\gt1$ and $s=\lfloor\sqrt{x}\rfloor$. Then

```math
(1-1/t)s\le 2/t+a-1.
```

**Proof.** Put $A(z,s)=\sum_{d=1}^s\lfloor z/d\rfloor$ and
$H=(2A(x,s)-x)/x\le s$ because every term after the first is at most
$x/2$. Count ordered factor pairs in the two strips where either
coordinate is at most $s$. At $x$ they cover the hyperbola region and
overlap in a square. At $y$ they can miss pairs. Since
$\lfloor y/d\rfloor\ge(y/x)\lfloor x/d\rfloor-1$, we obtain

```math
E(x)=Hx-s^2,\qquad E(y)\ge Hy-s^2-2s.
```

Equality of the readings gives $y\ge t(x-a+1)$ by the remainder
formula. Substitute this in the lower bound and compare with
$tE(x)$. This gives $(t-1)s^2\le2s+Ht(a-1)$. Divide by $ts$.

**Consequence for the four rows, without an upper cutoff.**
On any selection of at least two of them, a collision requires all
scaled roots $nq_n$ to agree. Indeed take the smallest selected row
$a\le7$. If two scaled roots differ, the absolute difference of
their truncated multiples $n m_n$ is one of 2, 4, 6, 8, since these
multiples are even and each remainder is at most 8. This difference
is multiplied by $t$ at $y$. Thus $4/3\le t\le4$.
For $x\ge961$, the left side of the proposition is at least $31/4$
and the right side at most $15/2$, impossible. Otherwise
$y\le4x+8\le3848$, excluded by the exact census above. This last step
is a finite check. The general bound alone proves the large case.

Consequently, a nonaligned record from these rows has at most one
solution. To search for a collision of *all four*, it suffices to
study $N=630k+r$ with $r=0,1,2$ and repeated values of $E(N)/k$.
Alignment is necessary. It does not imply a collision.

### Further witnesses beyond one million

Fix two of the four rows. Write $a$ for the smaller row and $L$ for
their least common multiple. Group the cutoffs $x=2Lk+r$, $0\le r\lt a$,
by the reduced ratio $E(x)/k$. For $x\ge961$ the scale bound lets us
discard many ratios before grouping. If a larger cutoff at index $l$
matches, the denominator $d$ of this ratio divides $l-k$.
Indeed $l\gt k$ by strict increase of $E$, and the same reduced
denominator divides both indices. Substituting $t=l/k$ into the
scale bound gives

```math
d(s-a+1)\le(l-k)(s-a+1)\le(a+1)k.
```

Since $s-a+1\ge\sqrt{x}/2$ and $2Lk\le x$, keep only
$dL\le(a+1)\sqrt{x}$. This filter also keeps the larger endpoint
because the right side increases. One can update the edge count
by adding the number of divisors greater than one at each step.

Here are three further collisions found this way. These are witnesses,
with no claim of minimality. To check them independently, sum over
intervals on which the quotient stays constant, then compare the
forward readings and the complete joint inverse.

```pycon
>>> def by_intervals(z):
...     i, total = 2, 0
...     while i <= z:
...         quotient = z // i
...         last = z // quotient
...         total += (last - i + 1) * quotient
...         i = last + 1
...     return total
>>> witnesses = [(5, 7, 2197164, 2197233), (7, 9, 9509225, 9509347),
...              (3, 7, 502971673, 502971799)]
>>> for a, b, x, y in witnesses:
...     roots = {n: pair(n, x)[0] for n in (a, b)}
...     for z in (x, y):
...         e = by_intervals(z)
...         for n, q in roots.items():
...             assert (z//n) % 2 == 0 and Q(z//n, 4*e) == q
...             assert pair(n, z) == (q, q)
...     print(a, b, *roots.values(), joint_ties(roots))
5 7 7/1926 5/1926 [2197164, 2197233]
7 9 9/3836 1/548 [9509225, 9509347]
3 7 7/1612 3/1612 [502971673, 502971799]

```

This leaves **5 and 9** as the only pair of the original four for
which we have neither a counterexample nor a proof of global recovery.

## A second row that always works

**Theorem.** For every $N\ge9$, first ask row 3. Stop if the pair
is unequal or has only one admissible inverse. Otherwise let $x$ be
the smallest admissible candidate, $k=\lfloor x/6\rfloor$, and
choose the largest odd $j\le3k$. Every candidate has exactly two
eligible origins at row $j$. Its two roots are both $1/(2E(N))$,
so the second answer determines the cutoff.

**Proof.** Write any larger candidate as $y=6l+r$, $0\le r\le2$.
The common row-3 tie gives $t=l/k$. For $x\ge121$ the scale bound
excludes $t\ge3/2$, since $11/3\gt4/3+2$.

For $9\le x\lt121$, the following finite check has a proved upper
limit on $y$. At ties $E(x)\le25k$ in this small range, so
$E(y)\le25l\le25y/6$. Count the two strips of width 10 and use
$\lfloor y/d\rfloor\ge(y+1)/d-1$. Since
$\sum_{d=1}^{10}1/d=7381/2520$, we get

```math
14762(y+1)\le2520(E(y)+y+120).
```

These inequalities imply $y\lt166$. The only row-3 collision from
9 through 165 is (38, 42), which also has $2l\lt3k$.

```pycon
>>> from lattice_filtration_equations.tied_roots import edges
>>> all(edges(x) <= 25*(x//6) for x in range(9, 121) if x//3 % 2 == 0)
True
>>> sorted(collisions(165)[3])
[(38, 42)]

```

Now $2j\le6k\le x$. For odd $k$, we have $j=3k$ and
$y\le9k-1$. For even $k$, $j=3k-1$ and $y\le9k-4$.
In both cases $y\lt3j$. Also $k\ge2$ because the first admissible
tie occurs at 12. Thus $j$ is live, odd and distinct from 3.

```pycon
>>> row_three_followup(Q(1, 36))
([38, 42], 17)
>>> for x in (38, 42):
...     print(x, *pair(17, x))
38 1/216 1/216
42 1/252 1/252
>>> row_three_followup(Q(3, 404))
([174097, 174151], 87047)

```

The guarantee counts row queries. It assumes exact fractions, allows
large second rows and does not bound the cost of the first inverse.
The [earlier result, §10](../paper/tied-roots/tied-roots.tex) already
gives a tied query eventually for each fixed first row. Here we have
an explicit choice for **every** admissible row-3 ambiguity.
Two is optimal in the worst case under the live-row rule. Before
any measurement only 3, 5, 7 and 9 are guaranteed live, and each
has a counterexample in the table.

## Let a category equation choose

For distinct states $x,y$ and target $q$, label the unordered pair if
$q(x)\ne q(y)$ and the current record agrees. Call the term of these
labels $U$. For each test $i$, form $S_i$ from the labels it separates.
On this common frame of bare labels, addition is union and subtraction
removes labels. A selection $J$ works exactly when

```math
U-\sum_{i\in J} S_i=C().
```

Every remaining pair witnesses failure. Conversely, no such pair
means the target is constant in every nonempty fiber. Group before
creating labels. Row 3 leaves only four pairs out of over eight million.
Try the much cheaper *data format* of a single comparison bit next.

```pycon
>>> bits = {n: (lambda x, n=n: x//n % 2) for n in ROWS}
>>> eq = PairEquation(unresolved(xs, tests[3]), bits)
>>> sorted(eq.pending.sources)
[(38, 42), (332, 336), (506, 517), (920, 930)]
>>> eq.scores(), eq.minimum()
({3: 0, 5: 2, 7: 4, 9: 3}, [(7,)])
>>> sorted(eq.remaining([9]).sources)
[(38, 42)]
>>> eq.remaining([7]) == eq.frame.C()
True

```

Thus a row-3 pair **and just the row-7 bit** suffice through 4095.
The reverse can fail even with every bit. At 145 and 168 row 7 gives
the same exact roots and all four bits agree.

`scores` measures the number of conflicting pairs separated by a
fixed extra test. Each pair counts once, so a second test gains
nothing on labels already covered. This gives diminishing returns
for the number covered. The yes/no property of *finishing* can still
require several tests. `minimum` exhausts subsets by size. This costs
exponential time in the number of tests and the initial labels can
be quadratic in the largest groups. Once we see a result, keep only
its fiber. A pair with both endpoints outside it disappears too.

### What changes if we can stop early?

For a uniform cutoff in 9 through 4095, start with row 7. Only six
cutoffs require another measurement. Expected cost is exactly
$1+6/4087$ full pairs, with worst cost two. This is optimal for the
four rows with equal costs. Every ambiguous first result requires
another query and no other first row leaves fewer than six cutoffs
ambiguous. Any other row works second.

The worst cost can also improve. Change the range to 25 through 121
and offer only rows 13, 15 and 25.

| Fixed pair | All unresolved cutoff pairs |
| --- | --- |
| 13, 15 | (37, 63), (38, 64) |
| 13, 25 | (63, 108) |
| 15, 25 | (70, 121) |

```pycon
>>> small = range(25, 122)
>>> rows = (13, 15, 25)
>>> ask = root_tests(rows)
>>> full = PairEquation(combinations(small, 2), ask)
>>> full.minimum()
[(13, 15, 25)]
>>> plan = two_step(small, 25, ask)
>>> [(g, plan[v]) for v, g in fibers(small, ask[25]).items() if v in plan]
[([63, 108], 15), ([68, 118], 13), ([70, 121], 13)]
>>> two_step(small, 13, ask) is None
True

```

This is a full two-query decision tree. Stop on the 91 singleton
answers. Starting with 13 fails because the same fiber contains
37, 63 and 108. Neither remaining test separates both troublesome
pairs there.

**Change the target.** The fixed readings 15 and 25 determine the
marked entry stages of all six axes, including those of row 13.
Their only ambiguity gives identical stages but distinct metrics.

```pycon
>>> def both(x): return ask[15](x), ask[25](x)
>>> list(unresolved(small, both))
[(70, 121)]
>>> list(unresolved(small, both, lambda x: record(x, rows).entry))
[]
>>> for x in (70, 121):
...     r = record(x, rows)
...     print(x, r.entry, r.diagonal)
70 (3, 2, 2, 2, 1, 1) (4, 3, 3, 3, 2, 2)
121 (3, 2, 2, 2, 1, 1) (6, 5, 5, 5, 3, 3)

```

### Each pair has a unique answer and the triple has none

Three separately archived reports claim to describe the same run.
Check the full inverses, without imposing the experimental upper cutoff.

```pycon
>>> claims = {3: Q(1, 72), 5: Q(1, 120), 9: Q(1, 216)}
>>> [recover(n, q) for n, q in claims.items()]
[[920, 930], [904, 930], [904, 920]]
>>> [joint_ties(dict(s)) for s in combinations(claims.items(), 2)]
[[930], [920], [904]]
>>> joint_ties(claims)
[]

```

All three scaled roots equal $1/24$. Row 45, the virtual row, allows
only 904. Its remainder 4 passes the bound for rows 5 and 9 but fails
once row 3 joins. This is an existence failure even though each pair
looks conclusive. In general, if two reports pin down one state, checking
each other report with **that same pair** is sufficient. Every successful
triple through the pair must use the pinned state.

## What generalizes?

[Two lattices for the same observation](observation-lattices.md)
derives the unresolved pair count from canonical quotient ranks and
volumes. It also distinguishes a sum of recoverable functions from
a joint measurement and proves why adaptivity cannot improve the
optimal fixed cost for additive observations on a whole lattice.

[How much of the target can the translates miss?](overlap-audit.md)
checks both proposed simplifications in the shortened Alpöge–Claude
argument against the pinned source. Keeping the two original error
bounds separate gives a smaller missing share under the stated inputs.
Counting nonzero kernel vectors gives a bound for each nullity threshold.
The sieve examples do not establish the analytic inputs or RH.

## Reproduce the checks

```bash
python -m lattice_filtration_equations.cutoff_recovery
python -m unittest discover -s tests -p test_cutoff_recovery.py -v
python -m doctest -v doc/cutoff-recovery.md doc/observation-lattices.md doc/overlap-audit.md
lake build
lake env leanchecker -v LatticeFiltration.TiedRoots.Harmonic LatticeFiltration.ObservationRecovery LatticeFiltration.RootCollisions
```

The million-cutoff loop above is optional. The tests scan to 174151 and
check the counterexample by a separate direct sum. The [Lean guide](../lean/README.md#ccxxi--cutoff-recovery)
lists the exact formal statements. In particular the two-query theorem
assumes a supplied least candidate. The earlier finite inverse gives
a way to find it. The Python search and the numerical census have
independent tests.

[CCXXII](short-separators.md) gives shorter second rows, a bound on
unresolved pairs and new finite checks for 5 and 9.

[Next experiments](continuation-prompt.md#cutoff-recovery)
