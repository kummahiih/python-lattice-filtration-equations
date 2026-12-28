# Can a bounded tied row identify one endpoint?

[CCXXIII](primitive-slopes.md) · [Earlier finite-menu theorem](observation-decisions.md#when-does-a-finite-menu-exist)

Write $N=6k+r\ge9$ with $0\le r\le2$. Call an odd row $j\ge5$
**useful at $N$** if it is live, $\lfloor N/j\rfloor$ is even and
$j\nmid3k$. A live even quotient gives $j\le N/2$. This makes the
row live on the whole row-3 fiber, since its largest index is less
than $3/2$ times its least index by [CCXXI](cutoff-recovery.md#a-second-row-that-always-works).
The [one-block criterion](primitive-slopes.md#2-every-live-second-row)
then shows that the row identifies $N$ uniquely. The tie is required
only at $N$. The definition excludes the case where $N$ is the
only candidate in the divisible block.

**Theorem.** Take any family of such endpoints, for example all
members of all ambiguous row-3 fibers. A finite menu contains a useful
row at every endpoint if and only if some odd $M\ge3$ avoids all
three conditions below throughout the family.

| Obstruction | Remainders where it applies |
| --- | --- |
| $M\mid k$ | 0, 1, 2 |
| $M\mid k+1$ | 1, 2 |
| $M\mid 2k-1$ | 0, 1 |

**Necessity.** Let $M$ be an odd multiple of all menu rows.
In the first case every row divides $3k$. In the second,
$N=6(k+1)-(6-r)$ is an even multiple of each row minus 4 or 5.
In the third, $N=3(2k-1)+(3+r)$ is an odd multiple plus 3 or 4.
Both give odd quotients at every live menu row.

**Sufficiency.** Enlarge the omitted modulus by an odd multiple
so $105\mid M$. Choose the least $a\ge0$ with
$15\cdot3^a\gt M/5+3$ and put $H=3^a M$. Try rows 5, 7 and

```math
j=3m/d,\qquad
m\in\lbrace15\cdot3^i,M\cdot3^i:0\le i\le a\rbrace,
\qquad d\in\lbrace1,3,5\rbrace.
```

For $N\ge3H$ all these rows are live. We show that **failure of
every row is exactly the table with $H$ in place of $M$**. Each
condition for $H$ suffices for failure by the necessity proof, since
every row divides $3H$ and $H$ is a multiple of 35.

For the other direction, suppose all fail. For odd $n\ge3$ write
$A_n=(-k\bmod n)$ in $[0,n)$. Row $3n$ fails precisely when
$0\le A_n\le(n-1)/2$. Indeed zero gives divisibility. Otherwise
$k\bmod n=n-A_n$ and the remainder of $N$ modulo $6n$ is
$6(n-A_n)+r$. This is at least $3n$ precisely in the stated range.

Fix one of the displayed $m$ and put $u=A_m/m$. The three failures
say that the fractional parts of $u,3u,5u$ are all in $[0,1/2)$.
The first two place $u$ in $[0,1/6)$ or $[1/3,1/2)$. The last
narrows these to $[0,1/10)$ and $[2/5,1/2)$ respectively. Therefore
the signed representative $c_m$ of $-2k$ given by $2A_m$ in the first
case and $2A_m-m$ in the second satisfies $|c_m|\le m/5$.

Whenever $m,3m$ occur in one list, $c_{3m}-c_m$ is a multiple of
$m$ with absolute value at most $4m/5$. Hence it vanishes. At
$m=15$ the possible $A_m$ are $0,1,6,7$, giving
$c_m=0,2,-3,-1$. At the tops of the two lists we have

```math
c_H=c_M,\qquad c_{15\cdot3^a}=c_{15},\qquad
c_H\equiv c_{15\cdot3^a}\pmod{15\cdot3^a}.
```

Their difference is at most $M/5+3$ in absolute value, strictly
less than the modulus. Thus $c_H$ is one of those same four integers.

- Zero gives $H\mid k$.
- For $c_H=2$ we have $H\mid k+1$. If $r=0$, then
  $N\bmod10=4$ and $5\nmid3k$, so row 5 works.
- For $c_H=-1$ we have $H\mid2k-1$. If $r=2$, then
  $N\bmod10=0$ and $5\nmid3k$, so row 5 works.
- For $c_H=-3$ we have $H\mid2k-3$. Then $N\bmod14=2+r$
  and $7\nmid3k$, so row 7 always works.

This proves the exact failure criterion. Since $M\mid H$, the
assumed omissions exclude every failure. For the finite prefix
$N\lt3H$ we can add all odd rows from 5 through $3H$. When
$N\ge24$ there are at least two odd integers in $(N/3,N/2]$.
Each has quotient two. A divisor of $3k$ there must equal $3k$,
so at least one works. For 12–14 use 5, and for 18–20 use 7.
These exhaust the smaller tied cutoffs from 9.

**Exact check.** With $M=105$ we get $a=1$ and $H=315$.
Check one full period at each remainder, testing the quotient and
divisibility directly.

```pycon
>>> rows = {5, 7} | {3*m//d for m in (15, 45, 105, 315) for d in (1, 3, 5)}
>>> def failures(r):
...     return [k % 315 for k in range(315, 630)
...             if not any((6*k+r)//j % 2 == 0 and 3*k % j for j in rows)]
>>> [failures(r) for r in range(3)]
[[0, 158], [0, 158, 314], [0, 314]]

```

**Scope.** The row can depend on the unknown endpoint. A strategy
choosing after just the first reading must deal with every candidate
at once. Even a tied separator on a whole fiber may leave one candidate
in its divisible block. Nevertheless, a finite menu of whole-fiber
tied separators must avoid the two shifted obstructions for some
common modulus, since those force every menu row to be untied at
the offending candidate.
