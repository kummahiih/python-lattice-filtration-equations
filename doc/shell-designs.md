# CLXXXII — The fewest readings for one unknown error

For arbitrary signed integer weights on the $2n$ points $\pm e_j$,
the minimum number of signed complex quarter-turn readings that
correct one substitution is

```math
m_{\mathrm{min}}=\max(6,n+2).
```

The two lower bounds have different origins. After any two losses
each channel needs at least $n$ rows. Also **each axis** must occur
at least three times in each channel. Otherwise two losses could
remove it from one channel. The supports are complementary, giving
the bound of six even in one dimension.

[Decoder](shell-correction.md) · [Implementation](../src/lattice_filtration_equations/shell_designs.py) ·
[Tests](../tests/test_shell_designs.py) · [Sources](theta-source-index.md#correcting-one-reading)

Run `python -m lattice_filtration_equations.shell_designs`.

## Small dimensions

For one axis repeat each of the two channels three times. For two
axes use real supports $123$ and $345$ on six positions numbered
from one. The imaginary supports are $456$ and $126$. In either
channel the two columns have one common position and two exclusive
positions each. After any two losses both survive, with at least one
exclusive position left. A two-row minor has absolute value one.
For three axes [the integral construction](integral-samples.md)
also fits in six readings.

```pycon
>>> from lattice_filtration_equations.shell_designs import shortest, family_certificate
>>> from lattice_filtration_equations.shell_correction import pair_excess
>>> for n in range(1, 5):
...     p = shortest(n)
...     print(n, len(p), sorted(set(pair_excess(p).values())))
1 6 [1]
2 6 [1]
3 6 [1]
4 6 [1, 3, 4]
>>> shortest(4)
((0, 0, 0, 1), (0, 2, 1, 0), (0, 1, 2, 2), (1, 0, 1, 1), (1, 1, 0, 3), (1, 3, 3, 0))

```

The remaining proof gives explicit lists of length $n+2$ for every
$n\ge4$. Each entry is one of the four turns $0,1,2,3$ with respective
channel entries $(1,0),(0,1),(-1,0),(0,-1)$.

## How to verify infinitely many lengths with finite data

Take either channel $C$ of size $(n+2)$ by $n$ and full column rank.
Let $H$ have two independent rows spanning the left kernel over the
rationals. The columns of $H$ are labels in the plane.

**Test.** All two-row deletions preserve rank exactly when every
pair of labels has nonzero determinant. Indeed the column space of
$C$ equals the kernel of $H$. A failure after deleting $i,j$ is a
nonzero vector in this space supported on those two positions.
That is precisely a dependence of labels $i,j$. The test also
detects a single zero label.

### Five initial lists

Each string is one row of quarter turns. The first two lists cover
four and five axes. The last three start the induction, covering the
three residue classes modulo three.

```text
 6   0001 0210 0122 1011 1103 1330
 7   23333 01030 21310 13220 00120 10333 30203
 8   011020 101221 103302 100230 013120 102100 100333 011331
 9   1022133 0130330 1033012 1033231 1020300 0103101 0101310 0111012 1021222
10   01333121 10222120 10330010 10022011 10030022
     10021033 10103211 01021102 01231010 10111322
```

For a reproducible check, partition each channel into its first
$n$ rows $D$ and last two rows $E$. Use
$H=(-ED^{-1}\mid I_2)$ multiplied by the least common denominator
of its entries. The table gives both determinants of $D$ and the
smallest absolute pair determinant of the resulting labels in each
channel. All are nonzero.

| Initial length | Real determinant | Imaginary determinant | Real minimum | Imaginary minimum |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 3 | 1 | 3 | 1 |
| 7 | 1 | 2 | 1 | 2 |
| 8 | −7 | −5 | 7 | 5 |
| 9 | −10 | −18 | 10 | 18 |
| 10 | 12 | 6 | 12 | 6 |

### Add three axes and three readings

Write $J$ for a block of ones of the indicated size. From channels
$A,B$ form

```math
A'=\begin{pmatrix}A&X\cr0&I_3\end{pmatrix},
\qquad B'=\begin{pmatrix}B&Y\cr J&J-I_3\end{pmatrix}.
```

The bottom three rows therefore use turn 1 in every old column and
end in `011`, `101`, `110`. The blocks $X,Y$ are the channels of
the following three-turn suffixes on the old rows.

* On the original rows read one instruction digit per row from
  the table. Digits 0 through 5 mean `013`, `301`, `130`, `031`,
  `103`, `310`, respectively. Use the first string once and the
  second string in every later extension.
* When a previous triple exists, its three most recently appended
  rows receive `103`, `013`, `002`, respectively. All other rows
  added since the initial list receive `000`.

| Initial length | First extension | Every later extension |
| ---: | --- | --- |
| 8 | `32134510` | `34141025` |
| 9 | `003504135` | `050124124` |
| 10 | `0250531524` | `1415032521` |

Every row of $Y$ sums to zero. The first block matrix has full
column rank by its bottom identity. For the second, $J-I_3$ is
invertible and its inverse takes the ones vector to half itself.
Eliminating the bottom of the old columns therefore leaves $B$
unchanged at the top. Both ranks grow by three.

The two check matrices extend by the exact formulas

```math
H'_A=(H_A\mid -H_AX),\qquad H'_B=(H_B\mid H_BY).
```

Indeed $YJ=0$ so multiplication gives zero in both cases. The
original columns preserve row independence. It remains to rule out
coincident label directions.

### The three affine families

For each channel let $P$ and $Q$ denote the triples obtained by
applying the extension formula to **only the original rows** with
the first and second instructions, respectively. Both triples sum
to zero. For the real channel every original suffix contains one
positive real entry. The first two original real columns sum to
the all-ones vector for each of the three starting lists, so its
check matrix kills this sum. The imaginary row sums already vanish.

Every older triple with suffixes `000` contributes zero by its zero
sum. For the latest triple with labels $x,y,z$ summing to zero the
contributions are

```math
(-(y+z),-(x+z),z)=(x,y,z),\qquad
(x,y,-x-y)=(x,y,z)
```

in the real and imaginary channels respectively. Thus the new
triples, starting at $t=0$, are exactly $P+tQ$. This also proves
the zero sum at every step.

```pycon
>>> labels, p, q = family_certificate(8, False)
>>> p, q
(((11, -12), (-10, 16), (-1, -4)), ((4, -5), (3, 12), (-7, -7)))

```

Here is the finite test used for each channel. Write $[x,y]$ for
the two-column determinant.

1. For a fixed slot $i$ check $[P_i,Q_i]\ne0$. At two different
   times the determinant is this nonzero value times the difference
   of times.
2. Against every original label $v$ form $a=[P_i,v]$ and $b=[Q_i,v]$.
   Require $a\ne0$. For opposite signs, also require that $b$ does
   not divide $a$. These are exactly the conditions for
   $a+tb\ne0$ at every nonnegative integer $t$.
3. For $i\lt j$ form the four coefficients below. The constant
   is nonzero and the other three are zero or of the same sign as
   the constant. This suffices even for nonnegative real times.

```math
[P_i+tQ_i,P_j+uQ_j]=
[P_i,P_j]+t[Q_i,P_j]+u[P_i,Q_j]+tu[Q_i,Q_j].
```

For example, the first two slots of the eight-row real case give
$56+14t+168u+63tu$. The following check repeats the finite arithmetic
on **every** initial channel using the same three tests. The last
column counts comparisons in step 2 where opposite signs actually
require the divisibility test. None has an integral root.

```pycon
>>> def area(x, y):
...     return x[0]*y[1]-x[1]*y[0]
>>> for size in (8, 9, 10):
...     for imag in (False, True):
...         old, p, q = family_certificate(size, imag)
...         count = sum(area(x,v)*area(y,v) < 0 for x,y in zip(p,q) for v in old)
...         print(size, 'B' if imag else 'A', tuple(map(area, p, q)), count)
8 A (-7, -168, -21) 4
8 B (-45, 110, 25) 2
9 A (-90, -60, -10) 4
9 B (-54, -36, -1350) 2
10 A (-600, 360, 24) 7
10 B (-216, -228, 12) 2

```

This proves the upper bound for every $n$. The finite input was
found by searching signed matrices. Verifying it requires only the
displayed construction and the determinant checks. [Lean](../lean/ShellCorrection.lean)
checks scalar propagation and determinant identities. The seed data,
rank arguments and finite comparisons are separate.

## Divisibility at the shortest length

For $n\ge4$ retain the length $m=n+2$. If every surviving determinant
in one channel were coprime to a prime $p$, the same argument over the
field of $p$ elements would require $m$ distinct lines in a plane.
There are just $p+1$, by normalizing the first nonzero coordinate.
Thus for **every prime** $p\le n$ some pair of losses incurs an
excess divisible by $p$. Different primes may require different pairs.

**Four axes force a factor of four.** In six readings each column
uses each channel exactly three times. Modulo two,
$B=(I+J)A$ because every real column has odd weight.
Here $I+J$ is its own inverse. If one channel has deficient binary
rank, both do. Otherwise take two rows of binary checks for $A$.
Six columns take at most four values, so some two coincide. The sum
of those two coordinate vectors is in the image of $A$ modulo two.
It has even weight, so $I+J$ fixes it. It is also in the image of
$B$. Losing those positions makes both retained determinants even.
The displayed six-row design attains worst excess four.

### All six-reading profiles in four dimensions

Each real column has a three-element support among six positions.
Two supports cannot coincide, since deleting two of their common
positions would leave proportional columns. Sort the four distinct
supports to remove axis order. For each column in **each channel**
normalize its first nonzero sign to positive. This leaves four sign
choices per column per channel, all allowed by the phase table.

There are $\binom{20}{4}=4845$ support choices in 21 orbits under
permutations of the six readings. For each representative compute
the fifteen absolute determinants for each of the $4^4$ sign choices
per channel. Discard singular profiles. Multiply the two lists
**position by position before sorting** and restore the orbit size.
The counts keep reading positions labelled.

```pycon
>>> from lattice_filtration_equations.shell_designs import four_axis_profiles
>>> from collections import Counter
>>> orbits, profiles = four_axis_profiles()
>>> orbits, sum(profiles.values())
(21, 860160)
>>> for profile, count in sorted(profiles.items()):
...     print(count, sorted(Counter(profile).items()))
491520 [(1, 6), (3, 6), (4, 3)]
368640 [(1, 6), (3, 4), (4, 3), (5, 2)]

```

In particular every successful design in this census has three
loss pairs of excess four and six with the least index. A seventh
reading permits the least index after **every** pair, as shown
[next](integral-samples.md).
