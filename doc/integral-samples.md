# CLXXXIII — Correcting one reading with the least integral index

On four axes, [six readings](shell-designs.md) correct one substitution.
A seventh buys a stronger property. After **any two losses** the real
and imaginary rows each still generate the whole integer lattice of
rank four. Only the original parity condition on sums and differences
remains.

For $n\ge1$ the minimum number of readings with this property is
the **least integer** $m$ satisfying

```math
m\ge6,\qquad m\ge n+2,\qquad m\le 2^{m-n}-1.
```

In particular the binary Hamming bound and the six-position support
bound are jointly attainable, even with complementary signed channels
over the integers. This is a construction in the [quarter-turn
model](quarter-shell.md). No priority claim is made.

| Axes | Correction | Correction with least index | Extra readings |
| ---: | ---: | ---: | ---: |
| 1–3 | 6 | 6 | 0 |
| 4 | 6 | 7 | 1 |
| 5–11 | $n+2$ | $n+4$ | 2 |
| 12–26 | $n+2$ | $n+5$ | 3 |
| 27–57 | $n+2$ | $n+6$ | 4 |

[Implementation](../src/lattice_filtration_equations/integral_samples.py) ·
[Tests](../tests/test_integral_samples.py) ·
[Sources](theta-source-index.md#correcting-one-reading)

Run `python -m lattice_filtration_equations.integral_samples`.

## A four-axis repair

Each position has a distinct nonzero three-bit label in either
channel. We use the low bit for the first check. The error below
adds 12 and subtracts 14 at position two, counting from zero.
**Both changes vanish modulo two.** We evaluate the checks over
the integers and use the pattern of nonzero entries to locate the
changed position.

```pycon
>>> from lattice_filtration_equations.integral_samples import (
...     minimum, parity_schedule, check_labels, syndrome_repair)
>>> from lattice_filtration_equations.shell_correction import pair_excess
>>> rows = parity_schedule(4)
>>> rows
((0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0), (0, 1, 1, 3), (0, 0, 3, 0), (0, 0, 0, 3))
>>> check_labels(rows)
((7, 6, 3, 5, 1, 2, 4), (7, 6, 3, 5, 1, 2, 4))
>>> len(pair_excess(rows)), set(pair_excess(rows).values())
(21, {1})
>>> obs = ((21, -8), (10, -5), (18, -29), (7, -8), (8, -1), (25, -2), (24, 5))
>>> w, z, changed = syndrome_repair(rows, obs)
>>> w, changed, z[2]
((3, 1, 4, 1, 5, 9, 2, 6), (2,), (6, -15))

```

The real and imaginary residuals are $(12,12,0)$ and $(-14,14,0)$.
Both have support label three. The signs in the corresponding check
columns determine the two corrections. A change to just one component
leaves the other residual zero.

## Why the binary bound is necessary

Let $r=m-n$. Write $A,B$ for the two channel matrices. By the
[index formula](quarter-shell.md#the-exact-cost-of-a-schedule),
attaining saturation index $2^n$ after every pair of erasures is
equivalent to retaining the full row lattice in **each** channel
after every such pair.

Reduce one channel modulo two. Its image is a binary code of
dimension $n$ and length $m$. No nonzero codeword can be supported
on two or fewer positions, since losing those positions must preserve
rank. Take $r$ binary check rows spanning the left kernel. A zero
column or two equal columns would give a word of weight one or two.
Thus we need $m$ different nonzero labels of $r$ bits. This is the
classical distance-three bound. We apply it to a single channel.
Reducing the full weight map modulo two would identify the two
weights on each axis.

## When binary labels suffice over the integers

Suppose a channel has a unimodular top block $D$ of $n$ rows.
Multiply on the right by $D^{-1}$ to obtain the systematic matrix
and its check matrix

```math
G=\begin{pmatrix} I_n\cr P\end{pmatrix},
\qquad H=(-P\mid I_r),\qquad HG=0.
```

Suppose $P$ has entries $0,1,-1$ and the binary supports of the
columns of $H$ are distinct and nonzero. Any two columns then have
a two-row minor of absolute value one. Choose a row in one support
outside the other, followed by any row in that other support. Exchange
the columns first if necessary. The resulting block is triangular
with signed units on the diagonal.

Consequently the surviving entries of a codeword determine its two
missing entries by **integer linear combinations** using the two
selected check equations. This is an integral left inverse for the
surviving matrix, since the first $n$ restored entries recover the
input in systematic coordinates. The rows therefore generate the
full integer lattice. See the [Lean triangular lemma](../lean/ShellCorrection.lean).
A binary rank test by itself only excludes an even index. The signed
unit hypothesis is the step that rules out every odd obstruction.

For $n=1,2$ use the [six-row designs](shell-designs.md#small-dimensions).
They already have a surviving unit minor in either channel. The
remaining construction assumes $n\ge3$.

## Choose the labels

Use integers to encode bit strings and write $\oplus$ for bitwise
exclusive or. Start with all nonzero $r$-bit strings. Reserve the $r$
unit strings for the last $r$ check columns. We need $n$ additional
labels, including two distinguished ones called $p,q$. Write

```math
F=2^r-1,\qquad d=F-m.
```

Here $r\ge3$. When $r=3$ we need only $d=1,0$ for three and four
axes. For $r\ge4$, minimality gives $m-1\ge 2^{r-1}$, hence
$d\le 2^{r-1}-2$.

### Ordinary shortening

For $d\ne1$, use $p=F$, $q=F-1$. If $d$ is odd omit $3,5,6$ first.
Fill any remaining omissions with disjoint pairs $v,v+1$ for even
$v$ of weight at least two, avoiding the distinguished and already
omitted labels. Take the smallest eligible pairs first.

There are $2^{r-1}-r-1$ pairs before the optional triple. Indeed the
high $r-1$ bits must omit zero, the $r-1$ unit strings and the string
of all ones. For $r\ge4$ this gives at least $2^{r-2}-1$ pairs
because $2^{r-2}\ge r$. The triple uses up just the pair starting
at six. An odd gap leaves at most $2^{r-2}-3$ pairs to fill.
At $r=3$ this case needs no omissions.

Let $D_1,\ldots,D_{n-2}$ be the other retained nonunit labels.
Their XOR has every high bit set. To see it, the XOR of all nonzero
labels vanishes, and that of the unit strings is $F$. Each omitted
pair and the pair $p,q$ have XOR one. The omitted triple has XOR
zero. Thus only the low bit is undetermined. Assign all $D_j$ to
the first distinguished column.

### The gap of one

For $d=1$, take $p=F-1$, $q=F-2$ and omit the single label three.
Since $p\oplus q=3$, the XOR of the other retained nonunit labels
is now $F$. The first two distinguished labels each miss just one
of the two low bits.

* When $D_j$ has just one of these low bits, assign it to the
  distinguished column containing that bit.
* When both are set, alternate assignments between the two columns.
  When neither is set, use the first.

This small change handles the one omitted label without sacrificing
a pivot. In every case write $g_j$ for the chosen column, 1 or 2.

```pycon
>>> for n in (3, 4, 5, 10, 11, 12):
...     a, b = check_labels(parity_schedule(n))
...     print(n, minimum(n), len(a), a[:2], b[:2], a[2:] == b[2:])
3 6 6 (6, 5) (5, 6) True
4 6 7 (7, 6) (7, 6) True
5 7 9 (15, 14) (14, 15) True
10 12 14 (14, 13) (13, 14) True
11 13 15 (15, 14) (15, 14) True
12 14 17 (31, 30) (30, 31) True

```

## Build both channels at once

Take the real top block $U$ with columns
$e_1,e_2,e_{j+2}+e_{g_j}$ for $1\le j\le n-2$, listing the first
two columns just once. It is unit triangular. The imaginary top
block is its zero-one complement $V$. Put $L=e_1^T+e_2^T$ and let
$\mathbf1$ be the column of ones. Since $LU$ is all ones,

```math
V=(\mathbf1 L-I)U,\qquad (\mathbf1 L-I)^2=I.
```

So both top blocks are unimodular. The rest of the proof specifies
one bottom row for each bit position.

### Real entries

Let $a_1,a_2$ be the bits of $p,q$ and $t_j$ the bit of $D_j$ in
this position. Begin the real row with $a_1,a_2$. Its remaining
entries are $a_{g_j}\oplus t_j$. On multiplying the row by $U^{-1}$
these become $(a_{g_j}\oplus t_j)-a_{g_j}$. They are zero or signed
units with support bits $t_j$. Thus the real systematic block has
precisely the prescribed labels.

### Imaginary signs

Start the imaginary row with $b_i=1-a_i$ for $i=1,2$. Set $c_j=0$
when $t_j=0$ and otherwise choose $c_j$ equal to $1$ or $-1$.
Use $b_{g_j}-c_j$ as the actual imaginary entry in position $j+2$.
For active bits with $b_{g_j}=1$ we must use $c_j=1$. The other
active signs are free. This gives complementary supports in the
original rows.

If $N$ labels $D_j$ are active in this bit, choose exactly
$\lfloor N/2\rfloor$ of the free signs negative. There are enough
free signs. In the ordinary case $a_1=1$ throughout and all labels
use column one. In the one-gap case a forced positive sign can
occur only among labels carrying **both** low bits. At most
$\lceil N/2\rceil$ are forced in either bit by the alternating
assignments. Thus $s=\sum_j c_j$ is zero for even $N$ and one for
odd $N$.

Multiplication of this imaginary row by $V^{-1}$ gives

```math
(b_2-s,\ b_1-s,\ c_1,\ldots,c_{n-2}).
```

Indeed multiplying back by the first two columns of $V$ returns
$b_1,b_2$. Each other column is its assigned distinguished column
minus the unit vector at the corresponding data coordinate.

All systematic entries are zero or signed units. Where both
distinguished bits are one, the XOR calculation gives $s=1$, so
both leading supports remain one. Where they differ, $s=0$ keeps
their order and $s=1$ exchanges them. There is only one differing
bit in the ordinary case. In the one-gap case both differing bits
have $s=1$. Hence the two labels are either preserved or exchanged
**as whole columns**. No other support changes. This proves that
both check matrices have the required distinct labels and completes
the upper bound.

## Decoding and limits

For a received channel vector $z$, compute the integer syndrome $Hz$.
A single change of size $e$ at position $i$ gives $eH_i$, where $H_i$
is the check column. If nonzero, its support identifies $i$ uniquely.
One signed unit entry gives $e$. Check the entire column multiple
before subtracting it. Zero syndrome requires no change in that
channel. Finally the two channels must refer to at most one common
site, and reconstructed pair sums and differences must agree in
parity. The implementation samples the recovered weights again.

```pycon
>>> from lattice_filtration_equations.shell_designs import shortest
>>> syndrome_repair(shortest(1), ((5, 0),)*3 + ((0, 2),)*3)
Traceback (most recent call last):
...
ValueError: Incompatible weight parities

```

The routine `check_labels` recognizes this sufficient class, using
the first independent rows if the leading block is singular. Failure
of that test alone says nothing definitive about a different schedule.
Use [the general decoder](shell-correction.md) for arbitrary lists
within its size bounds. The index here measures divisibility in the
saturation of each punctured image. It does not measure conditioning
or the probability of instrument errors.
