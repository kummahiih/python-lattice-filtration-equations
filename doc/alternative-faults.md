# CCVIII — Checksums when the reader does not know the fault type

**Intermediate research chapter · 23 December 2026**

A circular record can suffer **two damaged pages or three scattered
bit flips**. A page-sized burst may start at any bit, including near
the end of the record. The reader has the checksum but no indication
of which fault occurred. What should it store, and how should it choose
between two possible repairs?

For a record of five pages of 7 KiB each, these are exact storage
costs under the category-equation requirement. The first row assumes a
separate reliable indication of the fault type, free of charge.

| What the reader knows or must do | Trusted bits | Bytes after padding |
| --- | ---: | ---: |
| Fault type announced, same checksum for either | 245,760 | 30,720 |
| Unknown type, use two counts per group | 250,880 | 31,360 |
| Unknown type, require a unique closest word in Hamming distance | 254,863 | 31,858 |

The middle reader saves 498 bytes over the last one. The gap grows
linearly when all pages grow. [The general family](#the-price-of-an-unknown-fault-type)
also explains why testing each fault type separately misses an ambiguity.

[Run the example](../paper/sieve-certificates/alternative_example.py) ·
[Python implementation](../paper/sieve-certificates/checksum.py) ·
[Tests](../tests/test_switch_checksum.py) ·
[Independent audit and Lean lemmas](https://github.com/kummahiih/exact-cutoff-classification/tree/73dbc9597c048440e70ff5265b3ea96cb16b3a49) ·
[Research neighbors](../neighbors.md#burst-or-scattered-errors)

## What is trusted and what the equation checks

Use a binary record of $c\ge1$ bits in cyclic order. Keep its length,
orientation, layout, fault budgets and $r$ checksum bits reliable and
separate. Only the record may be damaged. This is a model of accidental
errors. It offers no authentication.

For **each fixed tag** one ordinary category equation must accept
exactly its original records on the raw input bits. There are no
auxiliary bits or preprocessing of a candidate before evaluating that
equation. The decoder uses the fault promise to choose one of its roots.
Here is the connection with [CCIV](category-equation-roots.md) and
[CCV](component-roots.md).

1. A port of the term sees at most one bit and an arrow at most two.
   Among three roots, one agrees with their majority on any chosen
   pair of bits. The majority therefore satisfies the entire equation.
2. Within one tag class link varying coordinates whose XOR is constant.
   Each linked class occurs as the **whole** difference of a pair of
   roots. To see this, minimize the difference support of two roots
   disagreeing at one chosen coordinate. Voting with a third root
   copies its values on the difference and leaves all other positions
   alone. Any mixed choice would give a smaller pair differing at the
   chosen coordinate. Thus all positions of the difference are linked,
   and all linked positions must differ.
3. If at most $g$ such disjoint differences fit, a class has at most
   $2^g$ rows. Covering the entire cube requires $r\ge c-g$. Conversely
   for disjoint safe groups, store the XOR of each nonleader with its
   leader and copy uncovered bits. Set leaders to zero to obtain the
   reference $A$ from the tag. A row is a root exactly when its change
   set from $A$ is a union of whole groups. The [ordinary term](circular-checksums.md#what-the-equation-sees)
   forbids transitions around a cycle in each group and fixes the
   literal bits. This realizes $c-g$ trusted bits.

Each group of size $s$ gives a switch vector with $s$ entries of
magnitude one. With $g$ equal disjoint groups the difference lattice
has Gram matrix $sI_g$. We optimize over all permitted tag partitions,
including nonlinear ones. [CCVII, Theorem 4](circular-checksums.md#the-circular-classification)
characterizes exactly when this model attains the lower bound from
deleting damaged positions. The decoder below only needs the reference
and the supports of these basis vectors.

## Two counts can settle a Hamming tie

Use two windows of length three or three arbitrary flips. The mask
`CC 00` changes bits 0, 1, 4 and 5, with the most significant bit first.
Run from the repository root with the package installed for the last step.

```pycon
>>> from runpy import run_path
>>> api = run_path("paper/sieve-certificates/checksum.py")
>>> profiles = [(2, 0), (0, 3)]
>>> plan = api["correct_alternatives"](16, 3, profiles)
>>> layout = plan.layout
>>> sent, received = bytes.fromhex("A6 3C"), bytes.fromhex("6A 3C")
>>> tag = layout.tag(sent)
>>> layout.redundancy, tag.hex(" "), layout.check(received, tag)
(14, '4c ec', False)
>>> layout.groups[0], plan.core_size
((1, 4, 7, 11, 14, 0, 5, 10), 5)
>>> layout.nearest(received, tag)[1:]
(4, 2)
>>> repaired = plan.decode(received, tag)
>>> repaired.hex(" ")
'a6 3c'
>>> api["nearest_alternatives"](16, 3, profiles).redundancy
15
>>> from lattice_filtration_equations.semantics import context_equal
>>> frame, evaluate = layout.equation(tag)
>>> def root(data):
...     return context_equal(evaluate(layout.selection(data)), frame.C())
>>> root(received), root(repaired)
(False, True)

```

The first five positions in this group form its **core**. A window
hits at most one core position and at most two positions in the group.
Against the true word the two counts are two core changes and four
total changes. The opposite switch would require **three** core changes
and **four** total changes. Two windows cannot do the first and three
flips cannot do the second. Counting all changes alone leaves a tie.

## The exact cost for a list of alternatives

Fix a common maximum window width $0\le B\le c$. Each entry $(q_i,t_i)$
in a nonempty list of $p$ alternatives permits changes on any subset
of $q_i$ circular windows of width $B$ plus $t_i$ arbitrary positions.
An event obeys at least one entry. Windows can overlap. Independently
the reader may be told to ignore an erased set covered by $e$ windows
and $u$ arbitrary positions. All budgets are nonnegative integers.

Write $R(Q,T)$ for the [detection cost in CCVII, Theorem 1](circular-checksums.md#exact-tag-length-for-simultaneous-faults).
If $QB+T\ge c$ then $R=c$. Otherwise put

```math
h(Q,T)=\left\lceil\frac{(T+1)B}{c-QB}\right\rceil,\quad
s(Q,T)=1+T+Qh(Q,T),\quad R(Q,T)=c-\lfloor c/s(Q,T)\rfloor .
```

Here $s(Q,T)$ is the least size of a group that cannot be covered
by those windows and extra positions.

**Theorem 1 (unknown type).** The minimum trusted length is

```math
r_*=\max_{i,j} R(q_i+q_j+e,\ t_i+t_j+u).
```

The maximum includes equal and distinct entries. If the actual entry
is announced before decoding, only the diagonal $i=j$ is needed.

**Proof.** Two same-tag rows can yield the same observation precisely
when their difference is covered by the erased set and two possible
error supports. Take the union to prove necessity. Conversely split a
cover into the common erasures and the two senders' allowed windows
and extras. Assign each differing bit to just one part that covers
it. Erase the first part. On each remaining assigned bit change the
designated sender to match the other. The observations coincide. With
an announced type both senders must obey the same entry.

Each pair thus requires detection against its sum. By [CCVII,
Theorem 3](circular-checksums.md#one-layout-for-a-fixed-storage-budget)
one layout attains every such detection guarantee at the largest
individual cost, since all spans agree. This proves the formula.
For a burst or random errors the cross condition already appears in
[Zhou, Lin and Abdel-Ghaffar, Section III](https://ita.ucsd.edu/workshop/14/files/paper/paper_1847.pdf).
The storage conclusion here uses the common layout and the equation
restriction. Different spans can break the common-layout argument.

### An explicit ambiguity on fifteen bits

Take $B=3$, no erasures and the two entries from the example.

| Faults being compared | Combined $(Q,T)$ | Smallest group | Required bits |
| --- | --- | ---: | ---: |
| Scattered with scattered | $(0,6)$ | 7 | 13 |
| Windows with windows | $(4,0)$ | 5 | 12 |
| Windows with scattered | $(2,3)$ | 8 | 14 |

Take the 13-bit layout that meets both diagonal requirements. Send
zero and flip positions 4, 10 and 13. Alternatively send the word
supported on the first group and flip 0, 1, 6 and 7, inside the two
windows starting at 0 and 6. The received bits and tags agree.

```pycon
>>> weak = api["budget_circular"](15, 3, 13)
>>> sorted(weak.groups[0])
[0, 1, 4, 6, 7, 10, 13]
>>> def mask(indices):
...     return sum(1 << (15-i) for i in indices)
>>> other = mask(weak.groups[0])
>>> weak.tag(bytes(2)) == weak.tag(other.to_bytes(2, "big"))
True
>>> mask([4, 10, 13]) == other ^ mask([0, 1, 6, 7])
True
>>> api["correct_alternatives"](15, 3, profiles).layout.redundancy
14

```

## The price of an unknown fault type

**Corollary.** For $q\ge2$ and $B\ge2$, take $c=(2q+1)B$ and allow
either $q$ bursts or $q+1$ scattered flips, with no erasures. The
three minimum lengths all have the form $c-\lfloor c/w\rfloor$.

| Decoder requirement | $w$ |
| --- | ---: |
| Type announced | $2q+3$ |
| Type unknown | $3q+2$ |
| Unique nearest in Hamming distance | $4q+1$ |

The diagonal sizes are $2q+1$ and $2q+3$. The mixed ceiling is
$\lceil(q+2)/(q+1)\rceil=2$, giving $3q+2$. These imply the first
two rows. For example $q=2$ and $B=56n$ cost an extra $5n$ bits when
the type is unknown. The opening table uses $q=2$ and $B=57344$.

For the third row take any linked group. It has at least $3q+2$
members by the mixed requirement. Divide the ring into $2q+1$
consecutive pages of length $B$. The $q$ densest pages contain at
least $2q$ members. Otherwise the last of those pages has at most one
and the total is at most $(2q-1)+(q+1)=3q$. Take a pair realizing the
group as its difference and flip those members in one endpoint. If
the group has size at most $4q$, the other endpoint is at least as
close. Thus unique nearest decoding needs groups of size at least
$4q+1$. The equally spaced layers of CCVII at that size have at
most two marks per window, so at most $2q$ changes occur in each
group, giving a strict majority. This proves the last row.

**A forced failure.** If $B$ is a multiple of $3q+2$, every optimal
unknown-type scheme has all switches of size $3q+2$ in every tag
class by the counting argument and exact divisibility. The densest
$q$ pages contain exactly $2q$ marks of a chosen switch. Any more
would leave at most $q+1$ outside, violating mixed safety. Flipping
these marks gives distance $2q$ to the truth and $q+2$ to the
opposite switch. All other switches are intact and independent.
For $q=2$ this ties. For every $q\ge3$ the unique Hamming answer is
wrong, even though the next decoder recovers the word.

## A linear construction and decoder

The pair formula looks quadratic in $p$. One array indexed by possible
core counts suffices for both finding the worst pair and decoding.
If a diagonal satisfies $(2q_i+e)B+2t_i+u\ge c$, copy the record.
Otherwise no pair saturates, by averaging. If $B=0$ use disjoint
groups of size $2\max_i t_i+u+1$ and vote on survivors. In what
follows $B\gt0$ and all pairs are nonsaturated.

### Find the largest required group

Set

```math
H=\max_i h(2q_i+e,2t_i+u),\qquad k=H-1,\qquad
m=\lfloor kc/B\rfloor,\qquad M=\lfloor Hc/B\rfloor .
```

For any integer $a\ge0$, the ceiling is at most $a$ precisely when

```math
1+T+aQ\le\lfloor ac/B\rfloor .
```

This is a linear inequality in $Q,T$. Averaging the two diagonal
inequalities at $a=H$ proves that all mixed ceilings are at most
$H$. Define $A_i=t_i+kq_i$ and $F_i=t_i+Hq_i$. A pair reaches $H$
exactly when it fails the inequality at $k$, that is,

```math
A_i+A_j+ke+u\ge m .
```

Every lower ceiling requires at most $m$ positions. Every pair
reaching $H$ needs strictly more than $m$ and at most $M$. At least
one diagonal reaches $H$. Thus the largest required group size is

```math
s=1+u+He+\max_{A_i+A_j+ke+u\ge m}(F_i+F_j).
```

For $0\le x\le c$ store $L[x]=\max\lbrace F_j:A_j\ge x\rbrace$,
using $-1$ for an empty set. All scores fit because $1+2F_i+He+u\le M\le c$.
Place $F_j$ at index $A_j$, retaining the largest score at a repeated
index. Take suffix maxima from right to left. For each $i$ look up
$L[\max(0,m-ke-u-A_i)]$ and skip negative answers. This evaluates
the maximum in $O(c+p)$ operations.

### Decode without guessing any window starts

Use $g=\lfloor c/s\rfloor$ groups of **exactly** $s$ positions.
The slot construction of CCVII, Theorem 3 uses only $gs\le c$ and
therefore works without rounding $s$ up to $\lfloor c/g\rfloor$.
Write $v=s-m$.

- If $v\lt\lfloor c/B\rfloor$, then $\lfloor sB/c\rfloor=k$.
  The first $m$ positions of each group form a core. A window hits
  at most $k$ core marks and $H$ total marks per group.
- Otherwise use the equally spaced layers. A window hits at most
  $H$ marks since $s\le M$. In this case ignore the core.

XOR with the trusted reference. On one group let $N,P$ be surviving
core and total counts and $x,z$ the corresponding numbers of ones,
using $N=x=0$ if the core is ignored. For each candidate leader,
calculate the counts that would be wrong.

| Candidate | Core errors | Total errors | Keep if |
| --- | ---: | ---: | --- |
| Zero | $x$ | $z$ | $z\le L[x]$ |
| One | $N-x$ | $P-z$ | $P-z\le L[N-x]$ |

The true candidate passes because its entry $i$ allows at most $A_i$
core errors and $F_i$ total errors. If both passed, some $i,j$ would
explain the respective counts. Adding back erased positions gives

```math
m\le A_i+A_j+ke+u,\qquad s\le F_i+F_j+He+u
```

when the core is used. The first puts the pair at ceiling $H$, so
the second contradicts the choice of $s$. When the core is ignored
the second inequality still holds. A pair below $H$ would have

```math
F_i+F_j+He+u\lt m+(q_i+q_j+e)\le m+v=s
```

since $QB\lt c$ and $v\ge\lfloor c/B\rfloor$. A pair at $H$ is
already excluded. Therefore exactly one leader survives. Complement
the reference on groups with leader one and copy literal positions.

Outside the promise local choices can be inconsistent with any
single global fault type. The implementation raises `ValueError` on
a failed local choice. A returned word alone does not certify that
the promise held.

## Exact storage for a unique nearest word

Some readers can only minimize Hamming distance on surviving bits.
They need the original to be **strictly** closer than every other
root. Ties count as failures. Keep the same nonsaturated assumptions,
with $B\gt0$. The copy and zero-width cases above apply unchanged.

**Theorem 2.** For a candidate group size $w$ define

```math
\ell=\lfloor wB/c\rfloor,\quad d=w-\lfloor\ell c/B\rfloor,\quad
C_j(w)=j\ell+\min(j,d).
```

The least admissible size $w_*$ is the smallest positive $w\le c$
such that every entry $(q,t)$ satisfies

```math
w\gt C_q(w)+C_{q+e}(w)+2t+u .
```

The minimum tag length for strict nearest decoding is
$c-\lfloor c/w_*\rfloor$. Both the minimum and a layout can be
computed in $O(c+p)$ indexed word operations.

**Proof of the bound.** For $jB\lt c$, any $w$-set admits $j$ windows
covering at least $C_j(w)$ of its marks. Indeed if it did not, it would
be safe even with $w-C_j(w)$ further flips. This contradicts the
[capacity calculation in CCVII](circular-checksums.md#how-many-group-members-can-the-windows-cover),
where the largest possible extra budget is $w-C_j(w)-1$. Conversely
the common slots at size $w$ attain the upper bounds $C_j(w)$ for
all $j$ simultaneously, in $\lfloor c/w\rfloor$ disjoint groups.

On a pair differing on just the group, let $X$ count wrong surviving
marks and $Y$ erased marks. The opposite endpoint is farther exactly
when $2X+Y\lt w$. Write $2X+Y=X+(X+Y)$. On the common layout the
first term is at most $C_q(w)+t$ and the second at most
$C_{q+e}(w)+t+u$. The displayed strict inequality suffices for each
switch, hence for every nonempty union of switches.

For necessity take any linked group and choose $q+e$ windows hitting
at least $C_{q+e}(w)$ marks. Assign overlapping marks to just one
window each. Use the $q$ largest assigned counts for errors and the
rest for erasures. The $q$ largest sum to at least $C_q(w)$. Indeed
transferring one from a largest count to a smallest count when they
differ by at least two never increases the sum of the largest $q$.
After balancing the minimum total $C_{q+e}(w)$ the counts are $\ell$
with one more in $\min(q+e,d)$ places. Extra hits can only help.
With no windows both counts start at zero.

Now change up to $t$ further untouched marks and erase up to $u$
more. If the whole group becomes covered then $X+Y=w$ and strict
nearest already fails. Otherwise the two terms together reach at
least the right side of the proposed test. Every linked group must
therefore pass. The counting argument and matching layout prove the
minimum length.

### Search one interval of sizes

The diagonal with ceiling $H$ forces $w\gt m$ even for arbitrary
decoding. At $M$ the layers have at most $H$ marks per window and
$1+(2q+e)H+2t+u\le M$ for each entry, so $M$ works. Write $w=m+v$
for $1\le v\le M-m$. Throughout this range

```math
C_j(w)=jk+\min(j,v)\qquad (jB\lt c).
```

At an exact upper endpoint $wB=Hc$, both descriptions give $jH$
since $M-m\ge\lfloor c/B\rfloor$. For one entry put
$\lambda=m-(2q+e)k-2t-u$. The condition becomes

```math
\lambda\gt\min(v,q,2q+e-v).
```

If $\lambda\gt q$ nothing is excluded. Otherwise the excluded integers
are precisely the interval $[\lambda,2q+e-\lambda]$, clipped to the
search range. Mark each nonempty interval by adding one at its start
and subtracting one just after its end. The first zero in the running
sum gives the least admissible $v$. This proves the claimed time bound.

**Costs.** The two designs each take $O(c+p)$ time and space to
construct. With a trusted plan, tagging, checking and decoding each
take $O(c)$ time and space. This counts indexed bits, word-sized
arithmetic and at most $c$ erasure indices. It excludes the optional
eager evaluation of the category expression, whose intermediate
arrow relation can be quadratic. Budget numbers represented by longer
integers also incur their input and arithmetic costs.

## Checks and limits

Run from the repository root with the package installed.

```bash
python paper/sieve-certificates/alternative_example.py
python -m doctest doc/alternative-faults.md
python tests/test_switch_checksum.py
```

- The [independent verifier](https://github.com/kummahiih/exact-cutoff-classification/tree/73dbc9597c048440e70ff5265b3ea96cb16b3a49)
  constructs actual XOR ambiguity sets and enumerates disjoint
  packings for 52,448 lists with erasure choices through eight bits.
  `Alternatives.lean` proves the ceiling comparisons and the
  impossibility of two passing candidates under the stated count
  inequalities. It also supports [CCVII's equality argument](circular-checksums.md#the-circular-classification).
- The collection compares the fast design to all pairs in 2,500
  seeded cases and exercises the ordinary equation on the worked
  record. For strict nearest it compares actual surviving distances
  and exhaustive packing in 18,060 cases through seven bits. The
  infinite family is tested at $q=2$ through $8$.
- The counting step, slot construction, full decoding theorem and
  strict-nearest optimization are written proofs. The finite checks
  do not prove these statements, and Lean does not verify the Python
  implementation. Optimality is for the raw one-equation model with
  a common span. Different spans and unreliable tags are outside it.
  The [survey](../neighbors.md#burst-or-scattered-errors) leaves
  priority open.
