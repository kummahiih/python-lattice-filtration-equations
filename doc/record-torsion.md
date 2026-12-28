# When does a joint integer function split into pair functions?

[CCXXII](short-separators.md) ·
[CCXXIII](primitive-slopes.md) ·
[Observation lattices](observation-lattices.md) ·
[Python](../src/lattice_filtration_equations/record_torsion.py) ·
[Tests](../tests/test_record_torsion.py) ·
[Lean](../lean/LatticeFiltration/RecordTorsion.lean)

Suppose three instruments report $a,b,c$. We want three integer tables
whose entries add up to the answer on every possible triple.

```math
q(a,b,c)=u(a,b)+v(a,c)+w(b,c).
```

Keeping all the pairs always reveals the triple. **Adding** three
integer lookups imposes an extra condition. On the 24 triples below,
three times any target splits, but a single point indicator does not.
On 28 triples there can be two independent parity conditions. In fact
every finite abelian group occurs as the obstruction with just three
instruments, one of them ternary. With three instruments, even one binary
reading rules out torsion.

## A test for any finite support

Let $S$ be the set of distinct attained records of width $d\ge 2$.
A target on states must first be constant on each joint fiber. Give
the resulting functions on $S$ the unit coordinate metric, one unit
per distinct record. This ignores multiplicities of underlying states.

For each coordinate $i$ and each attained value $b$ after deleting
that coordinate, draw an edge from each matching record to $(i,b)$.
The deletion index matters even if two values happen to agree.
The category equation adds the stars
`C(joint) * C(*deletions)`. Read the zero-one adjacency matrix $A$
with records as rows. Its **column lattice** $M$ consists exactly of
the sums of integer functions of proper subrecords. Every shorter
subrecord factors through a deletion. No Gram regularizer enters $M$.

**Proposition.** Compute the free rank and nonunit Smith factors of
$Q=\mathbb Z^S/M$. To test $q$, append its column to $A$ and repeat.
If the free rank drops, no positive multiple of $q$ splits. Otherwise
the least positive multiple is the old product of nonunit factors
divided by the new product. In particular $q$ splits iff this is one.

Indeed the new quotient is $Q/\langle[q]\rangle$. The rank drops
precisely for a class of infinite order. For a finite class, dividing
by it preserves the free quotient and divides the torsion order by
the order of the class. Equivalently, given a Smith reduction
$UAV=D$, require each nonzero diagonal entry to divide the corresponding
coordinate of $Uq$ and each remaining coordinate to vanish. Solving
the diagonal equations and applying $V$ supplies the tables.

```pycon
>>> from itertools import product
>>> from math import prod
>>> from lattice_filtration_equations.record_torsion import (
...     SAME_GROUP, TREES, forest_ranks, least_multiple, quotient, signed_records)
>>> cube = list(product(range(2), repeat=3))
>>> quotient(cube), least_multiple(cube, prod) is None
((1, ()), True)
>>> quotient(cube[:-1])
(0, ())

```

The full cube has one alternating sum constraint. Deleting a corner
lets us choose the missing value to satisfy it.

**Topological interpretation.** Take one tagged vertex $(i,a)$ per
answer and span a simplex on the vertices of each record. The result
has dimension $d-1$. Order vertices by instrument. In the simplicial
coboundary from codimension one, all occurrences of the same deleted
face have the same sign $(-1)^i$ with zero-based numbering. Changing
column signs has no effect on the lattice. Hence $Q$ is exactly the
top integral cohomology. Its torsion has the same factors as that of
homology one dimension lower, by transposing the matrix and noting
that the quotient by the cycle group is free. This tests additive
representation of a target on attained records. Gluing compatible
partial assignments is a different question.

## Two ways to exclude odd torsion

**Binary reduction.** For support in two slices $S_0,S_1$ of the first
coordinate, pass to the difference $q(1,y)-q(0,y)$ on $S_0\cap S_1$.
This induces an isomorphism of the two quotients, reducing the width
by one. Every difference can be prescribed by setting slice zero to
zero. A proper sum gives a proper sum of differences because the
term missing the first coordinate cancels. Conversely, extend the
tables fitting the difference to slice one by zero on unobserved
subrecords and use zero on slice zero. After subtraction the two
residuals agree wherever both exist. One table missing the first
coordinate supplies this common residual on the union.

For three instruments the remaining problem is a bipartite graph
on the common support. On a spanning forest fit the two vertex
potentials successively. Every off-tree residual is a free integer
coordinate, as in [the cycle test](observation-lattices.md#an-integer-lattice-of-recoverable-functions).
The quotient therefore has no torsion. This also applies in higher
width if at most two instruments have more than two possible answers.

**Small fibers.** Suppose each attained deletion has at most two
extensions. Connect the two extensions of every doubleton. In $Q$,
adjacent coordinate units are negatives of each other and singleton
units vanish. A component containing a singleton contributes zero.
Otherwise a bipartite component gives one free generator by alternating
signs. An odd cycle leaves exactly one parity condition, since twice
the generator vanishes and the coordinate sum modulo two detects it.
Odd torsion thus needs a larger fiber as well as three nonbinary readings.

## One congruence of any order

Fix $m\ge 2$. Allow $a=0,1,2$ and let $b,c$ range over the residues
modulo $m$ and an extra symbol $\ast$. For each residue $i$ take these
eight records, with $j=i-1$ modulo $m$.

| Name | Triple | Sign |
| --- | --- | --- |
| $A_i$ | $(0,\ast,i)$ | $+$ |
| $B_i$ | $(2,\ast,i)$ | $-$ |
| $C_i$ | $(2,i,i)$ | $+$ |
| $D_i$ | $(1,i,i)$ | $-$ |
| $E_i$ | $(1,j,i)$ | $+$ |
| $F_i$ | $(0,j,i)$ | $-$ |
| $G_i$ | $(0,i,\ast)$ | $+$ |
| $H_i$ | $(2,i,\ast)$ | $-$ |

**Claim.** An integer table splits precisely when

```math
\sum_{x\in S} s_x q(x)\equiv 0\pmod m,
```

where $s_x$ is the displayed sign. In particular $Q$ is cyclic of
order $m$ and every point indicator generates it.

To see necessity, four pair fibers select all the $A$, $B$, $G$
or $H$ records respectively. Their signed sums are $m,-m,m,-m$.
Every other fiber is an opposite-sign pair. The first six records
for each $i$ form a cycle in the order displayed,
including the step back from $F_i$ to $A_i$. The remaining edges
are $G_iH_i$, $H_iC_i$, $G_iF_{i+1}$ and $D_iE_{i+1}$.
These account for every pair fiber. The graph of these opposite-sign
edges is connected. Consequently each coordinate unit equals its
sign times the unit at $A_0$ in the quotient. The first distinguished
fiber kills $m$ times that generator. The signed sum modulo $m$
proves it has exactly that order.

```pycon
>>> S = signed_records([(0, 0, 3)])
>>> len(S), quotient(S)
(24, (0, (3,)))
>>> mark = next(iter(S))
>>> least_multiple(S, lambda x: int(x == mark))
3
>>> least_multiple(S, lambda x: 3 * int(x == mark))
1

```

For $m=2$ this recovers the [sixteen triples](observation-lattices.md#three-observations-can-leave-an-index-of-two)
after relabeling. The tests check the bijection.

## How many triples are necessary?

**Original computer-assisted result.** For three readings, torsion first occurs
on 16 distinct triples. Torsion divisible in order by an odd prime
first occurs on 24. These minima concern the number of records,
allowing arbitrary finite alphabets. Here is the reduction used by
the [standalone census](../research/odd_minimum.py).

If a prime $p$ divides the torsion order, $A$ loses rank modulo $p$
by Smith reduction. Take a rational row basis and then a minimal
nonempty subset dependent modulo $p$. Deleting the unused columns
of zeros gives exactly the pair incidence on this smaller support.
The selected rows are independent over the rationals. Their modular
dependence has every coefficient nonzero by minimality. It follows
that every attained pair extends at least twice.

Write $a\le b\le c$ for the alphabet sizes on the smaller support
and $N$ for its size. Binary reduction gives $a\ge3$. At any fixed
answer, the other two readings form a nonempty simple bipartite graph
of minimum degree at least two on its used vertices. This needs at
least four records, so $4c\le N$. The graph $G$ of attained first
and second answers has $e\le N/2$ edges. It is connected, since
distinct components could share no pair label of any type and the
modular dependence would separate.

For each third answer $z$, let its slice in $G$ have $k_z$ edges
and $v_z$ used vertices. The slices must be distinct. Otherwise
take an even cycle in the repeated slice, put alternating coefficients
on that cycle and their negatives in the copy. This would give a
rational row dependence. We also have

```math
c\le\sum_z(k_z-v_z+1)\le e-a-b+1.
```

The left inequality follows from minimum degree two. For the right
one, the complex of attained triples is connected and has $a+b+c$
vertices and $e+\sum_z v_z$ edges. The boundaries of the $N$ triangles
are rationally independent by the column sign change above. Each is
in the graph cycle space of dimension $e+\sum_z v_z-(a+b+c)+1$.
Substitute $N=\sum_z k_z$.

**Exhaustive check through 23.** Sort the rows of the binary matrix
of $G$ as bit masks and keep the least sorted tuple over column
permutations. For each such pattern enumerate all subsets of its
edges that can be slices. Choose $c$ distinct slices in increasing
order, enforcing the displayed bound, the record budget and at least
two occurrences of each edge of $G$. No choice of a prime is needed.
Compute the column Hermite basis directly from the three pairs of
each record.

```bash
python research/odd_minimum.py
```

Of 297 candidates, 182 fail rational row independence. All 115 others
have index two, the smallest on 16 records. These counts include
possible isomorphic supports. As a positive control the same
enumeration for shape $(3,3,4)$ through 24 finds nine candidates of
size 24 and index three. The explicit signed examples give the
two upper bounds independently. The original lower bounds used this
finite enumeration. The next argument removes that dependence.

### Two minima without enumerating supports

Write $V=a+b+c$ and let $F$ count the attained pairs of all three
types. For a pair $e$ let $d_e$ count its extensions. Keep the
rationally independent rows with a full-support modular dependence
as above. The same cycle-space inequality gives

```math
F\ge N+V-1,\qquad
h=\sum_e(d_e-2)=3N-2F\le N-2(V-1).
```

Since $V\ge9$ and $h\ge0$, **16 records are necessary**.

For an odd prime, lift the coefficients to integers centered at zero
and take the oriented triangle boundary. This is a **nonzero cycle**
on the pair graph by rational independence and boundary cancellation
at vertices. It vanishes on every doubleton since the two lifts are
opposites. Thus $h\ge3$. When $h=3$ the three exceptional pairs
form a triangle, with three extensions each. If $a=3$, this triangle
is itself attained since the pair of the last two letters has all
three possible extensions. Subtracting a multiple of that triangle
would kill the boundary, contradicting rational independence.

Suppose $N\le23$. Then $V\le11$, so $a=3$. For $V=11$ we already
have $h\le3$. For $V=9$ the complete ternary support has rational
rank at most $27-9+1=19$ by its pair graph, again giving $h\le3$.
For $V=10$ the shape is $(3,3,4)$. The first two readings have at
most nine pairs, contributing at least $N-18$ to $h$, exactly its
upper bound. All other pairs are doubletons so $N$ is even.
Only $N=22$ remains.

Here $h=4$. The exceptional pairs must contain a cycle, hence are a
rectangle $T$ of four pairs of degree three. The four slices at the
last letter are simple 2-regular graphs inside the complete $3$ by
$3$ bipartite graph. Their lengths must be $4,6,6,6$. Write $U$ for
the first rectangle. The last three slices omit perfect matchings
whose summed indicators equal $1+1_U-1_T$, by counting extensions.
Each row and column sums to three, hence $U=T$. The three matchings
therefore partition all nine pairs. Their pairwise differences sum
cyclically to zero, each supported on a different six-cycle. Put each
difference on its slice to get a rational dependence. This proves
the **24-record minimum for odd torsion**.

### Two nonunit factors first occur at 28

Two nonunit Smith factors share a prime $p$. On a rational row basis
choose a two-dimensional space of dependencies modulo $p$. Retain
only its active records. Every pair still extends at least twice.
Each record occurs in exactly $p$ of the $p+1$ projective words
(one nonzero dependence per line). Hence

```math
pN\ge(p+1)d,\qquad
d=16\text{ for }p=2,\quad d=24\text{ otherwise}.
```

This is the dimension-two Griesmer bound. Suppose $N\le27$. The
union is connected since any component carrying a dependence needs
at least 16 records.

**Odd primes.** We need $p\ge11$ and $N\ge25$. Thus $V\ge11$ by
the pair-graph rank bound for the complete shapes $(3,3,3)$ and
$(3,3,4)$. Consequently $h\le7$. Use the doubleton relations to
write the coefficients of a dependence as signed copies of one
variable per connected component of the doubleton graph on records.
A sign conflict would kill an active variable modulo $p$.

The remaining boundary is a cycle on at most seven exceptional edges.
Its values on edges outside a spanning forest determine it over any
field, by leaf elimination. There are at most three such edges. A
connected simple graph on at most four vertices has cycle rank at
most three, and with at least five vertices the edge budget suffices.
Two cyclic components use at least three edges each and have total
cycle rank at most two.

Thus the remaining matrix has at most three rows, full column rank
over the rationals and nullity at least two modulo $p$. A nonzero
maximal minor must be divisible by $p^2$. But each row has absolute
sum at most $d_e$, and the selected degrees sum to at most
$h+2\cdot3\le13$. Hadamard and the arithmetic-geometric mean bound
the determinant by at most $(13/3)^3\lt121$ for three rows and
$(13/2)^2$ for two. This excludes every odd prime.

**Parity.** The three weights are even and sum to $2N\le54$.
The two smallest are therefore each 16 or 18. Each support is
minimal since two disjoint parity words would need 32 records.
Up to relabeling and permuting readings each size has a unique form.

- At 16 the shape is $(3,3,3)$ and each attained pair is a doubleton.
  Each pair projection misses one edge joining the two letters that
  occur four times. Each such letter has all four combinations of
  ordinary letters in the other positions. On the ordinary binary
  cube this leaves one point per line, a parity class.
- At 18 the possible shapes are $(3,3,3)$ and $(3,3,4)$. All pairs
  have even degree, hence degree two by the ternary limit
  in the first case and the excess bound in the second. On the ternary cube the missing
  points form a Latin square. Cycling its symbols forward and backward
  gives two disjoint squares on the support, whose difference is a
  rational dependence. For $(3,3,4)$ the last-letter slices are three
  rectangles and a six-cycle. Each first and second letter occurs
  six times, so the rectangles omit each row and each column once.
  Their omitted row-column pairs form the matching missed by the
  six-cycle.

Call these forms $P,R$. Both have Euler characteristic
$\chi=V-F+N=1$. At each letter the slice on the other two readings
is a single cycle of length four or six. Indeed all degrees there
are two and two disjoint cycles would need eight edges.

**Counting the overlap without enumeration.** Let $U,V'$ be the
two smallest words, $W$ their symmetric difference and $S$ their
union. The words overlap in at least five records. If a letter occurs
in both words but in no shared record, rename it in the second word
to a fresh letter. This preserves both parity relations and every
word size. It also preserves rational row independence, since the
old pair columns are sums of the refined columns. Hence we can assume
that every common letter occurs in a shared record.

Let $v,e$ count letters and pairs occurring in **all three** words.
Every other letter and pair of $S$ occurs in exactly two words, as
does each record. Counting with signs gives

```math
2\chi(S)=2+\chi(W)+e-v.
```

At a letter counted by $v$, the two slice cycles share an edge
and are distinct. A nonempty common path maximal under inclusion
has two different endpoints. At each endpoint the two cycles use
different second edges. Thus the pair of the fixed letter and
that endpoint occurs in all three words. Every vertex of the
graph of these pairs has degree at least two, so $e\ge v$.
The union is connected and rationally independent. Consequently
$\chi(S)\le1$ forces $\chi(W)\le0$.

The third weight is even and at most 22. We already treated 16
and 18. At weight $w=20$ or $22$, let $u$ count letters in $W$
and $c$ count pairs having four extensions there. All other pairs
are doubletons since each of the two short words has only doubletons.
Hence $\chi(W)=u-w/2+c$. We need $u\ge10$ by the rational rank
bound on the ternary cube. With two ternary readings the nine
available pairs force $c\ge w/2-9$, giving $\chi(W)\ge1$.
This leaves only **22 records of shape $(3,4,4)$ with all pairs
doubletons**. Both smaller words must be copies of $P$ sharing
exactly five records.

Call the unique letter of frequency four in each reading of $P$
special. A letter of the union absent from $W$ has identical slices
in both copies. Such a slice must be a special rectangle. There can
be at most one, since two special letters in different readings never
occur together.

- If there is one, the union has 12 letters and the two copies share
  six. The rectangle and the fifth common record force two shared
  letters per reading. In the last two readings these are the
  ordinary letters of the rectangle. At the second common letter
  in the first reading, each parity class on the ordinary cube
  supplies a diagonal of that rectangle. Two diagonals share zero
  or two points, never one.
- Otherwise the union has 11 letters and the shared alphabet sizes
  are $(3,2,2)$. There are 16 possible pairs on these letters.
  The union needs at least $27+11-1=37$ pairs. Each copy uses 24,
  so at most 11 pairs are common. At least five of the 16 must be
  missing in one copy or the other. The only omissions in each
  copy join its special letters. Thus all three special letters
  of each copy must be shared, since losing one leaves only one
  omission. On the last two readings the omitted pair must coincide,
  or at most two common pairs there could supply at most four records.
  If the first special letters differ, each of the two pairs with
  one special letter in the last two readings has only one common
  extension, again giving at most four records. If they agree there
  are only three omissions.

This proves the lower bound. As an [independent check](../tests/test_record_minima.py),
identify subsets of letters of the second word with distinct letters
of the first, independently in each position. Unmatched letters
are fresh. Keep nonempty matches in each coordinate with union
size at most 27 and symmetric difference at least as large as the
second word. The table counts all such matches, including isomorphic
copies. The last two cases distinguish whether the four-letter
readings coincide.


| Words | Matches | Minimum $V-F+N$ |
| --- | ---: | ---: |
| $P,P$ | 4240 | 2 |
| $P,R$ | 1776 | 2 |
| $R,R$, aligned | 504 | 2 |
| $R,R$, crossed | 192 | 2 |

**Sharpness.** Glue two copies of $P$ along the four triples
containing one fixed four-occurrence letter. Identify only that letter
and the four ordinary letters on this rectangle. The two parity sums
are independent, and the raw column Hermite determinant is four.
Thus the 28 records have quotient $(\mathbb Z/2)^2$.

### Equal histograms can hide different canonical ranks on 21 records

Read each three-digit word as a triple. These two examples have equal
fiber-size histograms for every subset of readings.

```pycon
>>> def triples(words):
...     return {tuple(map(int, word)) for word in words.split()}
>>> P = triples("100 110 200 210 001 011 101 121 211 221 002 012 112 122 202 222")
>>> R = triples("000 010 100 110 001 021 201 221 112 122 212 222 013 023 103 123 203 213")
>>> copy = {(a+2 if a else a, 3 if b == 2 else b, c or 3) for a,b,c in P}
>>> len(P | copy), quotient(P | copy)
(28, (0, (2, 2)))
>>> X = P | triples("003 020 023 033 123")
>>> Y = R | triples("002 011 131")
>>> quotient(X), quotient(Y)
((0, (2,)), (0, (2,)))

```

The [tests](../tests/test_record_minima.py) compute the histograms
and independently check both indices. Each core has even pair counts,
so parity on that core is the only condition. For core size $t$ the
lattice is the orthogonal sum of $21-t$ unit axes and the even-sum
lattice on $t$ axes. The latter is semistable by signed permutation
symmetry. Its normalized squared covolume is $4^{1/t}\gt1$.
Thus the canonical ranks are **0, 5, 21** and **0, 3, 21**.

**Minimality for finite quotients.** Suppose $N\le20$. A trivial
quotient fixes the lattice. Any nontrivial finite quotient has a
single parity word by the bounds above. Write $t$ for its weight.
All rows are rationally independent. Peel records having a singleton
pair, which supplies the corresponding unit, so each peeling splits
off one unit axis. The parity support stays intact.

We claim no other records remain. Its core size $t$ is 16, 18 or 20.
For 16 and 18 the core already has $F=t+V-1$. If there are $j$
extra records, they must introduce at least $j$ fresh pairs.
Indeed each connected component needs at least four records since
every used letter does, and four alone would force every letter to
be constant. Thus the remaining support is connected, and the same
cycle-space bound applies.

- One or two extras cannot cover that many fresh pairs twice, since
  two different records share at most one pair.
- Three or four extras require the core $P$. A fresh letter requires
  four records and they form a rectangle. It adds four pairs at the
  letter, but the increase in $V$ requires a fifth fresh pair. Any
  fresh opposite pair is a singleton.
- Without fresh letters only three missing pairs are available.
  To cover all three twice with three records is impossible. A record
  covering two covers all three, and there is only one such record.

Hence the lattice always has the described unit axes and even-sum
part. Indeed the core has only doubletons except possibly at $t=20$,
where $V\ge10$ and $h\le2$ allow one quadruple. Its indicator is
redundant. Sum all indicators of another pair type, then subtract
all doubletons of the quadruple’s type. The doubleton test now applies.

Finally the histograms determine $t$. Adding two distinct records
to an 18-core spoils evenness in some projection, unlike a 20-core.
To match either larger core, $P$ needs a fourth letter occurring at
least four times in one reading. All four extras must use that letter,
creating four odd fibers on the opposite pair. A larger core plus at
most two extras has at most two there. This proves the claimed minimum
for equal histograms and isomorphic finite quotients with different
canonical rank sequences.

## What happens when blocks share readings?

Take a bipartite multigraph. Each edge $e=(u,v)$ of weight $m_e\ge2$
gets its own block with private residues. Use the same special $b$
value for all edges at $u$ and the same special $c$ value at $v$.
Signs still reduce the quotient to one generator $t_e$ per edge.
The four distinguished fiber types now give, up to sign, just
one relation per vertex $z$.

```math
\sum_{e\ni z}m_e t_e=0.
```

There are no other shared pairs, since each record contains a private
residue. Equivalently, negate the relations on the right to obtain
the usual oriented vertex-edge incidence matrix with columns scaled
by the weights. Over the rationals the free rank is the graph cycle
rank. For example, two parallel edges give one free generator and
torsion of order the gcd of their weights.

For a **forest**, a leaf yields $m_e t_e=0$. Subtract that relation
at its neighbor and repeat. Thus the quotient is the direct sum of
the cyclic groups of the edge weights. Moreover, in the original
coordinate metric the sum lattice itself is an orthogonal direct
sum of the individual congruence lattices. Membership amounts to
one independent signed congruence on each disjoint block. A star
therefore realizes any prescribed list of nontrivial invariant
factors. For the trivial quotient let only the ternary reading vary.

```pycon
>>> quotient(signed_records([(0, 0, 2), (0, 1, 2)]))
(0, (2, 2))
>>> quotient(signed_records([(0, 0, 2), (0, 0, 4)]))
(1, (2,))

```

## What the canonical filtration detects

Change the signs of individual axes, an isometry. A block becomes

```math
L_m=\lbrace x\in\mathbb Z^n:\sum x_i\equiv0\pmod m\rbrace,
\qquad n=8m.
```

Its squared covolume is $m^2$. By [invariance of the canonical
filtration](https://arxiv.org/pdf/1806.04984#page=5), every stage
is fixed by all coordinate permutations. A proper nonzero invariant
rational subspace is the constant line or the sum-zero hyperplane.
Indeed, subtracting a transposition of a nonconstant vector gives
a nonzero multiple of a coordinate difference. Permutation then
supplies the entire hyperplane.

Compare squared covolumes raised to the reciprocal rank, in
increasing order. The constant line has squared length $n$, larger
than $m^{2/n}$. It cannot enter first. The saturated hyperplane
section is the ordinary sum-zero lattice, of squared covolume $n$
by the basis $e_i-e_n$. Hence a proper stage occurs precisely when

```math
n^n\lt m^{2(n-1)}.
```

If this fails, neither possible first stage can destabilize the
lattice. If it holds, the hyperplane forces instability and is the
only possible intermediate stage. The last quotient has squared
covolume $m^2/n$. The switch is at **nine**. The inequality is
$(m/8)^{8m}\gt m^2$, impossible through eight. From nine onward
$(9/8)^8\gt 2$ and $2^m\gt m^2$ by induction.

For a forest sort these grades by normalized squared covolume and
merge ties. Orthogonal summands of the same slope form a semistable
sum by the [intersection and projection argument](parametric-families.md#the-equality-wall).
This determines the canonical chain by the ordered quotient criterion.
The example uses [CCXIV](tensor-grades.md) to compare the powers
exactly by tensoring the grade list with a unit line.

Consider two pairs of weighted trees. In each matrix, rows and
columns are the two parts, zero means no edge, and positive entries
give weights. These are exploratory witnesses, independently
checkable from the tables.

| Records per support | First tree | Second tree |
| --- | --- | --- |
| 136 | $`\begin{pmatrix}0&0&6\cr 3&6&2\end{pmatrix}`$ | $`\begin{pmatrix}3&3&0\cr 0&3&8\end{pmatrix}`$ |
| 184 | $`\begin{pmatrix}2&0&2\cr 0&7&12\end{pmatrix}`$ | $`\begin{pmatrix}0&4&0\cr 2&3&14\end{pmatrix}`$ |

Within each pair, the row sums and column sums agree. This forces
identical fiber histograms for **every** coordinate subset. For
total weight $t$ the first reading has sizes $3t,2t,3t$. Each
other reading has $t$ private values of size six and one special
value per vertex, of size twice its weight sum. Every
pair fiber has size two except the distinguished fibers, two per
vertex of size its weight sum. All joint fibers are singletons.

```pycon
>>> for trees in (TREES, SAME_GROUP):
...     for edges in trees:
...         print(quotient(signed_records(edges)), forest_ranks(edges))
(0, (6, 6, 6)) (0, 96, 112, 136)
(0, (3, 3, 24)) (0, 64, 136)
(0, (2, 2, 84)) (0, 95, 151, 183, 184)
(0, (2, 2, 84)) (0, 111, 159, 183, 184)

```

For 136 records both sum lattices have index 216. Their quotient
groups differ. For 184 even the abstract quotients agree, of order
336. The canonical ranks of the sum lattices distinguish the two
cases. The ranks and volumes of the separate observation lattices
could not do that.

### A graph with cycles

After the same sign changes, the vector of block sums in the sum
lattice runs through

```math
\bigl(m_e(f(u)-f(v))\bigr)_{e=(u,v)},\qquad f\in\mathbb Z^{V(G)}.
```

This follows from the vertex relations. The kernel consists of the
ordinary sum-zero lattices on the separate blocks. Projection to the
block constants gives the quotient metric
$\sum_e(m_e/8)(f(u)-f(v))^2$.

**If every weight is at least nine**, take all the kernel grades
first, sorted and with ties merged. Then append the filtration of
this weighted graph lattice modulo functions constant on components.
Indeed each kernel grade has normalized squared covolume at most
$72^{1/71}\lt9/8$, by monotonicity of $n^{1/(n-1)}$. Every sublattice of rank $r$
in the quotient has squared covolume at least $(9/8)^r$
by Cauchy–Binet, since its integer difference matrix has a nonzero
minor of order $r$. This separates the two sets of slopes.

**Arbitrary weights.** Put $n_e=8m_e$ and $w_e=m_e/8$. The following
reduction uses only block subsets and smaller weighted graph lattices.
For each subset $J$ take the sum-zero hyperplanes on its blocks,
then allow potential differences supported in $J$. This contracts
the edges outside $J$, since their endpoints must have equal potential.
For each rank $r$ in the resulting difference lattice with metric
$\sum w_e z_e^2$, let $D_r$ be the minimum squared covolume there.
Keep the candidate of rank and squared covolume

```math
R=\sum_{e\in J}(n_e-1)+r,\qquad
D=\Bigl(\prod_{e\in J}n_e\Bigr)D_r.
```

The corners of the lower convex hull of $(R,\log D)$ give the
canonical stages, using the [polygon criterion](slope-polygon-criterion-translation.md)
with log squared covolume equal to minus twice the degree. Each candidate
is attained by taking the preimage on the selected blocks, zero
elsewhere. It suffices to show every canonical corner occurs.

At each canonical corner choose $t\gt0$ with $t\ne16$ so that
the stage minimizes $D/t^R$. The supporting slopes $\log t$ contain
an open interval.
Its span contains the sum-zero hyperplanes for a set $J$ of blocks
and is constant on every remaining block. This follows by subtracting
a transposition within a block. If $t\gt16$, adjoining any missing
hyperplane and saturating strictly improves the score, since
$n_e^{1/(n_e-1)}\lt16$. If $t\lt16$, project onto the omitted
blocks.
A nonzero image of rank $s$ has squared covolume at least $16^s$
by Cauchy–Binet on the common integer entries, repeated at least
16 times per block. Passing to the kernel would improve the score,
since the projected volume times the kernel volume bounds the
original volume from below. Thus the stage is supported on $J$.
It contains the entire selected kernel by saturation. Its image in
the contracted lattice must therefore attain $D_r$.

**Single cycle, including parallel edges.** Orient around the cycle
by negating whole blocks as needed. Integer differences are exactly
the vectors summing to zero. Set $D_0=1$. For $1\le r\lt |J|$ let
$T$ consist of the $r+1$ lightest edges of $J$. Then

```math
D_r=\Bigl(\prod_{e\in T}w_e\Bigr)\sum_{e\in T}1/w_e.
```

Indeed put any $r$ independent vectors in the rows of an integer
matrix. Its columns sum to zero. Choose a basis of columns. Each
basis column can be replaced by some outside column, since the
others alone cannot span it. In Cauchy–Binet retain the basis minor
and one such replacement for each column. Each squared minor is at
least one. Lower-bound the replacing weights by the lightest outside
weight. The result is the sum of all $r$-fold products on the basis
plus that extra edge, at least the displayed value by monotonicity.
The ordinary sum-zero lattice on $T$ attains it by coordinate
differences from a fixed edge. The formula also works cycle by cycle
when no edge belongs to two simple cycles, since the cycle equations
then have disjoint supports.

For example, the parallel weights $(2,5)$ and $(3,4)$ both give
56 records, identical histograms and free quotient $\mathbb Z$.
The [exact comparisons](../tests/test_record_minima.py) give ranks
$(0,39,55)$ and $(0,31,55)$ respectively. The larger block contributes
its hyperplane first in both cases.

## Fewer records for a large order

**Proposition.** If $m$ can be made from one by $k$ additions of
previously available numbers, $8+24k$ records suffice for a cyclic
quotient of order $m$. The first reading still has just three answers.

Use a fresh third value for each rectangle of two rows and two columns
in the first two readings. On this slice the tables involving the
third reading supply arbitrary row and column terms. Modulo them
there is one free coordinate, the alternating sum on the rectangle.
For the remaining common table $u$, write

```math
x_i=u(1,i)-u(0,i),\qquad y_i=u(2,i)-u(0,i),\qquad z_i=x_i-y_i.
```

Normalize $x_0=y_0=0$ by subtracting row constants. All other $x_i,y_i$
are independent. Rectangles on rows $(1,0),(2,0),(1,2)$ give respectively
$x_i-x_j,y_i-y_j,z_i-z_j$ as columns $i,j$ vary. Thus $Q$ is the
cokernel of the map from the variables to the list of differences.
Use a square matrix, so transposing preserves the quotient up to
isomorphism. Now each rectangle **imposes an equality** between
two values of the same kind.

Start with column one and impose $y_1=y_0$, leaving $x_1$ free.
To add $x_i$ and $x_j$, introduce fresh columns $p,r,t$ and six
rectangles imposing

```math
x_p=x_i,\quad z_p=z_0,\quad x_r=x_j,\quad y_r=y_0,
\quad y_t=y_p,\quad z_t=z_r.
```

Elimination gives $y_p=x_i$, $z_r=x_j$, then $x_t=x_i+x_j$.
All the new variables are determined integrally. Finally equate
the last $x$ to $x_0$. This gives $2+6k$ equations on $2+6k$ variables,
leaving one generator and the single relation $m x_1=0$.

```pycon
>>> from lattice_filtration_equations.record_torsion import addition_records
>>> points = addition_records(64)
>>> len(points), quotient(points)
(152, (0, (64,)))

```

Binary expansion uses at most $2\lfloor\log_2 m\rfloor$ additions.
Conversely if a quotient for triples contains a class of order $m$,
then $m$ divides every nonzero minor of size the rank of $A$ by
Smith reduction. Each row has only three ones. Hadamard's inequality
bounds these minors by $3^{|S|/2}$. Thus logarithmic growth of the
record count is best possible up to constants. Compare [Newman's
binary construction](https://arxiv.org/pdf/1707.09271#page=5)
for simplicial complexes, which measures vertices. Here each
step uses just rectangles and one reading stays ternary.

### Sharing slices in an addition chain

**Improvement.** The same addition chain with $k\ge1$ steps needs
only $12k+5$ records. The [executable check](../tests/test_record_minima.py)
includes 77 records giving order 64. Use the same variables, but allow
several cycles per slice. After fitting a spanning tree by row and
column potentials, the alternating sums around the fundamental cycles
are independent integer coordinates of the residual. As before we
transpose the resulting square matrix.

Keep base column zero and two columns $L_i,R_i$ for each of the $k$
terms before the final term, numbered from $i=0$. A column of type
$x,y,z$ in a slice uses the row pair $(1,0),(2,0),(1,2)$ respectively.

1. In one slice use all three rows at the base, type $z$ at every
   $L_i$ and type $y$ at every $R_i$. The $2k$ rectangles through
   the base impose $z_{L_i}=y_{R_i}=0$.
2. One rectangle equates $x_{L_0}=x_{R_0}$, the initial generator.
3. For step $t$ adding terms $i,j$, use type $y$ at $L_i$ and
   type $z$ at $R_j$. For an internal step add type $x$ at both
   $L_t,R_t$. The hexagon through $L_t$ and the rectangle through
   both outputs impose
   $x_{L_t}=y_{L_i}+z_{R_j}=x_{R_t}$.
   For the final step use only type $x$ at the base as output.
   This sets the final sum to zero.

In step 3 remove one edge at $L_i$ and one at $R_t$ if present to
obtain a tree, verifying the cycle basis. Since each stored term has
$y_{L_i}=x_{L_i}=x_{R_i}=z_{R_i}$, elimination gives the required
order. There are $4k$ relations on $4k$ variables. The record count
is $(4k+3)+4+8(k-1)+6$.

## Scope and next questions

[Lean](../lean/LatticeFiltration/RecordTorsion.lean) proves the binary
fitting criterion for three readings and an abstract signed test.
The latter assumes the path relations, necessity and one attainable
weight $m$. The block construction above supplies those premises
by a written argument. The geometric proof is also on paper.
The Python checks use Smith factors of the actual category edges.
The tests compare raw fibers, connectivity, a column Hermite basis
and the exact slope switch. These are small finite computations.

The [hierarchical model](https://arxiv.org/pdf/1704.09018#page=8)
with all three pairs already exhibits nonunimodularity for three
ternary readings. The question here fixes a support and measures
the obstruction to integral synthesis there. Prescribing torsion
itself has much more general [topological constructions](https://arxiv.org/pdf/1707.09271#page=5).
We give explicit records with a direct signed test and track the
metric. No priority claim is intended.

What is the smallest
support for three independent parity conditions, or for a cyclic group
of order five? Can sharing slices improve the constant 12 further?
On one cycle can the score $D/t^R$ be minimized by sorting blocks
and checking only polynomially many subsets? For overlapping cycles
can one compute the contracted graph minima efficiently?
