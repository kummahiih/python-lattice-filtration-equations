# When does a joint integer function split into pair functions?

[CCXXII](short-separators.md) ·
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
On 32 triples there can be two independent parity conditions. In fact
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

**Computer-assisted result.** For three readings, torsion first occurs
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
two upper bounds independently. The lower bounds rely on this finite
enumeration, outside the Lean proofs.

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
| 136 | $\begin{pmatrix}0&0&6\cr 3&6&2\end{pmatrix}$ | $\begin{pmatrix}3&3&0\cr 0&3&8\end{pmatrix}$ |
| 184 | $\begin{pmatrix}2&0&2\cr 0&7&12\end{pmatrix}$ | $\begin{pmatrix}0&4&0\cr 2&3&14\end{pmatrix}$ |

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

What is the smallest support for two independent parity conditions?
Which addition chains
or smaller collections of rectangles reduce the constant in the
logarithmic bound? For graphs with cycles, how does the geometry of
the weighted incidence image affect the canonical filtration?
