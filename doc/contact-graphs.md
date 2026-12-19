# CLXXXVII — Can a contact graph determine a canonical filtration?

[Shell and concentration examples](examples/lattice-concentration.md) · [Python](../src/lattice_filtration_equations/contact_graphs.py) · [Tests](../tests/test_contact_graphs.py) · [Lean](../lean/LatticeFiltration/ContactGraphs.lean)

Imagine 604 unit balls touching a central unit ball. Join two outer balls
when they touch each other. Lift their centers to a lattice and mark the
604 points. Can we recover the canonical filtration of the parent lattice
from these contacts? Can we recover the contacts from the filtration?

- **Keep the lattice and its metric fixed.** Two selections of 604 points on
  the same shell of $D_{12}$ generate the same lattice. One has 64 more
  contacts than the other.
- **Keep every contact fixed.** On the same 604 labeled points, change a
  rational Gram matrix. The lattice goes from semistable to unstable, so its
  canonical filtration gains a rank-two stage.

These statements concern *marked subsets* of a shell. The vertices need
not exhaust that shell. They need not be the shortest vectors of the
parent lattice.

## Where the examples come from

Chung, Du and Wesley report three configurations in 11 dimensions in
[Autonomous Mathematical Discovery in an Open-World Multi-Agent Environment, §6.3](https://arxiv.org/pdf/2608.23691v2#page=18).
Their [verification companion, §§2–3 and 5.1](https://dualverse.ai/station/math/kissing-number-dimension-11/)
gives the exact coordinates, contact counts, and a $D_{12}$ projection for
Construction 3. They credit an independent discovery of Construction 1 on
[EinsteinArena](https://arxiv.org/abs/2606.10402).

The parent comparison, minimal-rank argument, contact decomposition and
metric deformation below are deductions from those data for this project.
No claim of priority or improvement to a kissing-number bound is made.

| Construction | Minimal parent rank | Lattice with the trace metric | Canonical ranks | Outer contacts | Antipodal pairs |
| --- | ---: | --- | --- | ---: | ---: |
| 1 | 14 | $D_{11}\perp A_1^3$ | 0, 11, 14 | 19,704 | 302 |
| 2 | 12 | $D_{12}$ | 0, 12 | 22,904 | 302 |
| 3 | 12 | $D_{12}$ | 0, 12 | 22,840 | 238 |

Here $D_m$ consists of integer vectors of even coordinate sum in the
ordinary Euclidean metric. Each $A_1$ has a generator of squared length 2.
The parent is the integer span of the lifted **differences**. Minimal rank
allows an arbitrary real linear map followed by a translation.

In the code, a vertex label is the index of its lift in lexicographic
order. We can therefore compare edge sets directly while the metric
changes. A contact graph here has unordered edges. The directed
inclusion terms used below describe a different graph.

```pycon
>>> from fractions import Fraction
>>> from lattice_filtration_equations import contact_graphs as cg
>>> graphs = [cg.contact_graph(i) for i in (1, 2, 3)]
>>> [(len(g.vertices), len(g.edges), g.antipodes) for g in graphs]
[(604, 19704, 302), (604, 22904, 302), (604, 22840, 238)]

```

## 1. Recover a lattice from two real embeddings

Write a published center as $x=(P+\sqrt{2}Q)/6$ for integer 11-vectors
$P,Q$. Conjugation replaces $\sqrt{2}$ by $-\sqrt{2}$. Averaging the two
inner products gives a rational positive definite metric on coefficient pairs.

```math
g_0((P,Q),(R,S))=\frac{P\cdot R+2Q\cdot S}{36}.
```

For example, the differences from 0 to $1$ and to $\sqrt{2}$ on the real
line generate a group of rational rank two. The coefficient pairs
$(1,0),(0,1)$ generate a discrete lattice with Gram diagonal $(1,2)$ before
projection. The points on the line lie in no translate of a rank-one lattice.
The same reasoning applies to the 604 centers.

### Explicit coordinates for the parents

Use one-based indices here. Put $z=P/6$ and $Q=6Ft$. The released
coordinates have integral $z$ and integral $t$ in each of these charts.

- For Construction 1, $F$ has three columns. Its only nonzero rows are
  rows 2, 7 and 9. On those rows it equals the matrix below.

```math
\frac{1}{6}\begin{pmatrix}
4&2&-4\cr
-4&4&-2\cr
2&4&4
\end{pmatrix}.
```

- For Constructions 2 and 3, $F$ is the single column $(e_7+e_9)/2$.

In the first case $F^\top F=I_3$. In the second it is $(1/2)$.
The projected center is $z+\sqrt{2}Ft$, and its parent has squared norm

```math
g_0((z,t),(z,t))=\lVert z\rVert^2+2\lVert Ft\rVert^2.
```

Every selected row has squared norm 4. In Construction 1 the first eleven
coordinates have even sum. In 2 and 3 the sum of all twelve coordinates is
even. This proves inclusion in the indicated parents.

**Why the differences generate the entire parent.** In rank $n$, the
verifier finds differences $2e_i$ on every axis except possibly one.
For a missing axis $j$, it finds a difference with $j$-th coordinate
$\pm1$. Double that difference and subtract multiples of the other
$2e_i$ to obtain $\pm2e_j$. Hence the span contains $2\mathbb Z^n$.
Its reduction modulo 2 has rank $n-1$, checked by binary elimination.
It therefore fills the parity hyperplane, proving equality over the integers.

**Why a smaller parent cannot work.** The map $(z,t)\mapsto z+\sqrt{2}Ft$
is injective on rational vectors. Separate the rational and irrational
parts, then use the independent columns of $F$. Thus the differences of
the original centers have rational rank $n$. An affine image of a lattice of rank $r$
has difference rank at most $r$. This proves minimality and rules
out containment of any of the three sets in a translate of a lattice in
$\mathbb R^{11}$. The finite configurations remain perfectly valid.

```pycon
>>> [cg.check_generation(cg.lifted_rows(i), i) for i in (1, 2, 3)]
[14, 12, 12]

```

### Canonical stages at the trace metric

For a lattice of positive rank $r$ with squared covolume $D$, the
multiplicative slope is $D^{1/(2r)}$. Semistability means that no
positive-rank sublattice has lower slope. A saturated flag with
semistable projected quotients of strictly increasing slope is canonical.

The [canonical filtration theorem, Theorem 1.5](https://arxiv.org/pdf/1806.04984#page=6)
makes every stage invariant under lattice automorphisms. Signed coordinate
permutations act irreducibly on each of $D_{11},D_{12},A_1^3$. Indeed,
subtracting a sign flip isolates a nonzero coordinate of any nonzero vector
in an invariant subspace, and permutations give all axes. Each block is
therefore semistable.

In the first parent the covolumes per rank are $2^{1/11}$ and $\sqrt{2}$
in increasing order. The orthogonal split gives the canonical chain
$0\subsetneq D_{11}\subsetneq D_{11}\perp A_1^3$. For the other two
parents the only stages are 0 and $D_{12}$.

```pycon
>>> [cg.canonical_profile(i).ranks for i in (1, 2, 3)]
[(0, 11, 14), (0, 12), (0, 12)]
>>> cg.canonical_profile(1).squared_covolumes
(Fraction(1, 1), Fraction(4, 1), Fraction(32, 1))

```

This applies [the project's normalized trace](trace-degree-translation.md)
to [parent lattices](quasicrystal-arithmetic.md).
The projection here is a linear map on a finite selection. We make no
claim about an infinite quasicrystal or an acceptance window.

## 2. A metric deformation that preserves every contact

For centers of norm 2, a contact is an inner product of 2. A larger value
means overlap. For coefficient pairs define

```math
A=P\cdot R+2Q\cdot S,\qquad B=P\cdot S+Q\cdot R.
```

At both real embeddings the inequality holds exactly when
$A\le72$ and $(72-A)^2\ge2B^2$. The verifier checks this for every
unordered pair in all three sets. Every diagonal has $(A,B)=(144,0)$.

**The second embedding matters.** The vectors $(2,0,0)$ and
$(1-\sqrt{2}/2,1+\sqrt{2}/2,1)$ both have squared norm 4. Their product
is $2-\sqrt{2}$, but its conjugate exceeds 2. Averaging would invent
a contact.

Interpolate the two Gram matrices by putting $g_s=(A+sB)/36$ entrywise
for $-\sqrt{2}\le s\le\sqrt{2}$. This is a convex combination of the
endpoint products. If a pair touches at one endpoint, the rationality of
2 forces $A=72$ and $B=0$. Otherwise both endpoint products are strictly
smaller than 2. Every edge and every nonedge persists throughout the interval.

In parent coordinates the quadratic form is

```math
g_s((z,t),(z,t))
=\lVert z+sFt\rVert^2+(2-s^2)\lVert Ft\rVert^2.
```

It is positive definite for $s^2\lt2$. The endpoints have rank 11. The
second term explains why this family is compatible with the authors'
[Theorem 3.4](https://dualverse.ai/station/math/kissing-number-dimension-11/).
Their scalar shear stays in 11 dimensions and normalizes individual
vectors. Here the interior lives in a higher-dimensional parent.

### An exact change of filtration

Take Construction 2 or 3. The coordinate Gram has Schur complement
$1-s^2/2$. Multiply its determinant by the square of the index 2 to get
the squared covolume of $D_{12}$.

```math
D(s)=4-2s^2,\qquad
w=(-e_7-e_9,2),\qquad g_s(w,w)=6-4s.
```

At $s=0$ the lattice is semistable. At $s=4/3$ the primitive lattice
vector $w$ has squared length $2/3$, while $D(s)=4/9$. Hence

```math
g_s(w,w)^{12}=(2/3)^{12}\lt4/9=D(s).
```

Its line has smaller covolume per rank than the whole lattice. A proper
canonical stage must appear. The continuous variation of $D(s)$ for
rational $s$ between 0 and $4/3$ also gives infinitely many pairwise
nonisometric rational metrics on this marked lattice with identical contacts.

```pycon
>>> s = Fraction(4, 3)
>>> graphs[1] == cg.contact_graph(2, s)
True
>>> q, D = 6 - 4*s, 4 - 2*s*s
>>> q, D, q**12 < D
(Fraction(2, 3), Fraction(4, 9), True)

```

### Why the new stage is a plane

The line above detects instability. To identify the full flag at $s=4/3$,
let $U$ be the plane supported on coordinates 7, 9 and 12 whose sum is
zero. The saturated intersection $P=U\cap D_{12}$ has basis
$e_7-e_{12},e_9-e_{12}$ with Gram

```math
\frac13\begin{pmatrix}2&-1\cr-1&2\end{pmatrix}.
```

This is a scaled $A_2$ with squared covolume $1/3$. Its sixfold rotation
acts irreducibly, so it is semistable. In the quotient, retain the nine
untouched coordinates and the sum of the special three. The image is
exactly $D_{10}$ by parity. In the special triple the vector $(1,1,-1)$
has sum 1, is orthogonal to the plane and has squared norm $1/3$.
Thus the quotient metric has nine unit weights and one weight $1/3$.
Its squared covolume is $4/3$.

Independent sign changes in the quotient and permutations of the first
nine coordinates leave just two possible nonzero proper invariant
subspaces. They are the first nine coordinates and the last axis.
Their lattice intersections have squared covolumes 4 and $4/3$, in
ranks 9 and 1. Both obey the semistability inequality since
$4^{1/9}\gt(4/3)^{1/10}$ and $4/3\gt(4/3)^{1/10}$. Hence no proper
canonical stage occurs in the quotient.

The two semistable factors have strictly increasing slopes. The canonical
ranks are therefore **0, 2, 12**. The first parameter where the ranks
change is a separate question.

The Python certificate uses a basis adapted to the plane. Its rows
are vectors in the parent coordinates. A stage basis contains integral
coefficients in that basis, as in the other filtration examples.
The cumulative squared covolumes include the zero stage.

```pycon
>>> from lattice_filtration_equations import filtration_equations
>>> trace = cg.canonical_profile(2)
>>> deformed = cg.canonical_profile(2, s)
>>> trace.ranks, deformed.ranks
((0, 12), (0, 2, 12))
>>> deformed.squared_covolumes
(Fraction(1, 1), Fraction(1, 3), Fraction(4, 9))
>>> deformed.stages[-1].quotient_det_squared
Fraction(4, 3)
>>> print(filtration_equations(trace.stages).chain)
C(L0) * C(L1)
>>> print(filtration_equations(deformed.stages).chain)
C(L0) * C(L1) * C(L2)

```

The inclusion chain gains one stage while all 22,904 contacts remain.
The graph routine accepts any exact rational parameter in the open
interval. The profile routine covers the trace for all three examples and
the proved split at $s=4/3$ for Constructions 2 and 3. It rejects other
parameters without inferring a flag from a line test.

## 3. Same filtration, different contacts

Return to $s=0$. In the common $D_{12}$ coordinates, Constructions 2 and
3 share 540 points. Each has 64 further points. Reflect the 64 exclusive
points of Construction 2 in the ninth coordinate. Their 64 images belong
to the shared set. Call these images $M$.

| Contacts counted once | Construction 2 | Construction 3 |
| --- | ---: | ---: |
| Within the shared 540 | 19,096 | 19,096 |
| Within the exclusive 64 | 864 | 864 |
| Exclusive to shared outside $M$ | 2,880 | 2,880 |
| Exclusive to $M$ | 64 | 0 |
| **Total** | **22,904** | **22,840** |

The verifier counts 27 neighbors within each exclusive set per vertex
and 45 into the shared set outside $M$. The edges to $M$ form a perfect
matching for Construction 2 and are absent for Construction 3. This
accounts for the difference in counts. It leaves open how the remaining
edges correspond under relabeling.

```pycon
>>> cg.canonical_profile(2) == cg.canonical_profile(3)
True
>>> cg.explain_gap()  # shared edges, internal edges per exclusive set, gap
(19096, 864, 64)
>>> len(graphs[1].edges) - len(graphs[2].edges)
64

```

After ordering the matched pairs together, the bipartite incidence
matrices from the exclusive points to $M$ are $I_{64}$ and $0_{64}$.
The parent lattice, metric and canonical stages agree in both examples.

## 4. Replay and proof scope

Run from the repository root after [installation](../README.md#install-and-run).

```bash
python -m lattice_filtration_equations.contact_graphs
python -m unittest discover -s tests -p test_contact_graphs.py -v
python -m doctest -v doc/contact-graphs.md
lake build LatticeFiltration.ContactGraphs
```

The Python example reconstructs all rows from signed supports, using
zero-based coordinate indices. It requires no network access or external
data file. For comparison with the
[pinned coordinate archive](https://github.com/dualverse-ai/station_data_v2/blob/606e325fa7b0f408adbf2ae4df6d58c257acf7b2/artifacts/kissing_number/kissing_certificates.npz),
use the
[authors' array conventions](https://github.com/dualverse-ai/station_data_v2/blob/606e325fa7b0f408adbf2ae4df6d58c257acf7b2/artifacts/kissing_number/verification.ipynb).
Each point yields 22 bytes, first $P$ then $Q$, with 128 added to each
integer. Sort the records lexicographically, concatenate and compare their
SHA-256 digest with `POINT_HASHES` for that construction.

The three graphs require 546,318 pair checks at a given parameter.
[Unit tests](../tests/test_contact_graphs.py) independently compute
Hermite bases of the difference lattices, check the plane and quotient
using a second Gram calculation and compare every labeled edge using
integral parent coordinates.

[ContactGraphs.lean](../lean/LatticeFiltration/ContactGraphs.lean)
proves that the two-embedding bound implies equality of the edge
predicates for rational interior parameters. It also proves the integral
change of variables on the special triple, its parity law, the metric
decomposition and the cleared slope comparisons. The classification of
invariant subspaces, the use of the canonical filtration theorem and
the real-interval argument are given here. The formal lemmas assume the
pair bounds and the relevant candidate data. They do not verify Python
execution or enumerate the 604 points.
