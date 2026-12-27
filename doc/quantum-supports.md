# CCIX — Which occupied sites can protect a qubit?

**Research chapter · 23 December 2026**

In the 150-level example of [CXCI](sieve-overlap.md) at position
radius 7, the published tests leave **4,725** candidate pairs of
supports. Exactly
**425** of them admit amplitudes that correct the specified errors.
Testing shifts of each logical word against itself gives a general
rule for every phase radius in this regime.

Can the error Gram matrix identify the sites? [Three supports give
the same matrix](#a-fixed-error-gram-can-still-force-a-false-root),
even when one logical word is fixed. Their majority is infeasible.
This rules out a single ordinary equation on the observed site bits.

This chapter asks three questions about the same physical site bits.

- Which sets of occupied sites work, including those with extra sites?
- Which integer changes do they generate, and what is the canonical
  filtration of that lattice?
- How many ordinary category equations describe the choices? Can
  one equation suffice after a change of coordinates?

[Quantum paper v3, Sections 9–12 and 14](https://certxiv.org/abs/certxiv:2612.00131v3) ·
[Category equations](category-equation-roots.md) ·
[Python](../src/lattice_filtration_equations/quantum_supports.py) ·
[Independent mask search and tests](../tests/test_quantum_supports.py) ·
[Lean](../lean/LatticeFiltration/QuantumSupports.lean) ·
[Related work](../neighbors.md#occupied-supports-and-their-lattices)

[CCXX](orbit-overlap.md#4-the-first-ambiguity-among-minimal-supports)
keeps one site per run. It asks whether knowing every intersection
size under whole-period shifts determines the rank of the resulting
lattice of site occurrences.

## A support with more than six sites

The logical basis words $U,V$ live on a cyclic register of $N=30L$
levels. A site is occupied if its amplitude is nonzero. Its residue
determines which word can use it.

| Word | Allowed residues modulo 30 | Available sites |
| --- | --- | ---: |
| $U$ | 3, 9, 15, 21, 27 | $5L$ |
| $V$ | 5, 25 | $2L$ |

The error $X^aZ^b$ multiplies the amplitude at $x$ by
$e^{2\pi i bx/N}$ and shifts it by $a$. We correct every error with
$\lvert a\rvert\le A$ and $\lvert b\rvert\le B$. Throughout take

```math
A\in\lbrace 7,8,9\rbrace,\qquad B\ge 1,\qquad
w=2B+1,\qquad L=3B+2.
```

The radii are integers. This is the least possible $L$ when vacancies
are permitted, by Theorem 6 of the paper. Its Theorem 7 forces a
nonzero overlap between original error images while their Gram matrix
has full rank. We keep the original Weyl errors and ask which supports
are feasible. **Feasible means that some normalized amplitudes work
with exactly those occupied sites.** An arbitrary assignment of
amplitudes to the sites can fail.

At $A=7,B=1$, try the following eight sites. A run consists of
consecutive occupied sites of one word, ignoring empty positions.

```pycon
>>> from lattice_filtration_equations.quantum_supports import MinimumSupports
>>> model = MinimumSupports(7, 1)
>>> row = {5, 21, 39, 55, 75, 95, 111, 135}
>>> model.levels, model.runs(row)
(150, ((5,), (21, 39), (55,), (75,), (95,), (111, 135)))
>>> model.size_polynomial(1), model.face_counts()
(425, (200, 190, 35))

```

Pick the first site in every run to make one six-site code. Pick the
last in every run to make another. Use the paper's interpolation
probabilities on each code and average the two **probability vectors**,
putting zeros outside each selection. Take square roots for amplitudes.
This gives a code on precisely the eight sites. The proof below shows
why the construction works on every feasible support here.

## The support classification

**Theorem 1.** A support is feasible if and only if all three conditions
hold on the circle.

1. Every site is in its prescribed residue class.
2. **Every two** occupied sites are more than $2A$ apart, including
   sites of the same word.
3. There are exactly $2w$ runs, alternating between the words.

Every run has one or two sites. The total number of supports is

| Position radius | Number of supports |
| --- | ---: |
| 7 | $17L\cdot 5^B$ |
| 8 | $11L\cdot 2^B$ |
| 9 | $9L\cdot 2^B$ |

The points represent occupied sites, so rotations by a period count
separately when they change the support.

### Step 1. The gaps between selected V sites

For any two specified errors $E,F$, Knill–Laflamme requires zero
mixed overlaps and equal diagonal overlaps. With $W=[U\ V]$ this is

```math
W^\dagger E^\dagger F W=G_{EF} I_2.
```

The comparisons have displacement $\lvert h\rvert\le 2A$ and
frequency $\lvert d\rvert\le 2B$. We use three consequences of
Sections 9–11 of the [paper](../paper/quantum-sieve/README.md).

- Since $L\lt 2w$, opposite words must be separated by more than
  $2A$. For each displacement at most one pair of opposite residues
  contributes, and the frequencies cover the entire block Fourier
  transform.
- At displacement zero the signed probabilities
  $\mu_x=\lvert V_x\rvert^2-\lvert U_x\rvert^2$ have vanishing
  moments at $\lvert d\rvert\lt w$. They change sign at least $2w$
  times after zeros are discarded. Otherwise multiplying one half-angle
  sine per sign change, with its zero in the corresponding gap, gives
  a trigonometric polynomial of degree below $w$ with the sign of
  $\mu$ on its support. Its signed sum would be both positive and zero.
- Two $V$ sites cannot differ by 10. Only the $25$ to $5$ residue
  pair contributes at this displacement, and $U$ has no such pair.
  Diagonal equality and the same block transform force each product
  to vanish.

Take $2w$ successive runs and one representative from each. The
selected $V$ sites split the circle into $w$ arcs, each containing
a selected $U$. Write $+$ for residue 5 and $-$ for residue 25.
The two legs of each arc are even and at least 16. The least
possible lengths by residue are 60 for equal types, 50 for $+$ to
$-$ and 40 for $-$ to $+$. Any excess is a multiple of 30.

Let $s$ count equal-type arcs, $j$ count changes in each direction
and $30t$ be total excess. Then

```math
s+2j=2B+1,\qquad 60s+90j+30t=30(3B+2).
```

Subtracting 45 times the first equation gives $s+2t=1$. Thus
**one arc has length 60, and there are exactly $B$ of each of 50
and 40**. There is no excess.

Now put back every other occupied $V$. Between actual consecutive
$V$ sites a gap containing $U$ costs at least 40, and any other
gap costs at least 20 by the lag-10 exclusion. Each selected arc
already contains a $U$. Only the 60 can split, and only into a 20
with no $U$ and a 40 with one or more $U$. Its orientation is forced
by the residues. Consequently there are exactly $w$ gaps containing
$U$, and exactly $2w$ runs.

### Step 2. Why same-word cancellations cannot hide a close pair

Here are all positions available to $U$, given as forward offsets
from the actual preceding $V$. For a 60 starting at $-$ replace
each displayed offset $x$ by $60-x$.

| Gap | $A=7$ | $A=8$ or $9$ |
| --- | --- | --- |
| 20 | empty | empty |
| 40 | 20 | 20 |
| 50 | 16, 22, 28, 34 | 22, 28 |
| 60 starting at $+$ | 16, 22, 28, 34, 40 | 22, 28, 34, 40 |

These lists follow by imposing residue 3 modulo 6 and the two
endpoint distances. The 40 gap has one possible $U$. Sites in
different $U$ runs are separated by an intervening $V$.

For a positive tested displacement $h$ divisible by 6, $V$ has no
pairs at that lag. Diagonal equality therefore gives, up to complex
conjugation and a common phase,

```math
\sum_{x:\ x,x+h\ \mathrm{occupied\ by}\ U}
 U_x\overline{U_{x+h}} e^{2\pi i dx/N}=0
 \qquad (-2B\le d\le 2B).
```

If the sum contains between 1 and $4B+1$ terms, the first as many
frequency rows give an invertible Vandermonde matrix after scaling
columns. The products would vanish even though both endpoints are
occupied. The order of the next two tests matters.

1. At **lag 12**, a 50 gap contributes at most two pairs, a 60 gap
   at most three. In total $2B+3\le4B+1$. There are no such pairs.
2. At **lag 6**, three consecutive occupied slots would contain a
   lag-12 pair. Thus in at most five slots the adjacent occupied
   pairs are disjoint and number at most two. The total is at most
   $2B+2\le4B+1$, so these pairs also disappear.
3. Only $A=9$ tests **lag 18**. Its 50 gaps have just two adjacent
   slots. Only the possible 60 gap can contribute a pair, and at
   most one. That pair is excluded as well.

Every pair of $U$ sites now has distance greater than $2A$. The
same is already true for $V$ since $20\gt2A$. The lists give at
most two sites per $U$ run, and the unique possible gap of 20 gives
at most two per $V$ run.

### Step 3. Sufficiency and the count

For a selection $T$ of one site per run define positive weights by

```math
p_x\ \propto\ \prod_{y\in T,\ y\ne x}
   \left\lvert\sin\left(\frac{\pi(x-y)}{N}\right)\right\rvert^{-1}
   \qquad(x\in T).
```

Normalize separately in each word. By the interpolation identity in
Section 9 these laws match at every required frequency. In brief,
write $z_x=e^{2\pi ix/N}$ and $H(z)=\prod_{x\in T}(z-z_x)$.
The leading coefficient in the interpolant of $z^{w-1+d}$ gives
$\sum_{x\in T}z_x^{w-1+d}/H'(z_x)=0$. Removing the common phase
at $d=0$ leaves alternating real signs and the magnitudes above.
The signs have equal total mass. This proves the matching claim.

Taking the first and last choices in each run covers all occupied
sites, since the same spacing and arc argument bounds run sizes by
two under conditions 1–3. Average the two laws. Moment matching is
linear, and every nonzero displacement comparison vanishes by
spacing, regardless of amplitude phases. This proves sufficiency.

With $w$ occupied $V$ sites there are $2L$ patterns, one per possible
start of the unique 60. The other arcs then alternate in type.
With $w+1$ sites the unique 20 runs from $+$ to $-$ within a block,
giving $L$ choices, followed by alternating 40 and 50 gaps ending
with a 40. There are no other choices of $V$.

In the table below $r,p$ count singletons and separated pairs in a
50 gap. The corresponding counts for a 60 are $h,t$. Each 40 has
one choice.

| $A$ | $r$ | $p$ | $h$ | $t$ |
| --- | ---: | ---: | ---: | ---: |
| 7 | 4 | 1 | 5 | 3 |
| 8 | 2 | 0 | 4 | 1 |
| 9 | 2 | 0 | 4 | 0 |

An extra site in either word contributes a factor $z$. The exact
enumerator of supports $S$ is

```math
F(z)=\sum_S z^{\lvert S\rvert-2w}
 =L(r+pz)^B\big(2h+(2t+1)z\big).
```

The last $z$ term accounts for the extra $V$ and the replacement
of the 60 by a 20 and a 40. This counts each actual support once,
regardless of how many choices of representatives it permits.
Setting $z=1$ proves the formula in Theorem 1.

## Two lattices on the same supports

### The Euclidean lattice of site changes

Write $\mathbf 1_S$ for the incidence vector on the $7L$ permitted
sites. For a family of supports let $\Lambda$ be the **integer**
span of all $\mathbf 1_S-\mathbf 1_T$. Let $A_{m-1}$ denote the
zero-sum lattice in $\mathbb Z^m$ with its ordinary metric. Coordinates
are ordered by word, then by site.

**Theorem 2.** The following are equalities of integral lattices.
The Gram determinant is the squared covolume in the span.

| Supports used | $\Lambda$ | Rank | Gram determinant |
| --- | --- | ---: | ---: |
| Exactly $2w$ sites, any of the three radii | $A_{5L-1}\perp A_{2L-1}$ | $7L-2$ | $10L^2$ |
| All feasible, $A=7,8$ | $\mathbb Z^{5L}\perp\mathbb Z^{2L}$ | $7L$ | 1 |
| All feasible, $A=9$ | $A_{5L-1}\perp\mathbb Z^{2L}$ | $7L-1$ | $5L$ |

**Proof on $U$.** In a 60 gap starting at site 5 the available sites
include 27, 33, 39, 45. Starting at 25 they include 45, 51, 57, 63.
These lists work for all three radii. Change only the selected site
in this gap and keep all other choices fixed. Translating by multiples
of 30 gives every adjacent difference $e_i-e_{i+6}$ on the $U$
cycle. These generate $A_{5L-1}$. At $A=7,8$ the sites 27 and 45
can also occur together. Adding one to the other gives a unit,
hence all units by the differences. At $A=9$ the $U$ weight stays $w$.

**Proof on $V$.** Index the $n=2L=3w+1$ possible sites in physical
order, starting at index zero for site 5. A gap of 40 or 50 advances
three indices. A 60 advances four. Since 3 and $n$ are coprime, the
minimal $V$ sets are precisely the windows of length $w$ in the order
obtained by taking steps of three. Moving a window by one step
replaces index $i$ by $i+3w=i-1$ modulo $n$. Any simultaneous change
on $U$ can be canceled integrally by the differences already obtained.
This supplies every adjacent difference on $V$. Fixed weight in
both words gives the matching upper bound for minimal supports.

For the larger family, take a 60 starting at 5 with $U$ at 45.
Add site 25, leaving $U$ alone. The reverse orientation gives a
unit of the other residue by reflection. Period translations supply
all $V$ units, completing the proof.

**Canonical filtration.** In an adjacent-difference basis of
$A_{m-1}$ the Gram has 2 on the diagonal and $-1$ next to it.
The leading determinants are $2,3,\ldots,m$ by the two-term
determinant recurrence. Any sublattice of rank $j$ has Gram determinant
at least $j+1$. Indeed, take its integer basis as columns and choose
$j$ independent rows. For each chosen row, some outside row has a
nonzero coefficient along it, since the sum of all rows is zero.
Replacing that chosen row gives another nonzero minor. This supplies
$j+1$ distinct nonzero integer minors including the original. Apply
Cauchy–Binet.

The slopes $\log(j+1)/(2j)$ decrease strictly, so each root lattice
is semistable. Integer coordinate lattices are semistable at slope
zero by the same minor bound with one nonzero minor. The repository
orders slopes increasingly. The orthogonal summands give saturated
stages with semistable quotients. Thus for minimal supports take the
larger root lattice first. For all supports there is one stage at
$A=7,8$, while at $A=9$ the $V$ coordinate space comes first.

```pycon
>>> model.flag(minimal=True)
((24, 25), (33, 250))
>>> model.flag(), MinimumSupports(9, 1).flag()
(((35, 1),), ((10, 1), (34, 25)))

```

Entries are cumulative rank and Gram determinant. At 150 levels
radii 7 and 8 give the same entire change lattice, yet they admit
different numbers of supports. This loss of information matters to
the equation problem below.

### The face lattice of possible probability laws

Fix a feasible set $S$, now allowing coordinates **inside** it to
become zero. The laws satisfying recovery are cut out by linear
moment and normalization equations and nonnegativity. Separation
already handles the position shifts. Let $k=\lvert S\rvert-2w$
count double runs.

**Theorem 3.** This probability polytope has the face lattice of a
$k$-cube. The error Gram matrices obtained on this fixed set have
the same face lattice. Their phase block determines all site
probabilities within the set.

A feasible subchoice must meet every run, since dropping one reduces
the number of sign changes below $2w$. Conversely any subchoice
meeting all runs works by Theorem 1. In a bounded affine slice of the
nonnegative orthant the nonempty faces are ordered by the supports
of their relative interior points. Indeed a point with a prescribed
support is relatively interior after all its zero coordinates have
been fixed to zero. See [Abramsky et al., Theorem 5.4](https://arxiv.org/pdf/1603.07735#page=8).
Each double run offers left, right or both. These are precisely the
two endpoints and the full interval, independently in each factor.
This proves combinatorial cubicality. The metric need not be that of
a regular cube.

For a fixed position shift the phase block of $G$ gives the common
moments for $d=-2B,\ldots,2B$. There are at most $w+B+1=3B+2$
available $U$ sites inside $S$, and at most $w+1$ for $V$. Both
bounds are at most $4B+1$. For each word this many consecutive
moments suffice by Vandermonde inversion on its known sites. All
other position blocks off the diagonal vanish. The map from the
probability polytope to $G$ is therefore affine and injective.
This result assumes the permitted set $S$ is known. Amplitude phases
are invisible to this measurement.

**A local equation and a local lattice.** The vertex supports choose
one site in each double run. Fix the singletons and require exactly
one of each pair. A binary test per pair gives one ordinary equation.
The integer changes have an orthogonal basis $e_i-e_j$ over the $k$
pairs, with Gram $2I_k$. Allowing both endpoints replaces exactly-one
by at-least-one and gives the full coordinate lattice on the $2k$
variable sites. In the opening example the four minimal choices
are vertices of a quadrilateral of laws and the vertex changes have
Gram $2I_2$.

### How these cells fit together

For a fixed radius the entire probability space is a finite complex
of polytopes. Two closed cells meet on their common permitted sites,
a face of each if nonempty. Every feasible support specifies one
relative interior. Thus the coefficient of $z^k$ in $F$ counts the
$k$-cells. The 150-level example has 200 vertices, 190 edges and 35
quadrilaterals.

To count components, make one graph for each type of $U$ gap.
Vertices are single slots, edges are the allowed pairs. At radius 7
the 50 graph has the one edge joining the extremes. In the 60 graph
the edges on indices 1 through 5 are $(1,4),(1,5),(2,5)$. At radius
8 only the extreme pair of the 60 remains. At radius 9 there are
no edges. These graphs are forests.

Group the $V$ patterns by the possible extra pair $5+30j,25+30j$.
Deleting either member of this pair produces one of two patterns
with a 60. Each such pattern has exactly one possible insertion
site. The $B$ gaps of length 50 are unchanged throughout this triple.
In the remaining region there are two copies of the 60 graph, one
for each surviving member. With both $V$ sites present the neighboring
40 gaps force their $U$ sites. This adds exactly one edge between
the two copies. There are $L$ disjoint triples and no other ways to
pass between patterns by inclusion.

Within a triple the cell order is that of a product of the $B$
50 graphs and this joined forest. Independent choices of vertices
or edges are exactly the independent choices of singleton or double
runs. Each component is consequently a product of trees up to
subdivision, hence contractible. The number of components is

```math
F(-1)=L(r-p)^B(2h-2t-1).
```

At $B=1$ the three answers are 45, 50 and 70 in order of increasing
radius. These are components in **probability coordinates**, before
identifying any Gram matrices coming from different permitted sets.

## A fixed error Gram can still force a false root

Can the error Gram itself tell the reader which sites were used?
Theorem 3 assumes a common feasible set containing all candidates.
Without it the answer is **no**, even if the second logical word is
known exactly. This also supplies a lattice and an equation obstruction
inside a single observation.

**Counterexample.** Set $A=7,B=1,N=150$. Fix the $V$ support at
25, 85 and 125. All three of the following $U$ supports can use
exactly the same $V$ amplitudes and the same full matrix $G$.

| Row | $U$ sites | Lower endpoints in thousandths, in site order |
| --- | --- | --- |
| 0 | 3, 57, 105 | 302, 216, 480 |
| 1 | 9, 45, 63, 105, 141 | 198, 52, 171, 452, 124 |
| 2 | 9, 51, 69, 105, 141 | 193, 122, 107, 445, 131 |

Each probability lies strictly between its listed endpoint divided
by 1000 and the next thousandth. All sites in each row together
with $V$ are separated by more than 14.

**Exact matching.** Use the six-site interpolation law on row 0
and $V$. Fix $V$ once and write $p_x$ for the probabilities of
row 0 on its three sites $T_0$. For either five-site target $T$
and each $t\in T$, set

```math
D_t(x)=\prod_{y\in T,\ y\ne t}
\frac{\sin(\pi(x-y)/150)}{\sin(\pi(t-y)/150)},\qquad
q_t=\sum_{x\in T_0}p_x D_t(x).
```

The product of four half-angle sines has frequencies from $-2$ to
2. On the five target sites it is one at $t$ and zero elsewhere.
Evaluation on those sites is invertible by Vandermonde. Thus any
trigonometric polynomial $f$ of degree at most two satisfies
$f(x)=\sum_{t\in T}D_t(x)f(t)$. Summing against $p$ proves all
five moment identities, including normalization. The positive
bounds in the table therefore give actual probabilities. Take
positive square roots. The mixed and nonzero-displacement overlaps
vanish by spacing. The equal-position phase blocks are identical
by interpolation, proving equality of the entire error Gram.

**Exact positivity.** The [rational certificate](../src/lattice_filtration_equations/quantum_collision.py)
first encloses $\pi$ between $3.1415926$ and $3.1415927$ using the
alternating series in Machin's identity
$\pi=16\arctan(1/5)-4\arctan(1/239)$. It reflects sine arguments to
the first quadrant. At the lower argument the Taylor sums through
degrees 11 and 13 bracket the sine. Enlarge both bounds by the
argument uncertainty since the absolute derivative is at most one.
Round outwards to millionths and use rational interval arithmetic
in the two formulas for probabilities. No near-zero numerical
comparison is used to establish a moment equality.

```pycon
>>> from lattice_filtration_equations.quantum_collision import V, WORDS, probability_bounds
>>> from fractions import Fraction
>>> bounds = probability_bounds()
>>> all(lo > Fraction(52, 1000) for law in bounds for lo, hi in law.values())
True
>>> x, y, z = (set(s + V) for s in WORDS)
>>> sorted((x & y) | (x & z) | (y & z))
[9, 25, 85, 105, 125, 141]

```

**The obstruction.** The vote has no $U$ site between 25 and 85.
It has too few sign changes and is infeasible for any amplitudes.
An ordinary equation accepting these three rows accepts their vote,
as proved below. Thus even a term whose constants include this
particular observation cannot recognize exactly the compatible raw
supports. In the 50 gap the singleton at 3 is isolated. Rows 1
and 2 both use the same pair there, and their two distinct pairs in
the 60 gap belong to one tree. Thus rows 1 and 2 belong to the same
component, so ambiguity already occurs **within** a component.

**A two-dimensional change lattice.** Let $d_1,d_2$ subtract the
indicator of row 0 from those of rows 1 and 2. They each have six
nonzero entries and agree on the four shared changes. For the
sublattice generated by these witnesses the site Gram is

```math
K=\begin{pmatrix}6&4\cr4&6\end{pmatrix},\qquad
\lVert s d_1+t d_2\rVert^2=5(s+t)^2+(s-t)^2.
```

The unique shortest line is generated by $d_1-d_2$, of squared
length four. It is primitive, and the projected quotient has
squared length $\det(K)/4=5$. These give the two successive stages
of the canonical filtration. This is the lattice of the displayed
witnesses. The example makes no claim that they exhaust the fibre
of $G$.

## The exact number of equations with V fixed

Use the original $7L$ site bits. An ordinary equation has a flat
selection variable, constants on a fixed frame and the operations
union, difference and product. One equation means one term tested
against the empty state. A cover accepts the union of the root sets
of its equations, with no promise on the proposed input. In this
section each equation must enforce the specified $V$ pattern too.

**Theorem 4.** For a feasible fixed $V$ pattern, the minimum numbers
are as follows. The same numbers suffice for disjoint root sets.

| Position radius | $w$ sites in $V$ | $w+1$ sites in $V$ |
| --- | ---: | ---: |
| 7 | $3\cdot 2^B$ | $2^B$ |
| 8 or 9 | 2 | 1 |

**Lower bound.** By [the ordinary root criterion](../paper/category-equations/category-equations.pdf),
roots are closed under bitwise majority. Each port depends on one bit
and each arrow on at most two. On any two bits some one of three
inputs agrees with their majority on both. Thus one equation cannot
admit three different singleton placements in a required gap, even
if the inputs also differ elsewhere. Their vote would empty that gap.

Use only rows with one $U$ per gap. There are $r^B$ tuples of 50-gap
choices. For each such tuple we need at least $\lceil h/2\rceil$
equations to cover the 60 gap, or one if it is absent. Any single
equation occurs with at most $2^B$ tuples, by applying the same
singleton argument to each 50 gap. Counting incidences of equations
and tuples gives the stated bounds.

**Construction.** In each gap partition the ordered slots into
consecutive pairs with a final singleton if needed. Index the
equation by the first pair or singleton hit in each gap. Require
all earlier slots absent and at least one of the designated slots
present. Exclude all pairs too close to coexist, fix the $V$ sites
and forbid every other position. All conditions have arity at most
two. Each row has a unique first hit in each gap.

Here is the actual term construction. Write $X$ for the selection,
$D$ for the whole frame as a flat constant, $\bar X=D-X$ and
$P\wedge Q=P-(P-Q)$. Let $R,F$ be required and forbidden flat sets.
Make two sealed arrow masks $H_{00},H_{11}$, respectively one arrow
per required pair and one per incompatible pair. A sealed arrow
$i\to j$ is $Z\ast C(i)\ast C(j)\ast Z$ with $Z$ the empty state.
The equation is

```math
(\bar X\wedge R)+(X\wedge F)
 +((\bar X\ast\bar X)\wedge H_{00})
 +((X\ast X)\wedge H_{11})=Z.
```

An arrow in the first mask survives exactly when both designated
sites are absent. An arrow in the second survives when both
incompatible sites are present. This is the [ordinary mask
implementation](../src/lattice_filtration_equations/discard_roots.py).
No amplitude calculation occurs inside the term.

```pycon
>>> from lattice_filtration_equations.semantics import context_equal
>>> v = {5, 55, 95}
>>> programs = list(model.equations(v))
>>> def hits(s):
...     return sum(context_equal(p(p.frame.C(*s)), p.frame.C()) for p in programs)
>>> len(programs), hits(row), hits(row - {21, 39}), hits(row | {27})
(6, 1, 0, 0)

```

Any equation for the full family could be restricted to a fixed $V$
by adding its unary conditions. Thus even the global family cannot
be the roots of a single raw equation. At radius 7 the lower bound
already grows exponentially. The table gives exact optima **with**
$V$ fixed. It does not sum optima across patterns.

## One equation in expanded coordinates

A change of variables can permit a single equation. Require that a
fixed affine map of its Boolean roots return exactly the feasible
site indicators. Count all input bits, even when several roots may
decode to the same support.

**Theorem 5.** Any such representation needs at least $8L-1$ bits
at radii 7 and 8, and at least $8L-2$ at radius 9. In particular,
an invertible affine change of the $7L$ original coordinates cannot
suffice. There is a direct construction using $O(B^2)$ bits.

**Proof.** First, the $3L$ possible $V$ indicators have distinct
unordered pair sums, including repeated pairs. In the step-three
order of Theorem 2 they are windows of length $w$ and certain
windows of length $w+1$. The latter miss a closing edge of one
physical index. That gap must be 20, from $+$ to $-$. Thus the
long windows start at every other index in step-three order.

Cut the cycle at a zero of a proposed pair sum. One exists since
$2(w+1)\lt3w+1$. The two windows are now intervals. If they
overlap, the sum determines the two starts and the two ends from
its jumps. Two distinct matchings of distinct starts and ends
would allow the longest and shortest lengths to differ by at least
two, impossible here. If separated by a zero, the intervals are
already determined. If adjacent, the only ambiguity is to exchange
lengths $w$ and $w+1$. This moves the long start by the odd number
$w$ and violates its parity. This proves the pair-sum assertion.

We use a general fact about a majority-closed Boolean family. Every
vector-valued function on it preserving equal pair sums extends to
an affine function on its affine hull. To prove this, discard fixed
coordinates and take one representative from each class of varying
bits with constant pairwise XOR, as in [CCVII](circular-checksums.md#why-arbitrary-equations-obey-a-group-bound).
Recovery of discarded bits is affine. Any two reduced rows can be
joined inside the family by single-bit changes. Indeed, if they
differ on at least two bits, some third row mixes their choices on
those bits, since otherwise the bits would be linked. Voting with
that row gives a strict intermediate row. Induct on the distance.
All edges flipping the same bit from zero to one must have the
same function increment by the equal-pair-sum hypothesis. Summing
increments on paths gives the affine extension.

Apply this fact to the function on equation roots returning the
decoded $U$ indicator and a **one-hot** vector for the entire
decoded $V$ pattern. The $U$ part is affine by assumption. Any
equal pair sums of roots give equal sums of decoded $V$ indicators,
so their pattern multisets agree by the preceding argument. Thus
the one-hot part also preserves those sums. The lifted image has
at least $3L-1$ independent directions after projection to its
one-hot coordinates. Within fixed patterns the changes of $U$
span another $5L$ or $5L-1$ directions in the kernel of that
projection, by the 60-gap proof of Theorem 2. Adding the dimensions
proves the bounds.

**Construction and executable check.** Order the $3L$ patterns.
A prefix of $j$ ones in $3L-1$ selector bits chooses pattern $j$,
starting at zero. Choose the first local option in every gap as
that pattern's baseline. For every other local option use one bit.
It implies the last required selector and excludes the next selector
when those exist. Exclude two alternative bits together in the same
gap. Prefix closure, these gates and the exclusions are all binary
conditions. They give a single ordinary equation.

The affine decoder starts at the first baseline. Each selector adds
the difference of consecutive baselines. Each alternative adds the
difference from the first local choice on its gap. The resulting
sum is a raw indicator for every root. Conversely each feasible
support has exactly one such encoding. This construction establishes
an upper bound without claiming minimality.

```pycon
>>> code = model.affine_equation()
>>> bits = code.encode(row)
>>> len(code.columns), sorted(bits), code.decode(bits) == row
(144, [17, 23], True)
>>> p = code.program
>>> context_equal(p(p.frame.C(*bits)), p.frame.C())
True
>>> context_equal(p(p.frame.C(1)), p.frame.C())
False

```

This equation takes the expanded bits as its input. The distinct
roles of input and output explain why it can have all feasible
supports as images of its roots despite the majority obstruction.

## Cost, checks and scope

With integer site indices, checking a given support and constructing
a sparse basis take linear work in $B$. Each arc has a bounded list
of possibilities. Streaming all supports takes $O(B)$ work per
output and $O(B)$ working space. The fixed-pattern equations have
$O(B)$ unary and binary constraints each. The expanded construction
has $O(B^2)$ bits and constraints. These are counts of the sparse
descriptions. The eager category backend can construct a quadratic
relation in the number of input bits. No bound here treats the
exponentially many outputs as a constant.

From the repository root with the package installed, run

```bash
python -m lattice_filtration_equations.quantum_supports
python -m lattice_filtration_equations.quantum_collision
python -m doctest doc/quantum-supports.md
python -m unittest discover -s tests -p test_quantum_supports.py -v
lake build
```

**Finite comparisons.** The independent test enumerates $V$ masks
directly and $U$ submasks outside the excluded neighborhoods.
It first applies opposite-word separation, the lag-10 test and the
minimum sign-change count. Next it rejects nonzero short self-lag
sums and checks complete separation. The resulting mask sets were
compared with the construction, including rotations.

| $B$ | $A$ | After the three preliminary tests | Feasible |
| ---: | ---: | ---: | ---: |
| 1 | 7 | 4,725 | 425 |
| 1 | 8 | 465 | 110 |
| 1 | 9 | 465 | 90 |
| 2 | 7 | 113,400 | 3,400 |
| 2 | 8 | 2,232 | 352 |
| 2 | 9 | 2,232 | 288 |

The tests also check lattice generators, determinants, face and
component counts, real category terms and affine round trips.
Evaluating the interpolated moments on all supports at $B=1$ is a
floating-point cross-check. The general recovery proof uses exact
interpolation. No numerical tolerance decides feasibility.

**Proof coverage.** The [Lean proof map](../lean/README.md#ccix--quantum-support-lattices)
lists the local and conditional results. The global classification,
lattice and encoding proofs above use the cited mathematical results
and are not formalized end to end. This chapter is independent of
the published evidence archive. The classification is confined to
the stated minimum length and radii. An open question is how many
distinct supports can share one prescribed error Gram as $B$ grows.
