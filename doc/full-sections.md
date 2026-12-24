# CCXV — What does a sum of full sections miss?

[Python](../src/lattice_filtration_equations/full_sections.py) · [Tests](../tests/test_full_sections.py) · [Lean](../lean/LatticeFiltration/FullSections.lean) · [Coverage map](lean-lattice-coverage.md#full-sections-and-index)

Take the lines through $(1,1)$ and $(1,-1)$ in the square lattice.
Each vector generates all the lattice points on its line. Together,
do they generate the square lattice?

**They miss half the points.** Adding integer multiples gives
$(a+b,a-b)$. The coordinates always have the same parity. Conversely,
if $x,y$ have the same parity then $(x+y)/2$ and $(x-y)/2$ are
integers. There are exactly two cosets, distinguished by the parity of
$x+y$. The missing coset contains $(1,0)$. Doubling it puts it in the sum.

Compare with the two coordinate axes. The input lists below give
integer **row vectors** spanning each space. The program first takes
all ambient lattice points in each span.

```pycon
>>> from lattice_filtration_equations.full_sections import section_sum
>>> square = ((1, 0), (0, 1))
>>> axes = section_sum(square, [(1, 0)], [(0, 1)])
>>> diagonals = section_sum(square, [(1, 1)], [(1, -1)])
>>> def show(s):
...     print(s.index, s.generated.det_squared, s.join.det_squared, s.contraction, s.ratio)
>>> show(axes)
1 1 1 1 1
>>> show(diagonals)
2 4 1 1 4

```

Read across as index, squared covolume of the sum, squared covolume
of the full section, squared projection factor and overall ratio.
The two diagonal generators are perpendicular and each has length
$\sqrt 2$. Their rectangle has area two, hence squared area four.

## The missing points and the angle

Let $L$ be a Euclidean lattice and let $U,V$ be subspaces spanned by
their lattice points. Use the induced metric throughout. Write

```math
A=L\cap U,\quad B=L\cap V,\quad K=A\cap B,\quad
M=A+B,\quad J=L\cap(U+V).
```

The **sum** $M$ consists of points we can produce by addition.
The **join** $J$ contains every ambient lattice point in the sum of
the spaces. Write $D(X)$ for squared covolume in the span of $X$,
the Gram determinant of any lattice basis. Set $D(0)=1$.

**Why is the join the saturation?** In coordinates of $L$, concatenate
bases of $A$ and $B$. Their columns span $U+V$. For $x\in J$, choose
independent columns spanning this space and solve for its coordinates
using a nonsingular square minor. The data are integral, so the solution
is rational. Clear the denominators to get $dx\in M$ for some positive
integer $d$. Conversely $dx\in M$ implies $x\in U+V$. Thus

```math
J=\mathrm{sat}_L(M)=
\lbrace x\in L:\exists d\in\mathbb Z_{\gt 0},\ dx\in M\rbrace.
```

The spanning assumption matters. Two distinct irrational lines of slopes
$\sqrt 2$ and $-\sqrt 2$ in the square lattice have zero sections.
Their real sum is the plane, while the saturation of zero is zero.

**Where does the square enter?** The two lattices $M,J$ have equal
rank. Express a basis of $M$ in a basis of $J$ by the columns of $C$.
The number of cosets is $m=[J:M]=\lvert\det C\rvert$, for instance
by triangular integer reduction. If $G$ is the Gram matrix of $J$, then

```math
D(M)=\det(C^{\mathsf T}GC)=m^2D(J).
```

For the intersection, the linear equations defining both rational spans
are rational. Clearing denominators in a rational basis of their joint
kernel shows that $K$ spans $U\cap V$. In particular the ranks satisfy
$r_A+r_B=r_K+r_J$.

**What else can make the inequality strict?** The intersection $K$ is
primitive in both sections. Extend one basis of $K$ to bases of $A$
and $B$ by adjoining lists $X$ and $Y$. The combined list with the
common basis used once generates $M$ and has the right rank, hence is
a basis. Project $X,Y$ off the span of $K$, obtaining $X',Y'$.
With $P_W$ denoting orthogonal projection **away from** $W$, put

```math
c=\frac{\det\mathrm{Gram}(P_U Y)}{\det\mathrm{Gram}(Y')}.
```

The ratio is unchanged by a common rational basis change in the
quotient. It is one for an empty list. On the span of $Y'$ the
projection away from $U$ is injective, since this span lies in $V$
and is perpendicular to $U\cap V$. Its singular values lie in
$(0,1]$. Their squared product $c$ is one exactly when $X'$ and
$Y'$ span perpendicular spaces.

Compute the volume of the combined list in order, first the basis of
$K$, then $X$, then $Y$. The last factor is the volume after projection
away from all of $U$. In squared volumes this gives
$D(M)=D(A)\det\mathrm{Gram}(P_U Y)$ and
$D(B)=D(K)\det\mathrm{Gram}(Y')$. Hence

```math
D(K)D(M)=cD(A)D(B),\qquad
R=\frac{D(A)D(B)}{D(K)D(J)}=\frac{m^2}{c}\ge m^2\ge 1.
```

In particular $\log D$ is submodular for intersection and saturated
join. In [Gu's orthogonal blocks](#which-results-were-already-known),
the spaces left after removing the shared blocks are perpendicular.
There $c=1$ and the whole slack is arithmetic. Without that condition
even a perfect square for $R$ can mislead.

```pycon
>>> show(section_sum(((1, 0), (0, 3)), [(0, 1)], [(1, 1)]))
1 3 3 1/4 4
>>> show(section_sum(square, [(1, 0)], [(1, 2)]))
2 4 1 4/5 5
>>> show(section_sum(square, [(2, -1)], [(1, 2)]))
5 25 1 1 25

```

The first pair is an integral basis. Its ratio of four comes entirely
from projection. The second pair has both losses, as in [XXXI](slope-source-audit.md).
The third pair recovers Gu's index-five illustration in orthonormal
lattice coordinates.

## Two planes sharing an axis

Append $z=(0,0,1)$ to each line in the original comparison. The planes
meet along $\mathbb Z z$. For the diagonal pair the sum still requires
equal parity in the first two coordinates. The third is unrestricted.

```pycon
>>> z, u, v = (0, 0, 1), (1, 1, 0), (1, -1, 0)
>>> cube = ((1, 0, 0), (0, 1, 0), z)
>>> show(section_sum(cube, [z, cube[0]], [z, cube[1]]))
1 1 1 1 1
>>> planes = section_sum(cube, [z, u], [z, v])
>>> planes.meet.rank, planes.left.rank, planes.right.rank, planes.join.rank
(1, 2, 2, 3)
>>> show(planes)
2 4 1 1 4

```

Why does the ratio stay four? If the new perpendicular axis has squared
length $d$, each of $D(A),D(B),D(K),D(J)$ acquires one factor $d$.
Both products acquire $d^2$. The index stays fixed because the common
summand occurs once in each of $M$ and $J$.

### The three indices in the proof

In [Gu's Lean argument](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/SecSubmod.lean#L184-L228)
split the blocks into the common part and two exclusive parts. Let
$K,P,Q$ be their individual full sections. Put

```math
i_1=[A:K+P],\qquad i_2=[B:K+Q],\qquad i_3=[J:K+P+Q].
```

Addition gives an isomorphism

```math
A/(K+P)\oplus B/(K+Q)\longrightarrow M/(K+P+Q).
```

It is onto by definition. If $a+b=k+p+q$, then $a-p=k+q-b$
belongs to both sections, hence to $K$. This also puts $b-q$ in $K$.
Thus **$i_3=i_1 i_2 m$**. The inequality used in the proof leaves
exactly the index of the generated sum as the missing factor.

For a concrete test, take a lattice with Euclidean basis $(0,1,1)$,
$(2,2,0)$, $(4,0,0)$. Use the $xy$ and $xz$ planes, which share the $x$-axis.
In lattice coordinates the common axis is generated by $z$ below.
The other two lifts represent $(2,2,0)$ and $(2,0,2)$ in Euclidean
space. Their inner product is four. Removing their common horizontal
component makes them perpendicular.

```pycon
>>> G = ((2, 2, 0), (2, 8, 8), (0, 8, 16))
>>> p, q = (0, 1, 0), (2, -1, 1)
>>> mixed = section_sum(G, [z, p], [z, q])
>>> show(mixed)
2 256 64 1 4
>>> [int(s.det_squared) for s in (mixed.left, mixed.right, mixed.meet)]
[64, 64, 16]
>>> from lattice_filtration_equations.dual_examples import determinant
>>> y_axis, z_axis = (0, 2, -1), (4, -2, 1)
>>> (section_sum(G, [z], [y_axis]).index, section_sum(G, [z], [z_axis]).index,
...  int(abs(determinant((z, y_axis, z_axis)))))
(2, 2, 8)

```

The three axial generators have length four and primitive coefficient
vectors. Counting their cosets in $J$ gives eight. Counting the cosets
left after adding the two **planes** gives only two.

## How close can two competitors be?

Use degree $\deg X=-\tfrac12\log D(X)$ and maximize
$F_t(X)=\deg X-t r_X$ at a fixed real threshold $t$. The rank terms
cancel. The submodular inequality for $\log D$ becomes a supermodular
one for degree, with an explicit gain

```math
F_t(K)+F_t(J)-F_t(A)-F_t(B)=\log m-\tfrac12\log c.
```

Suppose a common maximum $h$ exists in a family containing these four
sections. Write $g(X)=h-F_t(X)$. Then

```math
g(A)+g(B)=g(K)+g(J)+\log m-\tfrac12\log c\ge\log m.
```

Two maximizers therefore have a saturated sum, perpendicular residual
spaces and maximizing meet and join. A maximizing section need not
itself be a vertex of the canonical polygon. At $t=0$ in the square
lattice, both coordinate lines maximize, but the canonical flag has
only ranks zero and two. The greatest maximizer keeps the tie intact.

**A sharp threshold.** If the two deficits add to less than $\log 2$,
their sum is saturated. Equivalently, with $w(X)=\exp(2g(X))$, the
test is $w(A)w(B)\lt4$. This is an implication of the volume identity,
with no claim of historical priority. The two diagonal lines attain
the excluded endpoint. At $t=0$ every nonzero integral Gram determinant
in the square lattice is at least one, so $h=0$. Each diagonal has
deficit $\tfrac12\log 2$, and the sum still misses half the lattice.
No weak inequality at the same cutoff works.

### Equality at every index

The diagonals are the first nontrivial case of a family. In $\mathbb Z^m$
let $v$ be the all-ones vector. Take $A=\mathbb Z v$ and
$B=\ker(x\mapsto v^{\mathsf T}x)$. Summing coordinates maps the ambient
lattice onto $\mathbb Z$ and the generated sum onto $m\mathbb Z$.
The kernel already belongs to the sum. Hence the index is $m$.
The sections are perpendicular, with zero meet and full join, and
$D(A)=m$. The identity forces $D(B)=m$ as well. At $t=0$ the two
deficits are **equal**, each $\tfrac12\log m$, attaining the bound for
every positive integer $m$.

```pycon
>>> def balanced(m):
...     rows = [tuple(int(i == j) for j in range(m)) for i in range(m)]
...     return section_sum(rows, [(1,)*m], [r[:-1] + (-1,) for r in rows[:-1]])
>>> for m in (1, 2, 3, 5):
...     s = balanced(m)
...     print(s.index, s.left.det_squared, s.right.det_squared, s.ratio)
1 1 1 1
2 2 2 4
3 3 3 9
5 5 5 25

```

### What survives for three or more sections?

For sections $A_1,\ldots,A_s$ let $H_i$ be their ordinary partial sum
and $J_i$ its saturation. For $i\ge2$ apply the pair bound to
$J_{i-1}$ and $A_i$, retaining the gap of $J_i$ and dropping the
nonnegative gap of their meet. Put $m_i=[J_i:J_{i-1}+A_i]$. Since
$J_{i-1}/H_{i-1}$ maps onto $(J_{i-1}+A_i)/H_i$, multiplication
of indices gives $[J_i:H_i]\le m_i[J_{i-1}:H_{i-1}]$. Telescoping
both inequalities yields

```math
\sum_{i=1}^s g(A_i)\ge g(J_s)+\sum_{i=2}^s\log m_i
\ge g(J_s)+\log[J_s:H_s].
```

All intermediate meets and joins must be admissible competitors.
A later section can fill earlier holes. Add the two diagonal lines,
then the first coordinate line. The successive indices are two and
one, but the final ordinary sum is the entire square lattice.
This extension is a written argument.

## Can saturation change the canonical filtration?

Keep the same two diagonal planes, but set the squared lengths of the
coordinate axes to $2,2,3$. In the generated lattice the orthogonal
basis $z,u,v$ has squared lengths $3,4,4$. In the full lattice the two
horizontal axes enter first. The shared axis moves from first to last.

```pycon
>>> from lattice_filtration_equations.dual_examples import rational_filtration, restricted_gram
>>> from lattice_filtration_equations import filtration_equations
>>> weighted = ((2, 0, 0), (0, 2, 0), (0, 0, 3))
>>> s = section_sum(weighted, [z, u], [z, v])
>>> raw = rational_filtration(restricted_gram(weighted, (z, u, v)))
>>> full = rational_filtration(s.join.gram)
>>> raw[-1].det_squared == s.generated.det_squared
True
>>> [tuple(x.rank for x in stages) for stages in (raw, full)]
[(0, 1, 3), (0, 2, 3)]
>>> filtration_equations(raw).chain_edges == filtration_equations(full).chain_edges
True

```

Both chains read `C(L0) * C(L1) * C(L2)` with the same stage labels.
One middle object has rank one and the other has rank two. The solver
here uses explicit orthogonal bases, including the displayed basis of
the generated sum. Its Hermite basis need not be orthogonal.

### What can the square of inclusions tell us?

Use either $M$ or $J$ as the top object. With the caps fixing the
interfaces, the following category equation presents the same edges
in two ways. The typed diagram separately checks the two paths from
$K$ and the maps through $M$.

```pycon
>>> d = s.diagram()
>>> O, C = d.O, d.C
>>> def check(top):
...     left = O * ((C("K") * C("A", "B")) * C(top)) * O
...     right = O * ((C("K") * C("A", "B")) + (C("A", "B") * C(top))) * O
...     return d.verify_rewrite(left, right)
>>> check("M"), check("J")
(True, True)
>>> d.prove_paths(("K", "A", "M", "J"), ("K", "B", "J")).verify(d)
True
>>> s.inclusion.is_isometric_embedding, s.inclusion.is_isometric_isomorphism
(True, False)

```

Both squares commute, yet only one top object is generated by its two
incoming images. In abelian groups the pushout of the two inclusions
of $K$ is $M$. Indeed, addition from $A\oplus B$ has kernel precisely
the pairs $(k,-k)$ with $k\in K$. If the square ending in $J$ were
also a pushout, the canonical map $M\to J$ would be an isomorphism.
Its cokernel has order two. This assertion concerns abelian groups.
No universal property for metric-preserving arrows is assumed.

As a negative control the tests negate one map out of $K$. Every edge
remains isometric and the graph is unchanged. The two paths now disagree.

## How to reproduce the calculation

`section_sum` accepts an exact positive definite integer or `Fraction`
Gram matrix and two finite lists of integer row vectors. Empty spans
are allowed. Redundant vectors and rescaled generators can specify
the same space. For example, a single vector $(2,0)$ specifies the
whole first axis. To retain a nonprimitive **input lattice** one would
need a different construction.

The implementation takes a double integral annihilator to recover
each section and the join. Stacking the annihilators gives the meet.
Column Hermite reduction of the two full bases gives the generated
lattice. Dropping dependent columns over the rationals could change
that lattice. Rational pivot selection is safe for the projection
ratio, where the same complementary vectors occur twice. The code
measures the index from the integral inclusion and checks both
determinant identities independently. Rank zero has empty basis and
determinant one. Typed maps require positive ranks.

The [tests](../tests/test_full_sections.py) also use maximal minors,
direct inner products, ranks below the ambient dimension and a pair
of overlapping planes for which every independent triple of supplied
vectors generates too small a subgroup. The arithmetic is exact.
The calculations target small inputs and give no complexity guarantee.

```bash
python -m lattice_filtration_equations.full_sections
python -m doctest -v doc/full-sections.md
python -m unittest discover -s tests -p test_full_sections.py -v
lake build
lake env leanchecker -v LatticeFiltration.FullSections
```

## Which results were already known?

- Regev and Stephens-Davidowitz, [Lemma 2.4 and Proposition 2.5](https://par.nsf.gov/servlets/purl/10526531#page=12),
  attribute the determinant inequality to Stuhler. They use **ordinary**
  covolumes and the **generated** sum. Their projection argument gives
  the inequality before saturation. Their polygon selects vertices.
- Gu's [complementary formula and index-five example](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/paper/lattice-packing-d3-explicit.tex#L117-L121)
  use ordinary covolumes in a unimodular lattice. The
  [submodularity step](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/paper/lattice-packing-d3-explicit.tex#L731-L740)
  uses full sections. Transitivity is used later for an orbit bound.
  The external Lean theorem [`hsec_submodular`](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/SecSubmod.lean#L16-L31)
  uses twice log covolume, pairwise orthogonal blocks and spanning
  sections for every finite subset. [`idx_lemma`](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/SecSubmodAux2.lean#L85-L138)
  already proves the squared index formula for independent spanning
  lattice vectors. These sources were inspected without rebuilding
  the external project.
- For the broader Hermitian setting, the external proof of
  [Lemma 10.10(a)](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Laws.lean#L26-L80)
  compares the image under a contractive quotient map with the target
  of equal rank. The join in `deg_add_deg_le` is saturated.
- Locally, [XXXI](slope-source-audit.md) separates contraction and
  index for two primitive lines. [CXLII](saturated-agreement.md)
  constructs saturated integer kernels. [CLXIX](chain-volumes.md)
  measures the content of independent columns. Concatenating two
  overlapping bases defeats that last test because a column is
  redundant. [CCXIV](tensor-grades.md) has a special reason for
  saturation. The adapted tensor rectangles use subsets of one
  integral basis. Two arbitrary primitive sections have no such guarantee.

## What Lean proves here

[`saturation_iff`](../lean/LatticeFiltration/FullSections.lean) equates
a positive multiple in the sum with a two-denominator decomposition.
Work in integral coordinates of $J$. Supplying such a decomposition
for every point makes the sum full in those coordinates.
[`finite_transversal`](../lean/GeneralHermite.lean) supplies a Hermite
chart with one label per coset.

The new `first_column` and `mixed_symm` derive transposition for mixed
pairings from signed Laplace expansions. `frame_det` changes one frame
by a triangular matrix. The off-diagonal row terms vanish by alternation.
`gram_index` changes both frames, and `section_index` connects the
square of the label count to the two Gram determinants. The symmetric
integer pairing must satisfy the stated coordinate linearity. Positivity
is unnecessary for this polynomial identity. A rational metric can be
cleared by one scalar since the two ranks agree.

`strengthened_bound` takes the projection inequality as a hypothesis.
`near_optimal` is the integer comparison after putting the two cost
products and one over a common denominator. The geometric spanning
argument, positivity, projection estimate, real logarithms, optimization
and Python implementation lie outside the formalization.

## Questions for the next increment

1. **Which isometries survive the enlargement?** The index gives
   the order of $J/M$. It forgets where the new classes lie. Compare
   a sign flip and an axis swap on the square enlarged by half the
   first axis. [The next experiment](continuation-prompt.md#full-sections-and-index--24-december-2026)
   specifies the finite subgroup test.
2. **When do equal deficits occur in a fixed rank?** The all-ones
   proof grows the rank with the index. Which indices admit equality
   with equal gaps already in a fixed Euclidean plane?
3. **Which later sections remove a given defect?** For a family of
   sections, can one predict the smallest final index achievable by
   adding a single allowed section from its image in the finite quotient?

These are questions for the project. No claim is made that they are
open in the literature.
