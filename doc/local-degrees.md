# CCXVII — Local degree changes and adapted filtrations at one prime

[CCXV: full sections](full-sections.md) · [CCXVI: finite glue](glue-extension.md) · [One-prime flags](one-prime-flags.md) · [General flag control](general-flag-control.md)

[Section 9](shifted-sections.md) continues the rank-two calculation
with an all-rank criterion and a construction of compatible bases.

## 1. Two rulers on a fixed flag

Fix a prime $p$, a rational vector space $V$, a positive-definite metric
and a rational flag $0=W_0\subsetneq W_1\subsetneq\cdots\subsetneq W_l=V$.
Write $s_i=\dim W_i$ and $r_i=s_i-s_{i-1}$. For a full lattice $X$ put
$X_i=X\cap W_i$, and give $X_i/X_{i-1}$ the orthogonally projected
metric. Each intersection is saturated in $X$: if an integer multiple
of a vector lies in the rational subspace, the vector does too.
A basis can therefore be adapted to this single flag. This is not a
claim about two flags or two lattices simultaneously.

Suppose first that a rational basis $e_1,\ldots,e_n$ spanning the flags
by prefixes describes both lattices:

```math
L=\bigoplus_{j=1}^n p^{a_j}\mathbb Z e_j,\qquad
M=\bigoplus_{j=1}^n p^{b_j}\mathbb Z e_j,\qquad a_j,b_j\in\mathbb Z.
```

Positive powers shrink a lattice. Negative exponents are allowed, and
no monotonicity of the exponent lists is required. In this chapter
Euclidean degree is $\deg X=-\log\mathrm{covol}(X)$; the library's
slope is the **opposite** normalized degree, namely
$\mu(X)=\log\mathrm{covol}(X)/\mathrm{rank}(X)$. Hence canonical
slopes increase strictly. This reverses the degree-per-rank convention
of CCXIV and CCXVI. Do not confuse the flag's order with the
order of the powers of $p$.

Let $K=L\cap M$ and $J=L+M$. Coordinatewise divisibility in the shared
basis proves that $K$ has the maximum exponents and $J$ the minimum
exponents. In particular these identities for the actual intersection
and sum require the same coordinate basis for both, not just two
individually adapted bases. They hold for integer exponents of either
sign, because multiplying by a common power of $p$ clears them.

The inclusion $K_i\subseteq L_i$ has a product of cyclic coordinate
quotients, with orders $p^{\max(a_j,b_j)-a_j}$; the analogous inclusion
in $M_i$ has orders $p^{\max(a_j,b_j)-b_j}$. Define

```math
u_i=v_p([L_i:K_i]),\quad v_i=v_p([M_i:K_i]),\qquad
\chi_i(L,M)=v_i-u_i=\sum_{j=1}^{s_i}(a_j-b_j).
```

This is signed: $p^{\chi_i}$ is a rational index ratio, not necessarily
an integer or the order of a subgroup. The nonnegative cumulative
lengths $u_i,v_i$ have nonnegative differences because the corresponding
grade inclusions are injective. For the relative change on grade $i$,

```math
\gamma_i=\chi_i-\chi_{i-1}
=\sum_{s_{i-1}\lt j\le s_i}(a_j-b_j),\qquad
\sum_{i=1}^{l}\gamma_i=\chi_l.
```

For nested $L\subseteq M$, $a_j\ge b_j$ and the actual stage index is
$p^{\chi_i}$; the graded index is $p^{\gamma_i}$. Equality of exponent
jumps gives homothety, not necessarily equality of lattices. The
following nonorthogonal example has ambient Gram with rows $(2,1)$
and $(1,5)$. The arithmetic does not depend on these entries.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.local_degrees import exponent_ledger, compare_exponents, compare_local
>>> g = ((2,1),(1,5))
>>> x = compare_exponents(g,2,(0,0),(-1,-1),(0,1,2))
>>> x.cumulative, x.graded, x.right_indices
((0, 1, 2), (1, 1), (1, 2, 4))
>>> y = compare_exponents(g,2,(0,1),(1,-1),(0,1,2))
>>> y.left_indices, y.right_indices, y.cumulative, y.graded
((1, 2, 2), (1, 1, 4), (0, -1, 1), (-1, 2))
>>> y.intersection, y.union_sum
(((Fraction(2, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(2, 1))), ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 2))))
>>> z = compare_exponents(g,2,(1,-1),(0,0),(0,1,2))
>>> z.graded, z.grade_ratios
((1, -1), (Fraction(2, 1), Fraction(1, 2)))

```

## 2. Arbitrary charts, composition and glue

For general commensurable full lattices, replace the diagonal
calculation by the same definition with any common full sublattice $K$.
For a second choice $K'$, use $C=K\cap K'$. Multiplicativity of the
finite indices in each stage cancels the same factor $[K_i:C_i]$
from numerator and denominator. Thus the signed relative index ratio
is independent of the reference. For three lattices take the common
intersection of all three and cancel the middle term. This gives

```math
\chi_i(L,N)=\chi_i(L,M)+\chi_i(M,N),\qquad
\gamma_i(L,N)=\gamma_i(L,M)+\gamma_i(M,N).
```

The flag must remain the same rational flag; comparing the canonical
flags of three different lattices by position is in general meaningless.
A change of integral basis of any lattice has determinant of absolute
value one, and does not change any inclusion index. More generally a
common rational change of coordinates transports the flag and all
lattices; transporting the metric by congruence preserves Euclidean
geometry as well. A rational basis change of only one lattice is not
necessarily an integral change of basis, and may change the objects.
In a localization $\mathbb Z_{(p)}$, determinants that are $p$-units
are allowed for local chart changes; they need not be global units.
Only the $p$-valuations then survive, not the global covolumes.

```pycon
>>> a,b,c = (0,1),(1,-1),(-1,0)
>>> ab,bc,ac = [compare_exponents(g,2,u,v,(0,1,2)) for u,v in ((a,b),(b,c),(a,c))]
>>> ab.graded, bc.graded, ac.graded
((-1, 2), (2, -1), (1, 1))
>>> tuple(s+t for s,t in zip(ab.graded,bc.graded)) == ac.graded
True
>>> sum(ac.graded) == ac.cumulative[-1]
True

```

If only $p$-power changes are made globally, the Euclidean degree
change on grade $i$ is $\gamma_i\log p$. For a general pair its
Euclidean degree change is the logarithm of the rational index ratio
on that grade, equivalently the sum of the signed prime lengths times
their logarithms over all primes dividing the two indices. Even a
ratio of one does not imply the lattices agree away from a prime:
the two actual inclusion orders are needed to decide that.

```pycon
>>> I = ((1,0),(0,1))
>>> multi = compare_local(I,I,((F(2,3),0),(0,F(3,2))),2,(0,1,2))
>>> multi.cumulative, multi.grade_ratios, multi.one_prime
((0, -1, 0), (Fraction(3, 2), Fraction(2, 3)), False)

```

**Recovery from embedded glue.** For the nested inclusion $K\subseteq X$,
CCXVI realizes $X/K$ as a subgroup $H$ of $K/dK$ after clearing denominators.
Let $H_i$ be its intersection with the image of $K_i$ in that quotient.
By its stage-intersection proof, $H_i\simeq X_i/K_i$.
If $d=p^e t$ with $p\nmid t$, the elements killed by $p^e$ are exactly
the primary part $H_{i,p}$, of order $p^{v_p([X_i:K_i])}$. Hence the
orders of these primary intersections recover the cumulative length,
and successive differences recover the graded length. For nonnested
lattices subtract the two primary ledgers in the **common** chart of K.
The embedded subgroup data carries more information than this numerical
ledger. For $L\subseteq M$ with $m_i=[M_i:L_i]$, specifically,

```math
\Delta\deg_i=\log(m_i/m_{i-1}),\qquad
\Delta\deg_{i,p}=(v_p(m_i)-v_p(m_{i-1}))\log p.
```

```pycon
>>> y.primary_stage_orders() == (y.left_indices,y.right_indices)
True
>>> multi.primary_stage_orders()
((1, 2, 2), (1, 1, 2))

```

## 3. When can two objects share an adapted chart?

A single lattice with one rational flag admits an integral adapted
basis by extending a primitive submodule basis at each step. Two
rational flags of the same lattice over a field admit a common basis
(coordinate subsets, not necessarily prefixes in the same order).
Over the integers the following sharper criterion holds.

**Two-flag criterion (written proof).** For two saturated flags
$A_i,B_j$ of a free finite-rank lattice $T$, a single integral basis
adapted to both exists if and only if every $A_i+B_j$ is saturated in
$T$. Necessity follows because sums of coordinate subsets are coordinate
subgroups. For sufficiency, set $C_{ij}=A_i\cap B_j$. The two previous
intersections satisfy

```math
C_{i-1,j}+C_{i,j-1}=(A_{i-1}+B_{j-1})\cap C_{ij}.
```

Indeed if $x=a+b$ lies in $C_{ij}$, subtracting $a\in A_{i-1}$ shows
$b\in A_i$ and subtracting $b\in B_{j-1}$ shows $a\in B_j$.
The assumed saturation makes this sum primitive inside $C_{ij}$.
Its two parts intersect exactly in $C_{i-1,j-1}$. Induct in increasing
$i+j$, extending the union of previously chosen basis parts by a
basis of a free complement of the sum in $C_{ij}$. The overlap is
exactly the previously chosen intersection basis, so that union is
independent and generates the sum. At the top this constructs the
required integral basis. The same proof over $\mathbb Z_{(p)}$ replaces
saturation by absence of $p$-torsion in the quotient. Over a field the
criterion is automatic.

The lines generated by $e_1$ and $e_1+2e_2$ in $\mathbb Z^2$ are both
primitive, but their sum has index two. Their reductions at two are
the same line. No basis over $\mathbb Z$ or $\mathbb Z_{(2)}$ adapts to
both, although over $\mathbb Q$ the two vectors are a basis and at every
odd prime they are a local basis. CCXV's full-section calculation
recovers the obstruction, independently of any metric.

```pycon
>>> from lattice_filtration_equations.full_sections import section_sum
>>> section_sum(I,[(1,0)],[(1,2)]).index
2

```

A distinct issue is two lattices and one fixed flag. Smith normal form
(with denominators cleared) gives a common elementary-divisor basis
without a flag; if the changes are prime-only the scales are powers of
that prime. Smith operations may mix flag directions. For a rank-two
complete flag and an adapted basis of $L$, write an adapted basis of
$M$ in columns as

```math
\begin{pmatrix}p^a&t\cr0&p^b\end{pmatrix}.
```

With these prescribed positive diagonal generators, over the integers
there is a simultaneous adapted diagonal chart exactly when
$t\in p^a\mathbb Z+p^b\mathbb Z=p^{\min(a,b)}\mathbb Z$.
Changing the second lift in L by an integral multiple of its first
basis vector subtracts a multiple of $p^b$ from t; changing the second
lift in M adds a multiple of $p^a$. First generators and quotient
generators are unique up to sign, so these changes exhaust the freedom.
Over the local ring the same criterion uses that ring instead of Z.
In particular $a=b=0,t=1/2$ fails at two. Its cumulative and graded
relative lengths are all zero, but L and M are different.

For arbitrary rank, rather than assume this stronger diagonalization,
we put each full rational basis separately into column Hermite form
in a common rational flag chart. A common clearing denominator makes
this integral. Upper triangular column HNF implies the first s columns
span the full section: the lower-right triangular block is invertible,
so a point in the first s coordinates must have all later coefficients
zero. For the sum take HNF of the combined generators. For the
intersection use the algebraic dual identity
$(L\cap M)^{\ast}=L^{\ast}+M^{\ast}$, or equivalently
$L\cap M=(L^{\ast}+M^{\ast})^{\ast}$, where dual denotes integral linear functionals
and the basis is inverse transpose. The second identity follows directly
from integrality on both summands and double duality; dualizing it gives
the first. These operations need neither simultaneous adaptation nor a
metric. The independent small residue-box tests also use Smith forms
of the actual inclusion matrices.

## 4. Intersection/sum and quotient bounds without adaptation

For full lattices in one space, addition induces
$M/(L\cap M)\simeq (L+M)/L$ with kernel $L\cap M$, and the symmetric identity. This
holds for each stage's two sections. But generally

```math
L_i+M_i\subseteq (L+M)_i,
```

and equality can fail despite equality of all relative degree changes.
Indeed in the plane let L have generators $(2,0),(0,1)$ and M have
$(2,0),(1,1)$. At the horizontal stage each has intersection generated
by $(2,0)$; in the global sum the difference of the second generators
is $(1,0)$. The stage-sum defect is two, yet every signed relative
index along the horizontal flag is zero.

```pycon
>>> defect = compare_local(I,((2,0),(0,1)),((2,1),(0,1)),2,(0,1,2))
>>> defect.cumulative, defect.sum_defects
((0, 0, 0), (1, 2, 1))

```

The defect measures failure of the stage sum to be the section of
the global sum, not failure of the actual intersection identity:
$(L\cap M)_i=L_i\cap M_i$ always. Under simultaneous diagonal adaptation
the sum defect vanishes. It also vanishes for nested pairs. Equality
for a particular stage is exactly the assertion that the integral
images of L and M in $V/W_i$ have a common element only if it can be
lifted to a common element of L and M. To see this, if $l+m\in W_i$,
choose a common lift of the image of l (the negative of that of m);
subtract it from l and add it to m. Conversely, split $l-m$ in
$L_i+M_i$ and adjust both lifts. This is an exactness criterion, not a
rank test.

For nested $L\subseteq M$ the inclusion induces an injection of
sections modulo L, and the grade group is the quotient of successive
images. Thus if $p^e M\subseteq L$, every grade group is killed by
$p^e$ and generated by at most $r_i$ elements. Its length lies between
zero and $e r_i$, sharp for the extremes of no change and homothety.
In particular the cumulative length is monotone in subspace inclusion.
This holds for arbitrary rational flags, independently of adaptation.
For general bounds $p^b L\subseteq M\subseteq p^a L$ with $a\le b$,
the induced grade lattices obey the same containments, so

```math
-b r_i\le\gamma_i(L,M)\le-a r_i.
```

These inequalities follow from the nested-index argument and
homothety/composition, not from a real-filtration pairing. They also
hold locally for localized lattice inclusions. A second useful exact
identity concerns two rational subspaces U,V: let $d_X$ be the index of
$(X\cap U)+(X\cap V)$ in $X\cap(U+V)$. For the signed degree length on
full sections,

```math
\chi(U+V)+\chi(U\cap V)-\chi(U)-\chi(V)=v_p(d_M)-v_p(d_L).
```

To prove it use the addition exact sequence for the generated sum,
whose kernel is the intersection via $x\mapsto(x,-x)$. Determinants of
basis transports multiply in a compatible splitting of the exact
sequence (choose lifts of a basis of the free image). Relative indices
therefore add for that sum and kernel; passing to each full join adds
its saturation length. The difference of those lengths can have either
sign, by exchanging L and M. There is no unconditional submodularity
inequality for this signed function. This is CCXV's missing-coset
correction for the relative arithmetic degree, without its metric
contraction factor.

## 5. Projected volume and canonical slopes

Let $G_X$ be the Gram matrix of an individually adapted basis of X.
Write $D_{X,i}$ for the determinant of its leading $s_i$ square Gram
and $Q_{X,i}$ for the Gram of the next block after orthogonal projection
away from $W_{i-1}$. Schur complementation gives

```math
\det Q_{X,i}=D_{X,i}/D_{X,i-1},\qquad D_{X,0}=1.
```

The common reference K has induced metric. Its full section basis
transport into X is integral with absolute determinant $[X_i:K_i]$.
CCXV's determinant correction gives
$D_{K,i}=[X_i:K_i]^2D_{X,i}$, and taking two ratios proves

```math
\frac{\det Q_{L,i}}{\det Q_{M,i}}
=\left(\frac{[M_i:K_i]/[L_i:K_i]}{[M_{i-1}:K_{i-1}]/[L_{i-1}:K_{i-1}]}\right)^2.
```

This proof does not assume orthogonality or simultaneous diagonal
adaptation. For a prime-only change the slope difference is
$\mu(M_i/M_{i-1})-\mu(L_i/L_{i-1})=-\gamma_i\log p/r_i$.
For the earlier nonorthogonal Gram the projected second pivot is
$5-1/2=9/2$, not 5. For y with left exponents (0,1) and right (1,-1),
the direct projection determinants are as follows.

```pycon
>>> y.left_quotients, y.right_quotients
((Fraction(2, 1), Fraction(18, 1)), (Fraction(8, 1), Fraction(9, 8)))
>>> tuple(a/b for a,b in zip(y.left_quotients,y.right_quotients))
(Fraction(1, 4), Fraction(16, 1))

```

**Canonical preservation criterion.** The inherited flag is canonical
exactly when every projected quotient is semistable and the slopes
are strictly increasing, by the existing [general flag criterion](general-flag-control.md).
Given semistability, the adjacent comparison can be checked without
logs: compare the new squared determinant of grade i raised to
$r_{i+1}$ with that of grade $i+1$ raised to $r_i$. Strict increase
is equivalent to a strict inequality in this order. If all the semistable
blocks are weakly increasing, consecutive ties merge by the
[equal-slope extension argument](parametric-families.md#the-equality-wall).
Uniform scaling of each inherited projected quotient preserves its
semistability, but different scales can reorder the slopes. Uniform
scaling of the entire lattice always preserves its canonical rational
flag, shifting every slope by the same constant. Without uniformity,
knowing only the total grade length does not control semistability.

There is an exact subspace criterion for a prime-only change of a
semistable or unstable lattice. For every nonzero proper rational
subspace T of rank r, the new semistability inequality is equivalent to

```math
\mu(L\cap T)-\mu(L)\ge
\left(\frac{\chi(T)}{r}-\frac{\chi(V)}{n}\right)\log p.
```

Here saturation suffices because replacing a sublattice with its full
section can only lower slope. Apply the criterion to every quotient
with its inherited metric as well. A sufficient uniform margin follows
from the inclusion bounds of Section 4: if the old slope gap for every
proper rational T is at least $(b-a)\log p$, all new gaps are
nonnegative. This is a conservative certificate, not a necessary
condition. A sharper certificate uses the actual primary index bound
on each competitor instead. The local ledger can therefore help in a
bounded arithmetic-control search; it does not replace geometric
stability checks or produce a finite competitor set by itself.

With metric diag(1,4) and initial exponents (0,0) the horizontal
stage is canonical. Scaling both by one half preserves the flag;
doubling just the first generator ties slopes; multiplying it by four
reverses the order. The existing direct solver checks the actual stages
(not just their rank list).

```pycon
>>> metric = ((1,0),(0,4))
>>> for b in ((-1,-1),(1,0),(2,0)):
...     w = compare_exponents(metric,2,(0,0),b,(0,1,2))
...     print(w.inherited_flags()[1].canonical,tuple(len(s) for s in w.canonical_flags()[1]))
True (0, 1, 2)
False (0, 2)
False (0, 1, 2)
>>> compare_exponents(I,2,(0,0),(1,0),(0,2)).inherited_flags()[1].quotients[0].semistable
False

```

### Identical profiles need not give identical flags

In the square lattice, adjoin either the vertical half-axis or the
half-diagonal. Relative to the horizontal inherited flag, both stage
length profiles are (0,0,1), and both have projected determinants
(1,1/4). They differ in glue: the first new lattice has a short vertical
line, while the second is a rotated square with equal-length
orthogonal half-diagonal generators. Its canonical flag has only the
full stage. This is a failure even of the *whole inherited numerical
profile*, not merely the total index.

```pycon
>>> axis = compare_local(I,I,((1,0),(0,F(1,2))),2,(0,1,2))
>>> diagonal = compare_local(I,I,((1,F(1,2)),(0,F(1,2))),2,(0,1,2))
>>> axis.cumulative == diagonal.cumulative, axis.right_quotients == diagonal.right_quotients
(True, True)
>>> [tuple(len(s) for s in a.canonical_flags()[1]) for a in (axis,diagonal)]
[(0, 1, 2), (0, 2)]

```

Adjoin the horizontal half-axis instead: its canonical ranks agree
with the vertical half-axis and its index is two as well, but its
canonical line is different. In CCXVI at prime seven the two axial and
oblique codes have equal order and canonical ranks but distinct
stabilizer sizes. Numerical invariants, geometric subspaces, embedded
subgroups and typed maps are four different levels of evidence.

## 6. Category equations and previous chapters

For each positive stage take the actual common intersection and the
actual generated sum. The two paths K to L to J and K to M to J give
the same rational inclusion; integral coordinate matrices realize it.
The category equation records the diamond and its distributive
expansion. The typed diagram separately checks edge membership,
commutativity and the matrix rewrite. The terminal J here is the
stage sum, not the full global sum's section.

```pycon
>>> d, term = defect.diagram(2)
>>> d.check_term(term), d.check_commutes(term)
(True, True)
>>> d.prove_paths(('K','L','J'),('K','M','J')).verify(d)
True
>>> o,C = d.O,d.C
>>> d.verify_rewrite(term,o*((C('K')*C('L','M'))+(C('L','M')*C('J')))*o)
True

```

The tests negate one inclusion matrix (still an isometric embedding
with identical determinant, ranks and graph). The two composites no
longer agree. For nonnested L and M there need not be an integral
identity arrow between them: use this common reference diamond, not
a fictitious inverse of an inclusion. Composition of the signed index
ledgers is numerical cancellation; commutative typed diagrams verify
actual compositions where the inclusion arrows exist.

For CCXV's two square diagonals, generated sum to saturated join
has index two, so the sole full-space degree length is one at two.
The shared-axis example of CCXVI places the axis first, with squared
length three and horizontal squared lengths four. Glue adds the
horizontal half-diagonal, so the primary-stage orders are 1,1,2.
The inherited horizontal quotient determinant falls from 16 to 4,
while the axis remains unchanged. The horizontal canonical stage
now precedes the axis; the inherited flag is not canonical.

```pycon
>>> from lattice_filtration_equations.glue_extension import Enlargement
>>> from lattice_filtration_equations.transformations import Lattice
>>> s = section_sum(I,[(1,1)],[(1,-1)])
>>> e = Enlargement(s.inclusion)
>>> compare_local(e.block.gram,I,e.basis,2,(0,2)).graded
(1,)
>>> G = ((3,0,0),(0,4,0),(0,0,4))
>>> I3 = ((1,0,0),(0,1,0),(0,0,1))
>>> e = Enlargement.from_generators(Lattice('K',G),'L',2,[(0,1,1)])
>>> w = compare_local(G,I3,e.basis,2,(0,1,3))
>>> w.cumulative, w.left_quotients, w.right_quotients
((0, 0, 1), (Fraction(3, 1), Fraction(16, 1)), (Fraction(3, 1), Fraction(4, 1)))
>>> w.inherited_flags()[0].canonical, w.inherited_flags()[1].canonical
(True, False)

```

## 7. Source audit: local pairings versus finite Euclidean flags

The [original Alpöge–Anonymous–Claude release verification](https://math.mit.edu/~drew/alpoge-anon-claude/release/)
records the 12 December 2026 fifteen-project release, the 41 published
statements and independent checks. It reports successful statement
comparisons and kernel checks, with some independent checkers reaching
resource limits. It distinguishes acceptance of formal statements
from their intended meaning. The later [readable verification](https://math.mit.edu/~drew/alpoge-anon-claude/)
and [Luke Sernau's pinned rewrite](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16)
are separate artifacts. Sernau's README credits the original argument
to the authors and Claude, and the simplification to Sernau and Claude.
The rewrite pins Lean 4.36.0 and Mathlib; neither is imported here.
We inspected the pinned source and release verification, not rebuilt the
external projects or the fifteen original source archives.

- [`FiltrationPairing.lean`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean)
  defines a pairing on `RealFiltration L` for a `CompleteMetricLattice L`.
  Here L is an **order lattice**, not our module of integer vectors.
  It is an extension of `BusemannPairing`: nonnegative weight, an
  inner-product lower bound, positive homogeneity in the first input,
  and a four-point bound; `eq_lovasz` gives the finite-step weighted
  sum and `monotone_sub` the monotone difference on comparable inputs.
  See [`BusemannPairing.lean`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/BusemannPairing.lean)
  and [`RealFiltration/Basic.lean`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/RealFiltration/Basic.lean)
  for the definition of the Lovász extension, mean (dimension-weighted
  jumps), and shifting. At integer jumps $a_j$ the lattice of the
  filtration is generated by uniformizer powers $\pi^{-a_j}$: its
  exponent sign is opposite to ours. The local length is measured
  using the common intersection in a discrete valuation ring.
- `shift_right` gives the increase of the pairing under uniformly
  raising the second filtration by $c$: $c\nu \mathrm{mean}(y)$.
  `shift_left` first uses density of finite filtrations, `eq_lovasz`
  and `lovasz_shift`. `pair_indicator_top` follows by comparing constant
  jumps of both signs with the inner-product lower bound. Then the
  pairing with a constant is exactly the weighted inner product;
  `pair_add_inner_le_pair_coneAdd_of_pair_le` gives one inequality and
  the shift by negative c gives the reverse. The latter lemma uses a
  Lipschitz bound derived from four points and a cone-addition norm
  identity. The construction `ofTower` takes the ultralimit of such
  differences in valued reductions, and `atScales` passes to scaled
  limits. In a shared finite chart the analogous weighted sum
  $\sum_j w_j(a_j-b_j)$ changes by $c\sum_j w_j$ when b decreases
  uniformly by c. Our Lean proof works for arbitrary integer weights
  in that fixed chart; multiplying by $\log p$ is a written bridge.
  It is neither the general real `shift_right` nor a construction of
  the upstream pairing.
- [`QuotientVolume.lean`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/QuotientVolume.lean)
  proves `pair_sup_sub_pair_le` for a Busemann pairing on a CAT(0) cone
  with lattice order and `IsSortingLattice X 2`. Its additional input
  `mono` requires that the difference in pairings at comparable
  second inputs be monotone in the first. The comparison assumes
  $x\le z'$, $x\vee y\le w$, $w\wedge z\le y$. Writing b for the pairing,
  the conclusion is

```math
b(x\vee y,z)-b(y,z)\le b(x,z')-b(x\wedge y,z')+E(w,z),
```

  where $E(w,z)=b(w,z)-\nu\langle w,z\rangle$ is nonnegative excess.
  The proof lowers z to $m=w\wedge z$, using `sub_sub_inf_le_excess`
  (sorting-distance inequality, the inner-product lower bound and
  diagonal equality `pair_self`); monotonicity raises m to y and x
  to z'. The middle comparison uses `pair_le_mul_sq_add_sq`, derived
  from four points, plus submodularity of squared norms (`sort`).
  The subsequent `mul_relVal_le_submodularGap` uses the shift law and
  the four-point defect estimate `sub_sub_le_sqrt` on ultralimits;
  it includes both excess and a square-root error. A finite quotient's
  length for a nested change is monotone by injection (Section 4),
  but our Euclidean flags supply neither that pairing nor the excess
  and sorting hypotheses. Our signed sum-defect equality does not
  imply the upstream inequality, and vice versa. No claim about the
  global theorems arising from that framework is made here.

A closer comparison for the signed two-subspace identity in Section 4
is the identity-map example of
[`pair_indicator_add_index_le`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/Pairing.lean#L317-L343).
In our formula the initial saturation length bounds the sum of the two
section changes minus the changes at meet and join. The exact slack is
the final saturation length. The upstream theorem treats presented images
and requires a map of Rees lattices and four finiteness hypotheses.
Its [order valuation](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/Basic.lean)
is a monotone modular dimension. Its
[real filtrations](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/RealFiltration/Basic.lean)
are decreasing, left-continuous and have finite second moment.
Neither the four-point defect nor the pairing excess in those arguments
is identified here with the [shifted section index](shifted-sections.md).

The upstream results, elementary module theory, CCXV/CCXVI's local
models and earlier [relative-height](relative-lattice-height.md) and
[one-prime flag](one-prime-flags.md) results are the precedents. The
combined two-flag criterion, rank-two obstruction, local sum-defect
identity and identical-profile counterexample are written propositions
or worked observations of this chapter; no historical novelty is claimed.

## 8. Proof scope and reproducibility

[LocalDegrees.lean](../lean/LatticeFiltration/LocalDegrees.lean)
uses finite prefixes of integer-valued functions. `prefix_sub`,
`grade_step`, `grade_interval`, `grade_telescope`, `change_compose`, `grade_compose`,
`reference_independent` and `grade_reference_independent` prove the
signed ledger and cancellation. `meet_join` derives conservation
from coordinate maxima/minima; `index_product` multiplies coordinate
residue counts into the power of the accumulated natural width, and
`nested_width` proves the width is the signed length under the
coordinate inclusion hypothesis. `shift_right` is the weighted
integer sum proved by induction. `primary_intersection` recovers the
actual joint numerator membership and annihilator condition by
CCXVI's quotient preimage proof; `primary_stage` proves the analogous
identity for an arbitrary stage predicate. The actual cardinality interpretation
uses CCXVI's bounded representative theorem and the written cyclic
coordinate argument. The CCXV determinant theorem remains in its
integral Hermite chart model, with the conversion to our rational
metric given above. Prime factorization, exact-sequence cardinalities,
real logarithms, the two-flag criterion, Euclidean projection,
semistability and the upstream real pairing are not new Lean theorems.

The [implementation](../src/lattice_filtration_equations/local_degrees.py)
accepts exact rational square basis matrices, positive-definite rational
metrics and full strictly increasing flag ranks in a common flag chart.
It reuses the exact trial-division prime check and integer valuation
from the local path gauge; trial division is intended for small primes.
It checks HNF against both directions of rational transport, and the
squared determinant identities by direct projection. The exponent
entry point checks its closed-form ledger against the separate HNF
calculation. For nonnested lattices the intersection uses algebraic
duals. The whole glue enumeration is optional and bounded by CCXVI's
order limit. The solver for canonical flags retains its supported
shapes; the inherited flag checker covers rank-one and rank-two
quotients. Higher ranks can use the general bounded verifier with its
own resource limits. No general complexity, security or performance
claim is made. Neither Python execution nor Python correctness depends
on Lean.

The [regressions](../tests/test_local_degrees.py) compare 162 ordered
pairs of exponent lists, direct rational transports under integral
and rational chart changes, a smaller reference, Schur complements,
Smith normal forms and full finite residue boxes. They check primary
stage intersections, composition (including three nested typed maps), canonical directions and the typed
category equation, with negative controls. The following commands
also run in the repository's existing CI suite.

```bash
python -m lattice_filtration_equations.local_degrees
python -m doctest -v doc/local-degrees.md
python -m unittest discover -s tests -p test_local_degrees.py -v
lake build
lake env leanchecker -v LatticeFiltration.LocalDegrees
```

Continue with [Section 9 on shifted sums and adapted Smith bases](shifted-sections.md), then the [CCXVIII proposal — nonorthogonal Voronoi covering and quantization](continuation-prompt.md#local-degrees-and-adapted-filtrations--24-december-2026).
