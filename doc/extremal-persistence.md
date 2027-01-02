# CCXXX — Extremal geometry of arithmetic persistence

[Previous chapter](arithmetic-persistence.md#8-sharp-extrema-over-shapes) · [Research directions](research-directions.md#transferring-results-from-openai-math) · [Bibliography](../neighbors.md#extremal-geometry-of-arithmetic-persistence) · [Probability certificates](#10-exact-probability-certificates)

## 1. Questions and theorem map

A cheap line in a residual space can erase an old canonical stage.
So can a whole cheap plane, even if none of its lines is cheap.
How far can one decrease the gap from the universal threshold before
some shape causes more losses than a cube?

Use the increasing log-covolume convention of [CCXXIX](arithmetic-persistence.md#2-conventions-and-a-separator-lemma).
Logs are base two unless written $\ln$. Take any finite sequence of
canonical projected grades of positive ranks at most $n$, with strictly
increasing slopes $`\mu_i`$. Compare shapes after normalizing each grade
to volume one. A semistable shape has
$c(U)=\log\mathrm{covol}(L\cap U)\ge0$ on rational subspaces.
Use the uniform complete chain of steps of index $p$ from $M$ to $pM$,
$p$ prime. Survival means **every** old span stays canonical at **every**
step. Refinement is allowed. Set $T=\log p$ and
$`\theta_i=T-(\mu_{i+1}-\mu_i)`$. Split at negative allowances by
[Corollary 5.2](arithmetic-persistence.md#5-counting-complete-prime-chains).
Inside each component $`0\le\theta_i\lt T`$.

Write $`R_p(n)`$ for the infimum of the largest allowance in a strict
counterexample to cubic minimality, over all such data. Use the same ordered ranks and slopes for the cube.
The radius is infinite
for $n=1$. For $n\ge2$ put

```math
c_j=\frac1{2j}\log\frac{j^j}{(j+1)^{j-1}},\quad
c_*(n)=\min_{2\le j\le n}c_j,\quad
t_j=j^{1/(j-1)}-1,\quad
h_j=\frac12\left(\log(1+t_j)-\frac1j\log(1+jt_j)\right).
```

Here are the quantified candidates and the routes used to test them.

| Candidate | Strategy and result |
| --- | --- |
| For every prime, $`R_p(n)\ge\min(c_*(n),T/n)`$. | **False.** Keep all basis lines cheap and lower the cost of their sum-zero hyperplane. Already $`R_p(7)\le h_7\lt c_*(7)`$ for every prime (§4). |
| For every prime there is an absolute lower bound of order $1/n$. | **True.** Use four subspaces at a time, then two triangular changes of a random matrix. Section 6 proves $`R_p(n)\ge 6c_2/(5n-4)`$, with the comparison proved for strict allowances. |
| A regular simplex beats the cube at $`c_j`$ whenever $`jc_j\lt T`$. | **True for all primes**, even when a modified section can pay an index. Section 7 compares conditioned column counts. Thus $`R_p(n)\le c_*(n)`$ and $`R_p(2)=c_2`$, with failure at equality. |
| For fixed $n$, there is a prime-independent first obstruction for all sufficiently large $p$. | **True.** Section 8 identifies a finite geometric optimization. The first loss occurs at its endpoint. Section 9 solves it for all sufficiently large $n$. |

**Main large-prime conclusion.** For all sufficiently large $n$, whenever
$p\gt 32n\cdot 2^{2n}n^{4(1+\lfloor\log n\rfloor)}$,

```math
R_p(n)=h_n=\frac{\log n-\log\ln n+o(1)}{2n}.
```

The cube fails at that endpoint. The realizing shape and its rigidity
come from a rank-one change of the Gram matrix. The prime bound is
deliberately crude. For **every** prime, including fixed $p$, we get

```math
\frac{6c_2}{5n-4}\le R_p(n)\le c_*(n)
\sim\frac{\log n}{2n}.
```

In particular the radius tends to zero uniformly in $p$. The fixed-prime
bounds differ by a logarithm. We do not know the first failure or endpoint
behavior in general. Sections 5–6 and 8–9 give two different comparisons.
The first couples complete histories, the second compares one grade at
a time after conditioning.

## 2. Audit and reduction to sections

We checked [main at 40cbedd](https://github.com/kummahiih/python-lattice-filtration-equations/commit/40cbedd9bee47a19595d1d9366aae350c05d2f3d)
and the PR list through [410](https://github.com/kummahiih/python-lattice-filtration-equations/pull/410).
Here is an independent check of the parts used below. No correction to
the statements of [§8](arithmetic-persistence.md#8-sharp-extrema-over-shapes)
was needed.

* **Law and inequalities.** At each drop the first affected grade
  determines the defining form up to its arbitrary later coordinates
  after normalizing on that grade. The number of free entries counts
  remaining later letters, giving $`p^{\#\lbrace a\lt b:w_a\lt w_b\rbrace}`$
  over the word. Thus conditioning on a word leaves independent uniform
  internal flags. Each grouped flag visits every internal time, which
  is essential to factorization. The mean test is necessary because
  the two endpoints bracket the mean. The single adjacent swap of the
  reverse word isolates $(1,s-1)$ at a cut of widths $r,s$. For the
  complement bound the two maximal allowed states are $(r-1,0),(r,1)$.
  A mean-admissible pair $(a,b)$ can be reached by $b$ right then $a$
  left drops, finishing right then left. Other grades in reverse order
  cause no interference. These checks recover the three equality tests
  of [§6](arithmetic-persistence.md#when-are-the-bounds-exact), including
  the weak inequality for forced loss.
* **Volume defect.** Concatenate bases over the common section and
  project off it. If $`I=[L_{A+B}:L_A+L_B]`$, $`L_A=L\cap A`$, then

```math
c(A)+c(B)-c(A+B)-c(A\cap B)
=\log I-\sum_\nu\log\sin\phi_\nu .
```

  The remaining Gram determinant is the product of squared sines
  times the two projected squared volumes. The index has the indicated
  sign since the concatenated lattice is smaller. A cost sum below one
  implies exact integral addition, hence preservation of sum and meet
  modulo every prime by dimensions. Complementary dual sections have
  equal cost, by dualizing the metric quotient. In particular the dual
  is semistable.
* **Lemma 8.2.** A sum of intersections needs at most $n$ dimension
  increases, each intersection at most $n$ decreases. The resulting
  bound $K=n^3\epsilon$ is enough. In the triple argument, writing
  $D$ for the sum of pair intersections, the images of the three
  primed spaces have pairwise zero intersection modulo $D$ and each
  lies in the sum of the others. A nonzero relation would give a
  triangle, with some pair of unit directions having absolute inner
  product at least $1/2$. This contradicts the sine bound since
  $10K\le0.1\lt\log(2/\sqrt3)$. Distribution on these sums suffices
  for closure by expanding both sides one summand at a time. Integral
  exactness of joins then makes each join-irreducible lift free of
  relations with preceding lifts modulo its lower cover.
* **Theorem 8.1.** In the minimum proof both sides of each interior
  flag must use the same basis and its dual. For necessity the swap
  leaves only two one-dimensional test spaces, so an index-free
  witness reducing into either has rank one. For the maximum, a
  proper cheap witness fits in a hyperplane. Place it there and
  realize one of the two maximal allowed states above. Conversely
  every allowed state has at least one proper test space. For the
  root construction the independent-column argument gives $j+1$
  distinct nonzero minors, since the omitted column inside the basis
  differs in every replacement. The chord error for $\log(1+x)$
  is bounded below using $-f''\ge1/((n+1)^2\ln2)$.
* **Joint table and Theorem 8.3.** In the nested-pair count with
  $x\lt y$, the intersection with the prescribed $v$-space is inside
  its $(v-t)$-dimensional allowed part. The free graph goes from an
  $(x-z)$-space to a $(v-t-z)$-space, giving exactly the stated
  exponent. The other nesting requires disjoint coordinate sets.
  For the shape chart, a saturated prefix has quotient volume at most
  one. Rounding lifts leaves squared lengths at most $n(1+n/4)$.
  Trace at most $H=n^2(1+n)$ and determinant one give least eigenvalue
  at least $H^{1-n}$. Thus the stated exterior bound really covers
  all old sections of volume at most $p^n$. The zero kernel handles
  the whole quotient. Finitely many sign patterns suffice for the
  partition. Attainment of probability extrema alone needs only
  finitely many flags. Compactness alone would not ensure attainment
  for arbitrary discontinuous objectives.

For a normalized grade write $V=L/pL$, $W$ for its current descending
residual space and $`b_L(W)`$ for the first slope of its inverse image.
A bar denotes reduction of a saturated section. The modified cost in
$U$ is

```math
c(U)+T(\dim U-\dim(\bar U\cap W)).
```

Indeed the index is the size of the image modulo $W$. Dualizing gives
$`pS(W)^*=S_{L^*}(W^\circ)`$ for the two inverse images. Thus a cut fails
exactly when

```math
b_{L_i^*}(W_i^\circ)+b_{L_{i+1}}(W_{i+1})\le\theta_i .
```

Both terms are nonnegative. When $n\delta\lt T$, $`b_L(W)\le\delta`$
is equivalent to containment in $W$ of the reduction of some nonzero
$U$ of cost at most $\delta\dim U$. Call such a section **cheap** at
$\delta$. Only inclusion-minimal nonzero ones need testing. Finiteness
follows by discreteness of primitive exterior vectors.

**Cubic test.** A cubic section of rank $r$ containing no coordinate line
has squared volume at least $r+1$. Choose $r$ independent columns in
an integer row basis. Each can be exchanged for an outside column,
or a row combination isolates a coordinate. Apply Cauchy–Binet.
Consequently whenever $n\delta\lt T$ and
$2\delta\lt\log(n+1)/n$, cubic failure at any allowance up to $\delta$
requires and is implied by a coordinate line on each side.
The function $\log(r+1)/r$ decreases. In particular both strict
conditions hold in rank $n\ge2$ for $`\delta\lt 6c_2/(5n-4)`$.
Also $`c_*(n)\ge 6c_2/(5n-4)`$ since $`jc_j`$ increases from $`2c_2`$
by differentiation. We will also use this test on a
single grade while leaving the others unchanged.

## 3. Circuits and the first line obstruction

**Lemma 3.1 (circuit inequality).** For $j\ge2$ let $j+1$ lattice vectors be
minimally dependent of rank $j$. If their lengths are at most $a$
and the saturated span has volume $v$, then

```math
v\le a^j 2^{-jc_j}.
```

In a normalized semistable lattice, the maximum log length is therefore
at least $`c_j`$. Equality in this last assertion requires volume one,
every deletion an integral basis of the section, and a regular simplex
after signs. These conditions with the indicated volume suffice.

**Proof.** Write $X$ for the matrix of the vectors in orthonormal
coordinates in their span. Cauchy–Binet and trace give

```math
(j+1)v^2\le\det XX^t
\le\left(\frac{(j+1)a^2}j\right)^j .
```

Every maximal minor has absolute value an integer multiple of $v$.
Equality requires all indices one, all lengths $a$, and $XX^t$ scalar.
The kernel vector of signed minors has entries equal up to sign.
Thus after signs $X^tX$ is a scalar times the projection off the
all-ones vector. This also proves the converse. $\square$

The normalized dual root lattice $`A_j^*`$ realizes equality. Project
$\mathbb Z^{j+1}$ off the all-ones vector and multiply by
$(j+1)^{1/(2j)}$. Any $j$ projected coordinate vectors are a basis,
the sum vanishes and their log lengths are $`c_j`$. To see semistability,
the dual is the normalized sum-zero lattice $`A_j`$. Its squared section volumes in rank $r$ are at least $(r+1)/(j+1)^{r/j}$ by the cubic
test before rescaling. This is at least one by concavity.
At $`\theta=c_j`$ and $`jc_j\lt T`$, the first $j$ directions already
cover every cubic failure in the right grade of a pair $(1,j)$.
After $j-1$ right drops take the last simplex line as residual,
then drop the left, then finish the right. The extra line survives
reduction distinctly at every prime and causes strict loss. Section 7
removes the index condition.

**Lemma 3.2 (compatibility of short lines).** For $n\ge2$ and $`0\le\delta\lt c_*(n)`$
the primal lines of length at most $a=2^\delta$ are independent,
as are the dual lines. The nonzero pairings form a matching with
values $\pm1$ on primitive generators. If $n\delta\lt T$, both
lists can be included in a basis and its dual over $`\mathbb F_p`$.

**Proof.** Dependence would supply a circuit. Pairings are integers of
absolute value at most $a^2\lt2$. If two primal vectors pair to one
with a short covector after signs, their sum has squared length at least
$4/a^2$. Their area is at least one, so their inner product is at most
$\sqrt{a^4-1}$. Hence $2/a^2\le a^2+\sqrt{a^4-1}$, forcing
$a^4\ge4/3$, a contradiction. Interchange primal and dual.
Each list keeps its rank modulo $p$ since its index in its saturation
is at most $a^n\lt p$. Split off the paired coordinates. In the
remaining space extend the unpaired vectors inside the common kernel
of the remaining forms, then lift a dual basis from the quotient.
$\square$

## 4. A hyperplane before the simplex

**Theorem 4.1.** For $j\ge2$ and $`jh_j\lt T`$ there is a strict
counterexample at $`\theta=h_j`$ on ranks $(1,j)$. In particular both
proposed bounds involving $`c_*(n)`$ fail, even under $`nc_*(n)\lt T`$.

**Proof.** Use the Gram matrix on $\mathbb Z^j$

```math
G(t)=(1+jt)^{-1/j}(I+t\mathbf1\mathbf1^t),\qquad 0\le t\le1 .
```

Its determinant is one. Before the scalar normalization, a section of
rank $r$ containing exactly $k$ coordinate lines has squared volume
at least $(1+r-k)(1+kt)$. In the standard metric split off the $k$
lines integrally and use §2 on the remainder. The rank-one change
multiplies the squared volume by $`1+t\|\mathrm{proj}_U\mathbf1\|^2`$.
This proves the claim and gives a lower bound $1+rt\ge(1+jt)^{r/j}$.
Thus all these shapes are semistable.

The basis lines have squared length $(1+t)/(1+jt)^{1/j}$,
and the sum-zero hyperplane has squared volume
$j/(1+jt)^{(j-1)/j}$. Their slopes coincide at $`t=t_j\le1`$,
since $`(1+t_j)^{j-1}=j`$. This value is $`h_j`$. The line slope
increases and the hyperplane slope decreases with $t\gt0$.
Moreover $`2jh_j=\log(j(1+t_j)/(1+jt_j))\lt\log j`$.

Couple the right flags by the displayed basis. The cubic test applies,
so every cubic failure still occurs. Drop the right once to the
sum-zero hyperplane modulo $p$, then the left, then the rest of the
right. No coordinate vector lies in that hyperplane. Before the left
drop the cut is safe, and after it the right endpoint is nondecreasing.
Thus the cube passes the whole word while the deformation fails at
the left drop. This event has positive mass. In fact the probability
difference is exactly

```math
\frac{p^{j-1}}{1+p+\cdots+p^j}\frac{p-1}{p^j-1}.
```

Indeed a section without a coordinate line has squared volume before
normalization at least $r+1$, greater than $`(1+t_j)^r`$ for
$r\lt j-1$. At $r=j-1$ equality requires its projection of
$\mathbf1$ to vanish, hence the very hyperplane used above.
It can give extra failure only when exactly one right drop precedes
the left. The two factors count that word and that residual space.

For $j=7$, $`c_*(7)=c_2`$ by integer powers and $`7c_2\lt1`$.
To verify $`h_7\lt c_2`$, use $`1+t_7\gt 69/50`$ by sixth powers,
then $(7(69/50)/(7(69/50)-6))^2\lt(4/3)^7$.
This refutes the conjecture for every prime. More generally
$`j t_j=\ln j+o(1)`$ and
$`2jc_j=\log j-\log e+o(1)`$, giving the asserted asymptotic for $`h_j`$.
Both sequences eventually decrease, so $`c_*(n)=c_n`$ eventually.
For example extend the formulas to real $x$. For $u=\ln x/(x-1)$,
$x(e^u-1)=\ln x+O((\ln x)^2/x)$ and its derivative is
$1/x+O((\ln x)^2/x^2)$ by the exponential expansion and its derivative.
The numerators of $`2h_x,2c_x`$ when written over $x$ tend to infinity
and have derivatives $O(1/x)$. $\square$

If $`jh_j\ge T`$, both shapes already fail at this one-drop state
by the full mean. The geometric witness alone then gives no strict
comparison. This explains why the index restriction matters.

**Rational witness.** The [exact check](../research/extremal_persistence.py)
uses $j=7$, $t=7/18$ and the unnormalized right Gram matrix
$p^2(I+t\mathbf1\mathbf1^t)/(1+t)$ after a unit line. Put $u=1+t$.
Then $2^{14\theta}=u^7/(1+7t)$, whose square is below $(4/3)^7$.
Here $u^r\lt r+1$ through rank five and $7\lt u^6\lt8$.
In rank six a coordinate-free hyperplane has primitive normal with
all entries nonzero. Its original squared volume is the normal's
squared length, so only a sign vector can qualify. Mixed signs add
at least $t(49-25)$ under the rank-one change by the projection
formula. Thus only the sum-zero hyperplane adds a failure, just as
at the exact wall. Run `python -I -S research/extremal_persistence.py`
to obtain $90469/1003935$ versus $347/3937$ at $p=2$ and to check
the rational tail estimates in §7.

**Proposition 4.2 (sharp hyperplane inequality).** Suppose $k\ge2$ independent
lattice vectors in a normalized semistable lattice have length at most
$a$, and a hyperplane of their span misses all their lines and has
volume at most $a^{k-1}$. Then $`\log a\ge h_k`$. At equality those
vectors are an integral basis of a volume-one section and their Gram
matrix is $`G(t_k)`$ up to signs.

**Proof.** Let $x$ be the sum of squared lengths of their projections
to the normal line inside the span. Each projection has length at
least $a^{-(k-1)}$ by adjoining the vector to the hyperplane lattice.
In the frame operator (sum of outer products), the normal entry is
$x$, and the determinant is at least one. Schur complementation and
trace imply

```math
ka^2\ge x+(k-1)x^{-1/(k-1)},\qquad x\ge ka^{-2(k-1)} .
```

It suffices to consider $`\log a\le h_k`$. Then the latter lower bound
is greater than one since $`2(k-1)h_k\lt\log k`$. Substitute it into
the increasing function on the right. Rearrangement gives

```math
a^{2k}\ge\frac{k}{k-(k-1)k^{-1/(k-1)}}=2^{2kh_k}.
```

Equality forces determinant one, equal projection lengths, vanishing
cross block and a scalar tangential block. Sign the vectors so the
normal projections agree. The normal eigenvector in coefficient
coordinates is then $\mathbf1$, and the eigenvalues $x$ and
$x^{-1/(k-1)}$ give precisely the claimed matrix. $\square$

## 5. How much simultaneous adaptation survives?

A family is adapted if its members are coordinate subspaces in one
basis. Over $\mathbb Z$ this means the basis generates the whole lattice.
We first give the local result needed for probability.

**Theorem 5.1 (four subspaces).** In a normalized semistable lattice,
any four subspaces each of cost strictly below $`c_2`$ are simultaneously
adapted over $\mathbb Z$, hence over $\mathbb Q$ and modulo every
prime. The individual bound is sharp already for three subspaces.
More precisely a nondistributive triple costs at least $`3c_2`$ in
total. If all triples of four are adapted over $\mathbb Q$ but the
four are not, the total is at least $`4c_3`$.

**Proof.** Here are details of the linear algebra criterion we use.
For generators $`A_i`$ write $`H_C=\bigcap_{i\in C}A_i`$, $`H_\varnothing=V`$.
The criterion is

```math
H_C\cap\sum_{i\in J}A_i=\sum_{i\in J}H_{C\cup\lbrace i\rbrace}
\qquad(C\cap J=\varnothing).
```

This is the sum-intersection test discussed by
[Klyachko](../neighbors.md#extremal-geometry-of-arithmetic-persistence).
To check sufficiency, in each $`H_C`$ lift a basis modulo the sum on
the right for $J=C^c$. In the integral case require also that the
sum of sections there is saturated. Descending induction on $`\lvert C\rvert`$
gives spanning by lifts from supersets. Their total number is the
ambient dimension. Indeed the dimension of the right side is the
inclusion-exclusion sum of the dimensions of $`H_{C\cup S}`$ over
nonempty $S\subseteq J$. Add one term $i$ at a time. Its overlap
with the preceding sum is $`H_{C\cup\lbrace i\rbrace}`$ intersected
with the preceding sum of original generators by the test, so
induction applies. In the total number of lifts each nonempty index
set now cancels by the binomial identity. This proves the criterion.

We establish the two cost bounds together. Take $m=3$ or $4$,
assuming every proper subfamily adapted over $\mathbb Q$.
Let $`B_i`$ be the sum of all $`A_i\cap A_j`$ for $j\ne i$, and
$`B=\sum B_i`$. Then $`B\cap A_i=B_i`$. Indeed the nonincident pairs
lie in the sum of all $`A_k`$ except $`A_i`$ and one other fixed $`A_j`$,
so use adaptation on the proper family omitting $j$. Also

```math
\sum_i c(B_i)\ge 2c(B).
```

In adding the $`B_i`$ in order, submodularity charges the final sum and
all overlaps with preceding sums. The overlaps together span $B$,
since every pair intersection occurs at its later index. Their costs
therefore sum to at least $c(B)$.

Put $`E_i=A_i+B`$, $`E=\sum E_i`$, $`F_i=E_i\cap\sum_{j\ne i}E_j`$,
$`F=\sum F_i`$. Any $m-1$ of the $`E_i/B`$ sum directly. In fact their
$`B_i`$ already span $B$, so a relation modulo $B$ can be adjusted to
a relation in that proper subfamily, where each term belongs to its
$`B_i`$. The kernel of addition on all the $`E_i/B`$ thus maps injectively
to each summand, with image $`F_i/B`$. Write $q$ for its dimension.
Any $m-1$ of the $`F_i/B`$ span $F/B$ directly. Submodularity gives

```math
\sum_i c(A_i)\ge\sum_i c(E_i)-(m-2)c(B)
\ge c(E)-c(F)+\sum_i c(F_i)-(m-2)c(B).
```

For the second inequality add the $`E_i`$ to $F$ successively. Each
overlap is exactly $`F_i`$, since $`F\subseteq\sum_{j\ne i}E_j`$.

In the metric quotient $F/B$ let $`v_i`$ be the section volumes on
$`F_i/B`$ and $v=2^{c(F)-c(B)}$. For $q\gt0$ use orthonormal column
frames $`X_i`$ on these planes. Every concatenation omitting $i$ has
absolute determinant $`D_i\ge v/\prod_{j\ne i}v_j`$ by the integral
index. We claim

```math
\left(\frac m{m-1}\right)^{(m-1)q}
\ge\det\sum_i X_i X_i^t
\ge m^q\left(\prod_i D_i\right)^{2/m}.
```

The first bound is trace. For the other, express $`X_m`$ in the basis
of the first $m-1$ frames by block rows $`Z_i`$ and put $`Z_m=I_q`$.
The middle determinant is $`D_m^2\det\sum Z_i^tZ_i`$ by
$\det(I+ZZ^t)=\det(I+Z^tZ)$. Also $`D_i=D_m\lvert\det Z_i\rvert`$.
Conjugate the summands by the inverse square root of their sum.
Their determinants to power $1/q$ now sum to at most one by trace.
Apply arithmetic-geometric mean to get the claim.
Taking logs gives
$`\sum\log v_i\ge m\log v/(m-1)+mq c_{m-1}`$, also true for $q=0$.
Consequently

```math
\sum_i c(A_i)\ge c(E)+\frac{c(F)}{m-1}
+\frac{m-2}{m-1}c(B)+mq c_{m-1}.
```

If the total is below $`m c_{m-1}`$, then $q=0$, so
$`A_i\cap\sum_{j\ne i}A_j=B_i`$ for every $i$. This settles triples.
For four, use the same result on the dual annihilators as well.
Only the two-against-two case of the criterion remains. A vector
$`x\in(A_1+A_2)\cap A_3\cap A_4`$ annihilates every pair intersection
of dual annihilators, hence annihilates
$`A_1^\circ\cap(A_2^\circ+A_3^\circ+A_4^\circ)`$.
Thus $`x\in A_1+(A_2\cap A_3\cap A_4)`$, giving the required
distribution by subtraction.

Finally $`c_3\gt c_2`$. With individual costs below $`c_2`$ all these
tests hold. For the integral lifts the right side uses at most
$`(4-\lvert C\rvert)(\lvert C\rvert+1)\le6`$ generator costs in total, so has exact
integral sums since $`6c_2\lt1`$. The triangular lattice realizes the
three-line threshold, and the four simplex lines in rank three realize
the four-way total bound with adapted triples. $\square$

**Corollary 5.2 (full families).** In rank $n$, any family of sections
of cost at most $\tau$ is integrally adapted if
$`(2n+1)\tau\lt3c_2`$. This includes the primal family
$`\mathcal F_\delta`$ together with the annihilators of its dual
counterpart when $\tau=(n-1)\delta$, ignoring the two ends.

**Proof.** For the criterion, trim the intersection and the sum to
at most $n$ generators each by dimension. Distribute the intersection
over the sum by the triple result, using as the other two spaces a
partial sum and the next generator. Their combined cost with the
intersection is at most $(2n+1)\tau$. For exact integral addition,
each new term costs at most $(n+1)\tau$, and the preceding sum,
already identified with an intersection with a partial sum, costs
at most $2n\tau$. Their total is below one. Redundant original
generators do not affect spanning. $\square$

**Limits of these notions.** In normalized $`A_n`$ the $n+1$ hyperplanes
annihilating the dual simplex lines have cost $`c_n`$ each. At
$`\delta=c_n/(n-1)`$ full adaptation fails over both fields and
integrally, since the normals stay distinct at every prime.
Nevertheless for $n\ge3$ each hyperplane contains one of the basis
lines $`e_i-e_{i+1}`$, $1\le i\le n$. For the whole $`\mathcal F_\delta`$
at this allowance, the lower bound in §3 on section volumes divided
in logs by rank decreases strictly to the value at $n-1$.
Equality there requires a shortest dual vector. In the projection
model a nonconstant integer vector has squared projected length
$`\sum_{i\lt j}(x_i-x_j)^2/(n+1)\ge n/(n+1)`$, with equality only at
one exceptional coordinate differing by one, up to translation.
Thus those are all the proper cheap sections. For large $n$ the
failure of adaptation lies strictly inside the cubic range proved next.

For general arrangements, independent rational lines $`e_1,e_1+q e_2`$
with $q\gt1$ need not be integrally adapted, even if they remain
independent modulo $p$. Three rational lines $`e_1,e_2,e_1+p e_2`$
are adapted after reduction but not rationally. For a converse
failure take three independent lines $`e_1,e_2,e_1+e_2+p e_3`$.
They acquire a circuit modulo $p$. Even domination of the **one-sided**
hit history need not imply a hitting basis. Put three distinct lines
of a plane in a three-space over $`\mathbb F_p`$. At residual dimension
one the hit counts equal those of the cube. At dimension two the union
of the three pencils has $3(p+1)-2$ members, **more** than the
coordinate count $3(p+1)-3$. Instead embed the same three lines
in dimension four. At each positive codimension $h$, if $a,b$ are
the containment probabilities for a fixed line and plane respectively,
their union has probability $3a-2b$, at most $4a-6b$ when $4b\le a$.
For nonzero residual dimension $b/a\le1/p$, so $p\ge5$ suffices by Bonferroni. The zero space hits neither family. At codimension
zero both hit. Couple the last hit times by a common uniform quantile,
then sample conditional flags. No basis can hit the three dependent
lines. These last arrangement examples concern logical implications,
without claiming that they are entire cheap families.

## 6. A uniform comparison by changing the random flag

**Theorem 6.1 (two-sided comparison).** On each vulnerable cut with
larger incident rank $m\ge2$ suppose

```math
0\le\theta_i\lt 6c_2/(5m-4).
```

There is no further restriction between lines. Cubic grades attain
the minimum. More strongly, keeping the word fixed, there is a
coupling in which every failed adjacent endpoint test at every time
also fails for the cube. One may test only a chosen set of qualifying
cuts, ignoring the rest. With all cuts tested, passing all these tests
at every prefix is equivalent to survival.

For the probability of passing the chosen tests averaged over words,
a shape minimizes exactly when each incident side of rank $r$
supplies $r$ short lines and the following bound holds at every tested
cut. Add the **largest left dual** log length to the **largest right
primal** log length. This sum must be at most the cut allowance.
Here short means at most that cut's allowance in logs.

A local test can pass even when the corresponding old span disappears
after another cut fails. For example, take $p=2$, squared axis lengths
$(1,2,3)$ and double the first axis. The second test still compares
$2$ with $3$ in squared lengths. The new squared lengths are $(4,2,3)$,
so the canonical plane now spans axes two and three. The selective
comparison concerns the local tests. Section 10 enforces enough
additional tests to guarantee survival of the entire flag.

We first isolate the weaker incidence hypothesis behind the bound.
Use the paired finite spaces $`V,V^*`$ of one grade. For each of two
families of nonzero witnesses in $`V,V^*`$ take all their partial
sums including zero. Suppose **any four** spaces drawn from the
primal sums and annihilators of dual sums are adapted together,
allowing repeats. The following argument needs only the indicated
distributive identities, so even this hypothesis can be relaxed.

**One-sided change.** Give $V$ ordered coordinates. Assign each
witness to its last nonzero slot $i$. Suppose any two assigned to
$i$ share a vector of last slot $i$. Write a uniform complete flag
as kernels of successive row prefixes of a uniform invertible
matrix $X$. There is a measure-preserving triangular change
$X\mapsto XB$ such that if a prefix kills a witness at $i$, it
kills column $i$ of $XB$.

Indeed with columns before $i$ exposed, a witness $U$ is eligible
through prefix length $h$ if that prefix kills its intersection
with the first $i-1$ slots. Choose one eligible through the longest
prefix, breaking ties deterministically. For column $i$ use $Xv$,
where $v$ is a fixed vector in that witness with last coefficient
one. For empty groups use $`e_i`$. This is a translation by a
combination of earlier columns determined by those columns alone,
so is invertible by recursion and preserves uniformity on invertible
matrices. If a prefix kills $U$, normalize a shared vector in $U$
and the chosen witness at slot $i$. Its difference from $v$ belongs
to the earlier part of the chosen witness and is killed as well.
This proves the assertion simultaneously at all times.

Such an order always exists when triples of partial sums distribute.
From the family span $P$ take a maximal proper partial sum $H$ and
recurse inside it on the members contained there. Every remaining
$U$ has $U+H=P$. For two such,
$(U\cap U')+H=P$ by distribution. In any basis extending $H$ to
$P$ this gives the shared vector at the last slot. Extend to the
ambient space if necessary.

**Two-sided change.** Apply this recursion first to the primal
family, giving layers

```math
0=P_0\subsetneq P_1\subsetneq\cdots\subsetneq P_l=V,
```

appending the ambient space if needed. A primal witness assigned
to layer $j$ projects onto $`P_j/P_{j-1}`$, as does each pair
intersection there. For each dual witness $D$ choose the **last**
$j$ for which $`D_j=D\cap P_{j-1}^\circ`$ is nonzero. Put
$`E_j=\sum D`$ over original dual witnesses assigned strictly earlier.

First $`E_j\cap P_{j-1}^\circ=0`$ by distributing intersection over
partial sums. Thus $`P_{j-1}+E_j^\circ=V`$. Choose a complement $`Q_j`$
of $`P_{j-1}`$ in $`P_j`$ inside $`E_j^\circ`$. The shrunk witness $`D_j`$
acts only on $`Q_j`$, since earlier layers are in its kernel and later
ones annihilate $D$. Within $`Q_j^*`$ the shrunk dual family has the
one-sided property above. Indeed sums of these witnesses are
$`S\cap P_{j-1}^\circ`$ for partial sums $S$ of the original group.
Any three such intersections are adapted by the four-space
hypothesis in the dual. Restriction to $`Q_j`$ is injective on their
total sum. Order the dual coordinates by the one-sided recursion,
then **reverse** the order when labeling the primal slots of $`Q_j`$.

In each layer choose the **first** primal coordinate $e$ in this
labeling. Shrink every primal witness assigned there to

```math
\widetilde U=U\cap E_j^\circ\cap(P_{j-1}+\langle e\rangle).
```

For $X=U$ or $U\cap U'$ with two original witnesses in this layer,
$`X\cap E_j^\circ`$ still projects onto the whole layer. Indeed
$`(X\cap E_j^\circ)+P_{j-1}=(X+P_{j-1})\cap(E_j^\circ+P_{j-1})`$
by the four-space hypothesis. Thus the shrunken family has the
shared-vector property at that first slot.

Apply the one-sided change to the shrunken primal family. Each
changed column adds an earlier-layer vector annihilated by all
earlier assigned dual witnesses. Shrunk dual witnesses at the
same or later layers already annihilate that vector. Hence $B^t$
fixes every shrunk dual witness pointwise. With $Y=XB$, the
annihilators of its prefix kernels are the prefix row spans, or
kernels of the complementary **suffix** rows of $Y^{-t}$.
Their containment of shrunk dual witnesses is unchanged.
Apply the one-sided change to $Y^{-t}$ reading rows backwards
and columns in reverse order within each layer. This right
multiplication by $C$ is block diagonal, lower unitriangular within
each layer. The resulting primal matrix $YC^{-t}$ retains the
first column of every layer. This proves both implications on one
uniform flag. If a witness is shrunk, containment of the original
always implies containment of the smaller nonzero witness.

**Verification of the incidence hypothesis.** In rank $r\ge2$ take
$\delta$ to be the maximum of the qualifying incident allowances
(or zero), and use just the minimal nonzero cheap sections on each
side. Put $d(U)=\delta\dim U-c(U)$. A minimal witness $U$ has
$d(U)\ge0$ and every proper section of it has $d\le0$. When adding
$U$ to a partial sum $S$ not containing it,

```math
d(S+U)\ge d(S)+d(U)-d(S\cap U)\ge d(S).
```

Hence every proper partial sum has cost at most $`(r-1)\delta\lt c_3`$,
since $`6c_2/5\lt c_3`$ by integer powers. More strongly, for any
subspace $I$ inside such a sum $A$, start with $I$ and add all
generators of $A$ in turn. The same proof gives

```math
c(A)-c(I)\le\delta(\dim A-\dim I).
```

This extra inequality lets us go beyond the individual threshold
in Theorem 5.1. In a triple of primal sums and annihilators of dual
sums, at least two are on the same side. Dualize the whole triple
if necessary so that $`A_1,A_2`$ are primal sums. Put
$`I=A_1\cap A_2`$. In the proof of Theorem 5.1 for triples, the
second overlap when adding the $`B_i`$ contains $I$ and equals it
since $`B_i\subseteq A_i`$. Thus besides $`\sum c(B_i)\ge2c(B)`$
we have $`\sum c(B_i)\ge c(B)+c(I)`$. Averaging these two bounds
adds $`(c(I)-c(B))/2`$ to the right of the final cost inequality
there. A nondistributive triple would therefore require

```math
3c_2+\tfrac12 c(I)\le\sum_{i=1}^3 c(A_i).
```

Write $`a_i=\dim A_i`$ and $`k=\dim I`$. We may take the first two
spaces proper, since a triple containing the ambient space distributes.
Use the stronger inequality on $`A_1`$ with weight one half and
the usual cost bounds on the rest. The third may come from the dual.
As $`k\ge a_1+a_2-r`$ we obtain

```math
3c_2\le\delta(a_1+a_2+r-1-k/2)
\le\delta(5r-4)/2\lt3c_2,
```

a contradiction. Hence all triples are adapted. Each four now
have total cost strictly below $`4c_3`$, so are rationally adapted
by Theorem 5.1. The integral lifting proof there still works since
$`6c_3\lt1`$. The partial sums themselves reduce exactly by §2.
This verifies the four-space hypothesis modulo $p$.

Since $r\delta\lt T$, every small modified endpoint supplies a witness. Cubic failure follows whenever the two output
spaces contain coordinate lines. For lines the comparison is
automatic. Independent changes within the grades and the same
word now prove the claimed coupling.

**Equality.** In a component of qualifying cuts, equality of total
probabilities forces agreement on every positive-mass outcome.
At a particular cut take the single adjacent swap of the reverse
word. Only one state is at risk, with a uniform left annihilator
line and an independent uniform right residual line. The cube
fails on exactly the product of the two ranks in line pairs.
On each side a failure requires a short line since there is no
index and a witness must fit in dimension one. Lemma 3.2 bounds
the two counts by the ranks, with distinct reductions. Equality
forces both lists full and every pair affordable. Conversely
Lemma 3.2 applied to the larger incident allowance gives compatible
bases for the full lists (nested lists of full size agree).
Their pairs force every cubic failure in this basis coupling.
Together with the minimum bound this proves equality. At allowance
zero Hadamard gives the earlier orthogonality criterion. $\square$

The two maxima must come from opposite sides. For example, take
$p=2$, ranks $(1,2)$, right Gram matrix
$`\begin{pmatrix}17&8\cr8&17\end{pmatrix}/15`$ and allowance
$`\theta=\tfrac12\log_2(17/15)\lt c_2`$. The determinant is one.
Both right axes cost $\theta$, and a vector with both coordinates
nonzero has squared length at least $18/15$ by the smallest eigenvalue.
The left dual line costs zero. Thus every cross pair is affordable even
though the two right costs add to $2\theta$. The
[direct flag check](../tests/test_probability_bounds.py) finds five
surviving flags out of 21 for this shape and for the cube.

A fixed simultaneous hitting basis would have sufficed, since every
contained witness would then contain a coordinate line. The proof
uses only a pairwise lifting condition and preserves the joint law.
It proves no necessity of a fixed hitting basis for actual lattice
families. The distinction matters even for the radius. Full adaptation
is already lost at order $(\log n)/n^2$ in §5, whereas probability
comparison holds at order $1/n$.

## 7. Competing cubic failures at small primes

**Theorem 7.1.** For the two grades of ranks $1,j$ with $j\ge2$ and
gap $`T-c_j`$, the normalized simplex lattice $`A_j^*`$ in the second
grade gives strictly smaller survival probability than the cube,
for **every** prime. The comparison holds weakly conditional on each
word, strictly for the word with exactly $j-1$ right drops before
the left drop.

**Proof.** Write $`\theta=c_j`$, $D=j\theta/T$ and $m=\lfloor D\rfloor$.
Use the first $j$ simplex generators as a basis. For a word with
$h$ right drops before the single left drop, only the instant of
the left drop needs testing. Before it the left endpoint is its
original slope and afterwards the right first slope can only rise.
Failure is $`b_L(W)\le\theta`$ for a uniform space $W$ of codimension $h$.
Both shapes fail for $h\le D$ by the full mean, and both pass at
$h=j$. Every word has positive mass. We compare the remaining
$D\lt h\lt j$ under the same $W$. Write $W=\ker H$, where $H$ is
a uniform full rank $h\times j$ matrix over $`\mathbb F_p`$.

A zero column forces both shapes to fail. The simplex also fails
when all columns are nonzero and their sum vanishes. We bound the
competing cubic failures with no zero columns. In the old cubic section
underlying a witness to such a failure split off its $k$ coordinate lines, leaving
a section of rank $s$ containing no coordinate line. The latter has
squared volume at least $s+1$. Indeed, in a row basis choose $s$
independent columns. Each can be exchanged for some outside column,
since otherwise a row combination isolates that coordinate. Count
the resulting distinct nonzero integral minors by Cauchy–Binet.
The assertion includes $s=0$. Since $\log(s+1)/s$ decreases for
$s\gt0$ and $2\theta\lt\log(j+1)/j$, its cost exceeds $s\theta$
when $s\gt0$. If $t$ is the rank of the image of the whole old
section under $H$ modulo $p$, its modified cost therefore satisfies

```math
(k+s)\theta\ge tT+\tfrac12\log(s+1)\ge tT+s\theta .
```

Consequently $k\gt0$ and $1\le t\le m$, since no column vanishes.
Some $t$-space contains at least $tj/D$ columns. In particular
if $m=0$ there is no competition, and at $h=j-1$ the line spanned
by the all-ones vector supplies strictness.

Suppose $m\ge1$. Write $N=p^h$ and first draw the $j$ columns
independently and uniformly **nonzero**. Compare events intersected
with full rank before dividing by its common probability. The simplex
event of zero sum and full rank has probability at least

```math
\frac{1}{N-1}\left(\Pr(\text{first }j-1\text{ columns span})
                        -\frac1{N-1}\right).
```

Indeed the first $j-1$ columns sum to zero with probability at most
$1/(N-1)$ by exposing the penultimate column last among them.
The spanning probability is at least
$`\prod_{i=1}^h(1-p^{-i})\gt1/4`$, by considering the first $h$
columns and bounding the tail product from $i=3$ below by
$`1-\sum_{i\ge3}2^{-i}`$. For $N\ge8$ this gives more than
$0.1/N$ for the event. When $N\le16$, a union bound over
hyperplanes gives spanning probability at least
$1-N2^{1-j}\gt0.96$ as $j\ge10$ below. This gives more than
$0.8/N$ for the event throughout $4\le N\le16$.

A union bound for the competing cubic event, even without requiring
full rank, gives probability at most $`E_h/N`$, where

```math
E_h=N\sum_{t=1}^m [h,t]_p
    \Pr\bigl(\mathrm{Bin}(j,q_t)\ge ja_t\bigr),\qquad
q_t=\frac{p^t-1}{N-1},\quad a_t=\frac tD .
```

We verify $`E_h\lt0.1`$ except possibly for $p=2,m=1,h\le4$, where
$`E_h\lt0.8`$ suffices. This proves strict comparison on all the
remaining words when $m\ge1$.

**Tail estimates.** It suffices to start at $h=m+1$. In fact as
$h$ increases by one, the Gaussian coefficient grows by at most
$2p^t$ and $`q=q_t`$ falls to at most $q/p$. By monotonicity of the
binomial tail, compare with parameter $q/p$. For counts at least
$`ja_t`$ the likelihood ratio is bounded by

```math
p^{-ja_t}\left(\frac{1-q/p}{1-q}\right)^{j(1-a_t)}
\le p^{-j(a_t-q)/(1-q)}\le p^{-j(a_t-q)},
```

using $1-1/p\le\ln p$ and $`a_t\gt q`$ as verified below. Hence
$`E_{h+1}/E_h\le\max_t 2p^{t+1-j(a_t-q_t)}`$.
Put $`b=\min_t(a_t-q_t)`$ at $h=m+1$. All bounds below give
$jb\ge m+2$, enough for monotonicity.

The function $D$ increases with $j$ by differentiation, and
$j=p^{2D}(1+1/j)^{j-1}$. Thus $m\ge1$ implies $j\ge10$ by testing
$j=9,p=2$, and $j\ge2p^{2m}$. We use the binomial tail bound
$\exp(-2jb^2)$, obtained by exponential Markov since the log moment
generating function of a centered Bernoulli has second derivative
at most $1/4$. For fixed $h,t$ the ratio $`q_t`$ decreases with $p$
by comparing the geometric sums.

* When $m\ge3$, $j\ge128$, so $j\ge(8/3)p^{2m}$.
  By concavity of $`t/(m+1)-q_t`$ the endpoint bounds give
  $b\ge\min(1/(m+1)-1/(2^{m+1}-1),m/(m+1)-1/2)\ge11/(15(m+1))$.
  Using $`[h,t]_p\le4p^{t(h-t)}`$ by the same product estimate,
  we get

```math
E_{m+1}\le4m p^{m+1+(m+1)^2/4}
\exp\left(-\frac{16}{3}\left(\frac{11}{15}\right)^2
                  \frac{p^{2m}}{(m+1)^2}\right)\lt0.1 .
```

  To check the last inequality, the magnitude of the exponent
  exceeds $11$ at $m=3,p=2$, while $30720\lt2.7^{11}$.
  Each unit increase of $m$ multiplies that magnitude by at least
  $64/25$, while the log of ten times the prefactor grows by a
  factor below two. For fixed $m$, the log of ten times the
  prefactor grows at most proportionally to $\ln p$, slower than
  $p^{2m}$ on $p\ge2$.
* For $m=2,p\ge3$ use $b\ge4/21$ and
  $`E_3\le4p^5\exp(-4p^4(4/21)^2)\lt0.1`$.
  For $m=1,p\ge5$ use $b\ge1/3$ and
  $`E_2\le2p^3\exp(-4p^2/9)\lt0.1`$.
  In both cases the bounds decrease from the indicated first prime.
* For $m=2,p=2$ the ranges 42–61, 62–99, $100$ and above
  have $1/D$ at least $0.44,0.383,1/3$ respectively.
  Thus $b\ge1/D-1/7$ and $2jb^2\gt7.1$, giving
  $`E_3\le112\exp(-7.1)\lt0.1`$.
  For $m=1,p=3$ the ranges 23–49 and $50$ and above
  have $1/D$ at least $0.75,0.5$. Hence $b\ge1/D-1/4$ and
  $2jb^2\gt6$, giving $`E_2\le36\exp(-6)\lt0.1`$.
* For $m=1,p=2$ the ranges 10–15, 16–23, 24–31,
  32–41 have $1/D$ at least $0.76,0.63,0.55,0.5$.
  In particular $jb\ge4$, so $`E_h`$ at least halves each step.
  At $h=2$, successive binomial masses above the threshold have
  ratio at most $1/2$. Bounding the first mass with
  $\binom jk\le2^j/\sqrt{j+1}$ (induct on the central coefficient
  in steps of two) gives

```math
E_2\le\frac{24}{\sqrt{j+1}}(8/9)^{j/2}2^{-j(1/D-1/2)}\lt0.67 .
```

  This suffices through $h=4$ and gives $`E_5\lt0.1`$.

For the short intervals just used, all bounds on $D$ follow by
raising to integer powers at their upper ends, or from $D\lt m+1$.
The range starts follow by testing $D$ at $41,22,9$ respectively
and the last interval ends because $D\ge2$ at $42$ for $p=2$.
Insert the lower endpoints for $j$ with the displayed lower
bounds on $1/D$ to verify each estimate. $\square$

## 8. Exact reduction for large primes

There is a smaller optimization than the shape chambers of CCXXIX.
In ranks $2\le m\le n$ take **one** normalized semistable grade,
$m$ independent primitive vectors $`v_i`$ and a nonzero section $U$
containing none of their lines. Define

```math
\rho(n)=\min\max\left(\max_i\log\|v_i\|,\frac{c(U)}{\dim U}\right)
```

over these choices. Extra lines are included. Section 3 gives
$`\rho(n)\le c_*(n)`$, and §4 gives $`\rho(n)\le\min_{2\le j\le n}h_j`$.
The minimum exists. In the compact chart of CCXXIX §8, impose the
cutoff $`c_*(n)`$, enumerate only bounded vectors and primitive exterior
coordinates within that bound and the semistability tests. Independence
and noncontainment are fixed integer data. Each remaining minimization
is continuous on a compact set. This uses no words, primes or flag
patterns. There is also the following useful bound on the number of
witnesses at any single shape.

**Lemma 8.1 (counting cheap sections).** Put
$K=1+\lfloor\log n\rfloor$ and $`B_n=2^{n+2K\log n}`$.
At allowance $`\delta\le c_*(n)`$ the number of cheap sections of rank $r$ in any rank $m\le n$ is at most $`B_n^r`$.

**Proof.** If distinct sections of rank $r$ have the same reduction
modulo an integer $b\ge2$ and their sum has rank $r+t$, the integral
sum has index at least $b^t$ in its saturation. Indeed its image
modulo $b$ in that saturation has size $b^r$. Thus
$t\log b\le2r\delta$ by the volume defect. Since
$`2n\delta\le 2nc_n\lt\log n`$, reduction modulo $2^K$ is injective
on the list.

There are at most $2^{mr}$ images modulo two. In each class fix
one lift and use an integral basis extending its section. All other
sections are graphs modulo $2^K$ over the first $r$ coordinates
because the corresponding minor is odd. Over the rationals the
graph matrix has rank at most $`t_0=\lfloor2r\delta\rfloor`$ by the
index bound at two. Its reduction factors through $`t_0`$ coordinates.
Factor the integer bottom block of a section basis through
an integral basis of its image, then multiply by the inverse top
block modulo $2^K$. Thus there are at most $`2^{Kmt_0}`$ graphs.
Multiplying bounds and using $2m\delta\le\log n$ proves even a
slightly smaller estimate. $\square$

**Theorem 8.2 (eventual radius at fixed rank).** If
$`p\gt32nB_n^2`$, then $`R_p(n)=\rho(n)`$ and cubic minimality fails at
the endpoint. For the upper bound alone it suffices that
$T\gt n\rho(n)$.

**Proof of the upper bound.** Take a minimizing configuration at
$\rho=\rho(n)$ on the right of a line. The short vectors form a
basis modulo $p$ by the volume bound. No basis line lies in $\bar U$,
since adjoining any one costs in total at most $m\rho\lt T$ and
therefore does not lose rank modulo $p$ (the index is below $p$).
The cubic test applies since $2n\rho\lt\log n$. Use the residual
space $\bar U$ when dropping the left line. This additional failure
is strict on a positive mass of flags, while every cubic failure
is retained, as in §4.

**Proof of the lower bound.** Replace one grade at a time, keeping
the word and all other internal flags fixed. There is nothing to
prove if another cut has already failed independently of this grade.
On its primal side take the **first** local count $h$ at a prefix
where the other summand is within the cut allowance. On its dual
side take the **last** such count $k$. Ignore sides with no such
prefix. Write $`X=W_h`$ and $`Y=W_k^\circ`$. Failure for the cube is
the union of the two coordinate hits here by monotonicity and §2.
For an arbitrary shape failure requires $X$ or $Y$ to contain
a cheap section at $`\delta=\max_i\theta_i\lt\rho(n)`$. This necessary
test deliberately ignores how much allowance the other summand used.

If either test space is full, the cubic union has probability one.
An empty test space contributes nothing. In the other cases include
all short lines as coordinates simultaneously by Lemma 3.2. If the
list on one side is full then **every** cheap section there contains
one of those lines, by definition of $\rho(n)$. If a list is incomplete
we compare the possible extra mass from higher ranks with the mass
saved by one missing line. Here are details accounting for dependence.

Let the test space on this side have codimension $u\ge1$ and
dimension at least two. A fixed line is contained with probability
$(p^{m-u}-1)/(p^m-1)\ge p^{-u}/2$. Given containment of a missing
coordinate line, any other coordinate line on this side is contained
with probability at most $1/p$ by quotienting. Each opposite coordinate
line has conditional hit probability at most $2/p$ if that side is
present and proper. For example condition on $`e\in W_h`$. For a
nonzero form $f$ the probability that $`W_h\subseteq\ker f`$ is at
most $1/p$ by quotienting by $e$ and using $`\dim W_h\ge2`$.
If $k\le h$ this is necessary for the other hit. If $k\gt h$, outside
this event a uniform positive-dimensional $`W_k`$ inside $`W_h`$ lies
in the proper kernel with probability at most $1/p$. The argument
with primal and dual reversed uses the reversed annihilator flag.

Thus the event that **only** the chosen coordinate hits, among all
coordinates on both sides, has mass at least $p^{-u}/4$. Such events
for the two sides are disjoint. A fixed $r$-space is contained with
probability at most $p^{-ur}$ by successive conditioning on its basis.
So on this side the mass contributed by higher sections is at most

```math
\sum_{r=2}^m B_n^r p^{-ur}\le 2 B_n^2 p^{-2u}\lt p^{-u}/4 .
```

In dimension one there are no higher sections to charge. Taking the
union of all present short-line hits, the cubic union includes these
hits plus the disjoint savings, whereas the shape union adds at most
the displayed errors. This proves conditional domination of failure
probability. Averaging and replacing the remaining grades proves the
claim independently of the length of the sequence. $\square$

The proof separates a geometric question from the finite probability
comparison. For a known shape the error
sum may use actual counts of cheap sections containing no short line.
The conditional comparison still works if each such sum fits within
its missing-line saving, with the factor $1-(3m-1)/p$ retained from
the union bound when positive.

## 9. Solving the large-prime optimization

**Theorem 9.1.** For all sufficiently large $n$, $`\rho(n)=h_n`$.
Every minimizing configuration then has rank $n$, with the Gram
matrix and the hyperplane of §4 up to signs and isometry.

**Proof.** We give the limiting argument in detail since the
codimension of the competitor is not assumed bounded. For a
configuration of value $`\delta\le h_n`$, let $k$ count the active
coordinates of $U$ in the given vector basis. Discard the others.
In their $k$-dimensional span put $r=\dim U$, $d=k-r\ge1$ and
$a=2^\delta$. The $k$ vectors still have volume at least one.
Project them orthogonally off $U$ to vectors $`w_i`$ of rank $d$.
There are no zero vectors. All are dispensable since each active
index occurs with nonzero coefficient in a relation. The projected
lattice of the saturated span has volume at least $a^{-r}$.
In fact **any** independent $s$ projected vectors have volume
at least $a^{-r}$, by adjoining their lifts to the section of $U$.

We may work along any sequence with $n$ tending to infinity.
Necessarily $k$ tends to infinity. Otherwise a subsequence has
bounded $k$, the independent vectors have volume at least one and
lengths tending to one, so their Gram matrix tends to the identity
and they eventually form a saturated basis (index below two).
The coordinate-free section bound of §2 then contradicts its volume
tending to one. Thus by eventual monotonicity $`\delta\le h_k`$.
In the rest of the proof use natural logs and put

```math
b=2k\ln a\le\ln k-\ln\ln k+o(1),\qquad
B=k(a^2-1)=b+o(1).
```

**Step 1. The projected rank is small.** Take a minimal dependence
of the projected vectors, charge its span, project off that span
and repeat after deleting zero images. Nonzero remaining vectors
are still dispensable by projecting their old relations. For a
circuit of rank $s$ the volume of the current saturated section
is at most $a^s\exp(-f(s)/2)$ by Lemma 3.1, where

```math
f(s)=s\ln s-(s-1)\ln(s+1),\qquad f(1)=0 .
```

For $s=1$ the same assertion follows from one nonzero vector.
Parallel vectors give **no** saving by this inequality. We therefore separate the rank-one steps below.

Write $F$ for the frame operator of the original $k$ vectors
on their span. Its trace is at most $k+B$, determinant at least one.
In **every** orthonormal basis the diagonal entries $`z_i`$ satisfy

```math
\sum_i\Phi(z_i)\le B,\qquad \Phi(z)=z-1-\ln z,
```

by Hadamard. Thus any $l$-dimensional subspace receives projected
squared lengths totaling at most $2l+2B$, since $z\le2+2\Phi(z)$.
Any unit direction receives at most $(1+o(1))\ln k$ by the same
bound on $\Phi$ and then $z\le1+B+\ln z$.

For each circuit step write $v$ for its saturated volume and
$g=2\ln(a^s/v)\ge f(s)$. Successive volume multiplication gives
$\sum g\le 2(d+r)\ln a=b$. For $s\ge2$,
$f(s)\ge f(2)=\ln(4/3)$ and $f(s)\ge\ln s-1$
by differentiation and $\ln(1+x)\le x$.
There are $O(\ln k)$ such steps, at most three of size at least
$\sqrt k$ for large $k$, each of size at most
$\exp(1+b)=O(k/\ln k)$. A rank-one step with $v^2\le3/4$ costs
at least $\ln(4/3)$ in $g$. Otherwise the two nonzero parallel
vectors have squared lengths totaling more than $3/2$, since
each is an integral multiple of a generator. Along this step's
unit direction $`z_i\gt3/2`$ and $`\Phi(z_i)\ge\Phi(3/2)\gt0`$.
These directions are orthogonal across steps. Thus there are only
$O(\ln k)$ rank-one steps as well. This proves $d=o(k)$.
It also proves that if the projected family consists solely of
parallel classes on independent directions, $d=O(\ln k)$.

**Step 2. Most projections are parallel.** There are $O(d+B)$
vectors $`w_i`$ of length at least $1/2$ by the projected trace.
The shorter ones span dimension $l=O(\ln k)$, since $l$
independent ones have volume between $a^{-r}$ and $2^{-l}$.
Their total squared length is $O(\ln k)$ by the trace bound on
that span. All except $O(k^{2/3}\ln k)$ of these shorter ones
therefore have length below $k^{-1/3}$. Two such vectors cannot
be independent since their area would be below $a^{-r}$.
We have a parallel class of size
$M\ge k-O(d+k^{2/3}\ln k)=k-o(k)$.

**Step 3. No residual circuit.** Project off this line first,
writing $`v_0`$ for the section length on it in the projected
lattice. The remaining nonzero images are still dispensable.
If they have a circuit of rank at least two, choose it first in
the rest of the procedure. Volume multiplication forces

```math
v_0\ge a^{-(k-1)}\sqrt{4/3}.
```

But the diagonal entry $z$ along the line is at least $`Mv_0^2`$,
contradicting $z\le(1+o(1))\ln k$, because
$ka^{-2(k-1)}\ge(1+o(1))\ln k$.
Hence after contraction every minimal dependence is a parallel
pair. The distinct directions are independent, each repeated at
least twice. Applying the rank-one count after this first step
(the trace and total $g$ bounds still apply, since $`v_0\le a`$)
gives $d=O(\ln k)$.

Now $M\ge k-O(k^{2/3}\ln k)$, and
$`v_0\ge a^{-(k-1)}`$. Keeping the next term gives

```math
z\ge M a^{-2(k-1)}
\ge \frac M k(1+kt_k)^{1-1/k}
=\ln k+1+o(1).
```

So $\Phi(z)\ge\ln k-\ln\ln k+o(1)$ exhausts the diagonal
budget up to $o(1)$. Every direction perpendicular to this one
has diagonal entry $1+o(1)$. If $d\gt1$, the first remaining
parallel pair forces its section length squared at most
$(1+o(1))/2$ by that diagonal bound. Repeating the volume argument
now forces $`v_0^2\ge(2-o(1))a^{-2(k-1)}`$, again impossible.

Thus eventually $d=1$. Proposition 4.2 gives $`\delta\ge h_k\ge h_n`$,
with equality only at $k=n$ by strict eventual decrease, and identifies
the basis and metric. This rules out any unbounded sequence of
exceptions. The construction in §4 gives the other inequality.
$\square$

**Consequences.** Combining §§8–9 proves the main large-prime assertion.
In fact $\log p\gt 2n+4K\log n+\log(32n)$ suffices by Theorem 8.2. The upper construction alone works as soon
as $`p\gt2^{nh_n}\sim\sqrt{n/\ln n}`$. The simplex bound works
without any hypothesis on $p$. At small primes the extra index in
§2 can both create competing failures and hide a geometric obstruction.
For example a first dependence modulo $p$ among $n$ rationally
independent short vectors requires $n\delta\ge T$. At equality no
proper sublist can be dependent modulo $p$. The only changed term
in inclusion-exclusion for their line union requires residual
dimension at least $n-1$, already covered by the full mean against
a line at this allowance.

The hyperplane family gives a concrete transition within the
large-prime regime. At $`t=t_n`$ its Gram matrix has only the $n$
basis lines shortest when $n\ge3$, since a noncoordinate primitive
vector has unscaled squared length at least two and $`1+t_n\lt2`$.
Thus it is well-rounded but is neither perfect nor eutactic in the
usual line sense. The $n$ rank-one forms cannot span all symmetric
forms, and a positive weighted sum of the corresponding Euclidean
outer products could be scalar only for an orthogonal basis.
The extra section, invisible to shortest-vector counts, changes
the probability. This proves strict improvement over the cube.
For an adjacent line we can further identify the first minimizer.

**Corollary 9.2 (the first minimizing shapes).** In the range of
Theorems 8.2 and 9.1, for any sequence with allowances at most $`h_n`$,
a minimum is obtained by trying just the cube in smaller ranks and,
in rank $n$, the cube, $`G(t_n)`$ and its dual. For ranks $(1,n)$ at
$`\theta=h_n`$, the unique minimizing right shape up to isometry is
$`G(t_n)`$. It remains minimizing on some interval
$`[h_n,h_n+\eta_n)`$ with $`\eta_n\gt0`$. On that interval the exact
minimum is

```math
P_p^{\mathrm{cube}}-
\frac{p^{n-1}}{1+p+\cdots+p^n}\frac{p-1}{p^n-1}.
```

**Proof.** At the endpoint we still have $`h_n\lt c_*(n)`$.
The replacement proof in §8 works for any grade except one having
a full short list and an extra cheap section on at least one side.
Section 9 identifies every such exception, including which side is
dual. Leave these grades in place and replace the rest.

For a line followed by rank $n$ only the primal exception matters.
Its extra section is unique because in the short basis the signs making
all off-diagonal entries positive are unique up to common reversal.
Thus the only extra failure is the single hyperplane at the first
drop. All other shapes have probability at least the cubic one.
For a small right neighborhood the strict line, index and cubic
conditions persist. The proof of §8 still handles an incomplete
list. With a full list there can still be **at most one** extra
section, necessarily a hyperplane. Otherwise take a sequence of
violations converging to the wall in the bounded chart, passing
to a subsequence with the same integer vectors and section data.
At the limit all inequalities remain weakly satisfied, contradicting
the endpoint classification. The same compactness argument excludes
extra sections of another rank. Any one extra hyperplane can add
at most the displayed probability. The wall shape retains that
gain. The interval can be chosen uniformly over primes in §8
by keeping $2n\delta\lt\log n$ and $`\delta\lt c_*(n)`$.
$\square$

## 10. Exact probability certificates

The [public calculation](../src/lattice_filtration_equations/probability_bounds.py)
takes the same stages as [the modulus certificate](api-examples.md#arithmetic-persistence).
Alternatively supply the ordered pairs of rank and **squared**
covolume. Both interfaces assume the canonical grades have already
been certified. Run `python -m doctest doc/extremal-persistence.md`
and the [tests](../tests/test_probability_bounds.py) separately.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations import PersistenceProbabilityBounds
>>> bounds = PersistenceProbabilityBounds.from_quotients
>>> b = bounds(((1, 1), (7, F(9, 10) * 2**14)), prime=2)
>>> b.lower, b.upper, b.cubic_minimum_certified, b.exact, b.verify()
(Fraction(90469, 1003935), Fraction(127, 255), True, False, True)
>>> mixed = bounds(((1, 1), (2, 16), (1, 9)), prime=2)
>>> mixed.lower, mixed.upper, mixed.cubic_minimum_certified
(Fraction(1, 63), Fraction(17, 105), False)
>>> pinned = bounds(((2, 1), (1, 2)), prime=2)
>>> pinned.lower, pinned.upper, pinned.exact
(Fraction(1, 7), Fraction(1, 7), True)

```

**Theorem 10.1 (certificate semantics).** For prime $p$ and a valid
profile the two rational bounds enclose the survival probability
of every realization. If `cubic_minimum_certified` is true, the lower
bound equals the probability of the cube. False is inconclusive.
`exact` reports coincidence of the bounds. `verify()` recomputes from
the stored profile. Use `verify(stages, prime=p)` to check the binding
to the original input too.

**Proof and algorithm.** Split at guaranteed cuts. For a cut of
widths $r,s$ with determinants $A,B$ use $Q=B^r/A^s$ and $e=2rs$.
Compare $p^e$ with $Q$ first. The comparison of §6 is used between
lines and, for $m=\max(r,s)\ge2$, exactly when

```math
(p^e/Q)^{2(5m-4)}\lt (4/3)^{3e} .
```

For each component use the mean constraints
$p^{2(as-br)}\lt Q$ at counts $(a,b)$ for the upper bound.
The exponent need only be evaluated when positive. For the lower
bound let $`A_i`$ be the first dual coordinate hit count and $`B_i`$
the last primal coordinate hit count in each cubic grade. At a
certified boundary require $`h_i\lt A_i`$ or $`h_{i+1}\gt B_{i+1}`$
at every prefix. At each remaining boundary require $`h_i=0`$ or
$`h_{i+1}=r_{i+1}`$, safe for every shape. By Theorem 6.1 all lower
tests together imply survival in the coupled experiment. If every
cut qualifies this computes exactly the cubic probability. Equal
bounds force every shape to attain that value as well.

Compute joint integer multiplicities by the
[nested-pair formula](arithmetic-persistence.md#computing-the-sharp-minimum-without-internal-flag-enumeration).
With $`f_j=\prod_{i=1}^j(p^i-1)/(p-1)`$, a pair of dimensions
$x,y$ in rank $r$ extends to
$`f_{\min(x,y)}f_{\lvert x-y\rvert}f_{r-\max(x,y)}`$ complete flags.
Use finite differences and sum out unused endpoints. For each
tuple of endpoint pairs apply the [prefix recurrence](arithmetic-persistence.md#two-exact-recurrences),
multiply by the joint multiplicities and divide by $`f_D`$, $D$
the component rank. For the upper recurrence include all internal
multiplicities. Multiply component probabilities. This proof also
permits the early exit when every mean prerequisite for the first
left drop already requires the right grade finished. $\square$

**Cost.** Trial division takes $O(\sqrt p)$ divisions, exponential
in the bit length of the prime. Besides reading the grades and
testing cuts, charge each run of $s-1$ vulnerable cuts separately.
Write $m$ for the largest rank in that component,
$`H=\prod_i(r_i+1)`$ and $`J\le\prod_i r_i^2`$ for the product of used
endpoint support sizes (one for a grade with neither endpoint used).
There are $O(sm^6)$ integer operations for the tables by summing
over two counts, two set sizes, overlap and intersection dimension.
There are $O(sH(1+J))$ arithmetic operations for the word recurrences
and $O(H+D+sm^2)$ stored integers, ignoring fixed interpreter limits.
For example $H\le(m+1)^s$. This can be exponential in the number
of adjacent vulnerable grades.

Count integers take $O(D^2\log(2p))$ bits, including inclusion-exclusion
intermediates by the sum of absolute multiplicities. Component products
may use the sum of these bounds. With at most $b$ bits per input
numerator and denominator, the cut powers take
$O(m^2 b+m^3\log(2p))$ bits, also allowing $O(\log(m+1))$
multiplications per power. Use the actual two ranks for guaranteed
cuts outside runs. When checking stages, budget also for cumulative
determinants of bit length at most the sum of the input lengths.
These are bit-size bounds, not unit-time bounds on large integer
operations. Standard integer multiplication, division and gcd
costs apply. The tests include an independent ambient flag count
in rank four and a separate one-sided incidence calculation.
The certificate is replayable without trusting a floating-point
logarithm. Replay uses the same counting code.

The implementation uses the explicit all-prime local test. It does
not infer a numerical threshold from “sufficiently large” in §9.
For fixed $n$ one may separately certify a lower bound on $\rho(n)$
using the bounded optimization of §8, then apply the same cubic count
when Theorem 8.2 applies. Corollary 9.2 uses one additional explicit
rational subtraction. For specified rational Gram matrices one can
instead calculate the current endpoints by the finite section list
of CCXXIX §8 and use the residual-space recurrence. A witness of
one cheap section proves one failure. To exclude other failures one
needs completeness, for example the exterior-coordinate bound.
Ranks and slopes cannot determine the individual probability in
general by §4. No shape search is hidden in this API.

## 11. Attribution, paper potential and questions

The [bibliography](../neighbors.md#extremal-geometry-of-arithmetic-persistence)
distinguishes the simultaneous basis criterion, classical covolume and
frame inequalities, reduction theory and existing flag counts.
The [OpenAI Math observation](openai-math-neighbors.md#389-which-stages-survive-every-chain)
and the probability space, factorization, cubic table and finite
chart in CCXXIX precede this work. The line inequality is a short
determinant deduction. The four-space cost bounds, adaptive two-sided
comparison, all-prime simplex argument, reduction to a full list
with an extra section, and large-rank rigidity are proved here.
The [Lean model](../lean/README.md#ccxxx--extremal-persistence)
covers only the logical prefix, rectangle and mass comparisons.
The [geometry package](extremal-verification.md#changes-since-the-baseline)
now includes the hyperplane obstruction, adaptation and the uniform
comparison. The full large-prime transition remains open in Lean.

An independent paper could lead with the failure of the simplex
conjecture and the exact large-prime transition, then give the
all-prime estimates. The local four-space argument and the use
of two compatible flag transformations merit separate checking.
A second review should scrutinize the loss of information in
projecting circuits of rank one and the conditional saving in §8.
The source search does not establish priority. No manuscript has
been submitted.

1. For fixed $p$, determine the order and leading constant of
   $`R_p(n)`$. Does the full-mean obstruction force a different first
   transition from the large-prime one?
2. Make the dimension threshold in Theorem 9.1 effective and small.
   Lower the sufficient prime in §8 by counting minimal witnesses
   that avoid the short lines.
3. Classify equality at the local cutoff in §6 beyond planes.
   Decide when an actual cheap family admits a fixed simultaneous
   hitting basis, even though its whole arrangement is not adapted.
4. Determine subsequent minimizing shapes. For multiple cuts at
   the first wall, simplify the three choices per grade in §9
   while retaining the dependence of the two flags.
5. Find a smaller counting state for long vulnerable components.
   Keep uniform bounds, sharp extrema and the probability of an
   individual metric separate.
