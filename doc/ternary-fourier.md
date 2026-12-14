# CLVII — The ternary Fourier square and its agreement domains

Two questions lead to different answers in this example. Do two paths agree against **every matched pair of tests**? Do their **Fourier sums** agree for every input datum in a particular arrangement of blocks? The first comparison sees 130 planes. The second sees nine. Even exact arithmetic on every input in the second comparison leaves a free abelian group of rank 121 undetected.

We reconstruct one finite square from the [pinned source](theta-source-index.md#positive-block-fourier-square). Take both index sets $N,T$ to be singletons. Work over $F=\mathbb F_3$, with $\omega=\exp(2\pi i/3)$ and $E=\mathbb Z[\omega]$. Write $\psi(a)=\omega^a$ and $(\chi(0),\chi(1),\chi(2))=(0,1,-1)$. The kernel of $\psi$ is trivial. For each nonzero $a$, taking $c=a^{-1}$ gives $\chi(1+ca)=-1$, verifying the source's primitivity hypothesis. We use $c=1$ for the **square scalar** below.

## A number to recover

Put the value $1+\omega$ at the single point $(1,0)$ and choose the graph plane of that same point with unit weight. The compact answer is $1+\omega$. Summing over the enlarged matrices gives $-3+3\omega$. Their ratio is determined by the positive trace convention. Changing its sign would preserve its absolute value and break the identity.

The code writes $a+b\omega$ as the integer pair `(a, b)`. The points are in lexicographic order. A unit plane weight means the signed function described below.

```pycon
>>> from lattice_filtration_equations.ternary_fourier import (
...     POINTS, graph_plane, normalization, plane_keys, probe_level,
...     probe_matrices, square_coefficients)
>>> p = tuple((1, 1) if r == (1, 0) else (0, 0) for r in POINTS)
>>> compact, raw = square_coefficients(p)
>>> sign, key = graph_plane((1, 0))
>>> sign, key, compact[key], raw[key]
(1, (0, 1, 0, 1, 0, 0), (1, 1), (-3, 3))
>>> gamma = normalization()
>>> gamma.apply(raw[key]) == compact[key]
True
>>> gamma.apply(tuple(-x for x in raw[key])) == compact[key]
False

```

## Why planes appear

A full-rank $2\times4$ matrix $X$ forgets a plane, its kernel. A full-rank $4\times2$ matrix $Y$ supplies an ordered basis of a plane, its image. They fit together exactly when $XY=0$. In the source the coordinates are ordered as one outer coordinate, two middle coordinates and a last outer coordinate. Number them $0,1,2,3$.

* If $g$ is invertible, take $X$ to be rows $0,3$ of $g^{-1}$ and $Y$ columns $1,2$ of $g$. They fit.
* Conversely choose $u,v$ with $Xu=e_0$ and $Xv=e_1$ in the two-dimensional target. Then $g=[u,Y_1,Y_2,v]$ is invertible by applying $X$ to any linear dependence. Its inverse has the required outer rows.

A basis change can reverse the determinant character. We must retain this sign when replacing bases by planes. Let $P(Y)$ be the six row minors in the order $01,02,03,12,13,23$. For column minors $x_{ij}$ of $X$ set

```math
D(X)=(x_{23},-x_{13},x_{12},x_{03},-x_{02},x_{01}).
```

For matched frames $P(Y)=\det(g)D(X)$. Indeed for arbitrary columns $u',v'$ multiply $[u',Y_1,Y_2,v']$ by $g^{-1}$ on the left. Expansion in the two middle columns gives

```math
\det[u',Y_1,Y_2,v']=\det(g)\det[Xu',Xv'].
```

Substituting the six ordered pairs of distinct standard vectors with increasing indices gives the stated signs. This complementary-minor calculation also shows that $\det(g)$ is independent of the completion for fixed frames.

For a nonzero wedge $w$, divide by its first nonzero entry to get the plane key $k(w)$. Its sign $\epsilon(w)$ is $\chi$ of that entry. A nonzero decomposable wedge determines the plane since wedging a vector with it gives zero exactly on that plane. There are $(81-1)(81-3)=6240$ ordered independent pairs and $(9-1)(9-3)=48$ bases per plane. Thus there are 130 keys.

## All matched tests

Choose arbitrary complex weights $t_K$ indexed by planes. Set both functions to zero on deficient frames and otherwise use

```math
L(X)=\epsilon(D(X))t_{k(D(X))},
\qquad
L'(Y)=\epsilon(P(Y))t_{k(P(Y))}.
```

A left basis change of $X$ or right basis change of $Y$ scales its wedge by the determinant. This proves covariance. On deficient frames a determinant-minus-one basis change fixes the frame (fix its image for $X$, or negate a kernel direction for $Y$). Covariance over $\mathbb C$ forces zero there. Full-rank frames over a fixed plane form a single orbit on either side. Thus the formulas, with independent weights on the two sides initially, exhaust the covariant functions.

Matched tests vanish off full rank and obey $\Phi(X)=\chi(\det g)\Psi(Y)$ for every completion. The minor identity and $\chi(\det g)^2=1$ give $\Psi(Y)L'(Y)=\Phi(X)L(X)$ when the weights coincide. Sum over the $130\cdot48^2$ compatible pairs. Each frame appears 48 times. Cancelling 48 gives the required identity of sums.

Conversely, fix a plane $K$ and use the signed functions above with just its unit weight **as the tests**. They satisfy matching by the same minor identity. The two pairings give 48 times the respective weights at $K$. Hence the full square law at scalar one is equivalent to equality of all 130 weights. For general scalar $c$ the right weights must be $c$ times the left ones.

## Reconstructing the phase

Write $r,y\in F^2$ as a column and row respectively. The compact transform, its frame and the corresponding signed value are

```math
q(y)=\sum_{r\in F^2}\overline{p(r)}\omega^{yr},
\qquad
Y_y=\begin{pmatrix}y_0&y_1\cr 1&0\cr 0&1\cr 0&0\end{pmatrix},
\qquad
h(y)=L'(Y_y).
```

The compact sum is $A=\sum_y q(y)h(y)$. The source's `nextDatum` is supported on the 81 matrices $V$ below. Its value there is $p(-\eta)/9$, averaging over the nine choices of the column $s$. The frequency $x$ and left frame $X_x$ have the indicated block sizes, with $a,c$ rows of length two and $b,d$ scalars.

```math
V=\begin{pmatrix}\eta&s\cr 0&1\end{pmatrix},
\qquad
x=\begin{pmatrix}a&b\cr c&d\end{pmatrix},
\qquad
X_x=\begin{pmatrix}1&a&b\cr 0&c&d\end{pmatrix}.
```

The trace of $xV$ is $a\eta+cs+d$. For $c\ne0$, summing over $s$ gives zero by $1+\omega+\omega^2=0$. For $c=0$ it cancels the nine in the denominator. Substituting $r=-\eta$ gives

```math
\widehat{\overline{\mathrm{nextDatum}(p)}}(x)
=\begin{cases}q(-a)\omega^d & c=0,\cr 0 & c\ne0.\end{cases}
```

For $c=0$ direct substitution gives $D(X_x)=dP(Y_{-a})$ where $P(Y_y)=(-y_1,y_0,0,1,0,0)$. Thus $L(X_x)=\chi(d)h(-a)$, including the deficient case $d=0$. Now **three** choices of $b$ survive. This factor is separate from the average over $s$. Summing over $d$ gives $G=\omega-\omega^2=1+2\omega$.

```math
B=\sum_x\widehat{\overline{\mathrm{nextDatum}(p)}}(x)L(X_x)
=3G A,
\qquad
A=\gamma B,
\qquad
\gamma=\frac{1}{3G}=-\frac{G}{9}.
```

As $G^2=-3$, we get $27\lvert\gamma\rvert^2=1$. The [empty-block case](theta-fourier-boundary.md) has only one choice of $b$ and uses $1/G$. Both general linear group orders in the positive-block square are 48 and cancel. The direct calculation determines the phase for this character and proves the finite identity for complex data. The implementation uses integral plane weights and $E$-valued data. It evaluates all $729\cdot81$ potential terms of the expanded transform before applying the frame weights.

## Which differences survive evaluation?

Keep the left and right weights independent. The calculation of $B$ uses only the left weights on the nine graph planes. The calculation of $A$ uses only the right weights there. Take the difference of the two signed graph restrictions and call it $h$. Testing all point data gives the nine values

```math
C(h)_r=\sum_y h(y)\omega^{r\cdot y}.
```

Orthogonality gives $9h(y)=\sum_r C(h)_r\omega^{-r\cdot y}$. Consequently $A=\gamma B$ for all data exactly when the two weights agree on those nine planes. In integer **difference** coordinates the exact equalizer is the coordinate sublattice $\mathbb Z^{121}\subset\mathbb Z^{130}$, a saturated direct summand. In pairs of integer weight vectors its rank is $260-9=251$. Full matching instead gives the rank-130 diagonal in that pair space.

**Failed converse.** Set $L=0$ and give $L'$ only the unit weight of the plane spanned by $e_0,e_3$. This plane has key $(0,0,1,0,0,0)$ and is absent from the chart because every graph plane has nonzero minor $12$. Every Fourier identity holds, yet its signed matched test gives 48 on the right and zero on the left. Both functions still have determinant covariance.

```pycon
>>> visible = {graph_plane(y)[1] for y in POINTS}
>>> hidden = (0, 0, 1, 0, 0, 0)
>>> len(plane_keys()), len(visible), hidden in visible
(130, 9, False)
>>> all(compact[k] == raw[k] == (0, 0) for k in set(plane_keys()) - visible)
True

```

In category-equation terms, take parallel evaluations on plane weights. The diagram first restricts to nine signed coordinates, then applies an injective transform. Postcomposing the restrictions by this transform preserves their equalizer. Preceding that calculation with the restriction already discarded the other coordinates. This is a typed additive evaluation using explicit coefficient lattices. The graph operators retain their existing semantics.

## Integral stages and congruence domains

In the basis $(1,\omega)$ the raw scalar and its inverse are

```math
M=\begin{pmatrix}3&-6\cr 6&-3\end{pmatrix},
\qquad
M^{-1}=\frac{1}{9}\begin{pmatrix}-1&2\cr -2&1\end{pmatrix}.
```

The largest integral source for $M^{-1}$ is $M\mathbb Z^2$, of index 27 by the determinant. This bound is attained by the raw sum for a single unit graph weight as $p(0)$ varies, since conjugation is bijective. Earlier in the chain, `nextDatum` itself is integral exactly for $p\in9E^9$, an index of $9^{18}$. The transform of its conjugate is integral for **every** $p\in E^9$ by orthogonality. Requiring integral intermediate data changes the admissible source.

The next table concerns differences of **integer** graph weights $h\in\mathbb Z^9$. Test either the compact vector $C(h)$ or the raw vector $3G C(h)$ for zero in $(E/mE)^9$ on every point datum. This suffices for arbitrary $E$-valued data by conjugate linearity. On all plane differences the other 121 coordinates remain free. For a comparison of the two paths after clearing by $3G$, use the raw column. For a comparison after exact normalization, use the compact column.

| Modulus | Compact kernel index | Raw kernel index |
| --- | ---: | ---: |
| 3 | 27 | 1 |
| 9 | 177147 | 3 |
| 27 | 3486784401 | 2187 |

A point weight already disproves cancellation modulo three. All its raw outputs vanish modulo three while each compact output is a unit. The inclusion of the two congruence domains becomes equality for moduli coprime to three, where $M$ is invertible.

```pycon
>>> gamma.cleared().denominator, gamma.integral_source().index
(9, 27)
>>> from sympy import Matrix, ZZ
>>> from sympy.matrices.normalforms import smith_normal_form
>>> for rows in probe_matrices():
...     print(tuple(smith_normal_form(Matrix(rows), domain=ZZ).diagonal()))
(1, 1, 1, 3, 3, 3, 3, 3, 9)
(3, 9, 9, 9, 9, 9, 27, 27, 27)
>>> for m in (3, 9, 27):
...     print(m, probe_level(m).order, probe_level(m, expanded=True).order)
3 27 1
9 177147 3
27 3486784401 2187

```

For either $18\times9$ integer matrix $H$, project the saturated kernel of $[H,-mI_{18}]$ to the first nine coordinates. The slack vector is uniquely fixed by the input. This proves maximality. The code checks the resulting Hermite basis by substitution and independently compares the index with $\prod_i m/\gcd(m,d_i)$ from the Smith factors $d_i$. Indeed unimodular operations preserve the congruence problem and a diagonal entry $d_i$ imposes divisibility by $m/\gcd(m,d_i)$. This uses the existing lifted integral kernel and level structure. The separate bounded congruence API retains its rank-eight limit.

### A second derivation of the Smith factors

Take the zero frequency and one frequency from each of four opposite nonzero pairs. For $C$, the omitted entries are conjugates. For $GC$, they are negatives of conjugates. Both are integral combinations in the coefficient basis. At zero use the single coordinate along $1$ or $G$ respectively, both primitive. Deleting these redundancies leaves square integer matrices $U,V$ of size nine for $C,GC$, preserving nonzero Smith factors.

1. The ordinary complex character matrix has absolute determinant $9^{9/2}$ by orthogonality. Restoring each conjugate pair from two integer coefficients contributes a determinant of absolute value $\lvert\omega^2-\omega\rvert=\sqrt3$. Hence $\lvert\det U\rvert=3^7$. Passing to $V$ multiplies each of the four nonzero blocks by $G$, of norm three, and preserves the chosen zero coordinate. Thus $\lvert\det V\rvert=3^{11}$.
2. Both cokernels are killed by nine. For arbitrary retained integral coordinates, restore the opposite entries and use Fourier inversion. For $U$ each opposite pair contributes a trace in $\mathbb Z$. For $V$ the extra division by $G$ gives $(w-\overline w)/G=b$ for $w=a+b\omega$ after the inverse character twist. At zero the retained coordinate is already integral after division. Thus nine times the inverse in both cases has integer entries.
3. For $C_r=a+b\omega$, write $n_j$ for the sum of weights with $r\cdot y=j$. Then $a=n_0-n_2$ and $b=n_1-n_2$. Modulo three, $a+b$ is the total weight and $b$ is the linear moment $\sum_y(r\cdot y)h(y)$. The total and two independent first moments are independent by testing point weights at zero and the coordinate axes. Thus $U$ has rank three modulo three. For $V$ the pair becomes $(a-2b,2a-b)$, reducing to the total and its negative. Its rank modulo three is one.

Only $1,3,9$ can occur. The determinant valuations and ranks force the factors of $U$ to have multiplicities $(3,5,1)$ and of $V$ to have multiplicities $(1,5,3)$. Finally multiply all factors of $V$ by three for the raw sum. These are arithmetic compatibility filtrations by modulus. No Harder–Narasimhan flag has been computed here.

## Verification and limits

Run `python -m lattice_filtration_equations.ternary_fourier`. The [tests](../tests/test_ternary_fourier.py) group frames by actual sets of vectors, check completions and all basis changes, reduce an independent polynomial transform modulo $w^2+w+1$, and compare the raw and compact matrices on every point input. [Local Lean proofs](../lean/TernaryFourier.lean) cover coefficient identities, including the exact integral source of the normalization. The plane classification, Fourier reconstruction and Smith derivation above are written proofs.

This calculation specializes the finite predicate in the shorter GRH development. A realization by automorphic theta kernels, their integral structures and the hypotheses of the chain theorem remain separate research problems. [CLVIII](ternary-charts.md) determines the minimum number of charts for exact detection and computes the simultaneous congruence domains for all charts. No novelty claim is made.
