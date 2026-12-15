# CLIX — Matrix Gauss sums in a finite Fourier square

The [singleton square](ternary-fourier.md) had two independent factors. Three choices of a free entry contributed 3. A signed sum over the last entry contributed $1+2\omega$ for $\omega=\exp(2\pi i/3)$. What changes when that last entry becomes a square matrix?

For the same field and one free row, here are the exact results. The last column is the least positive **integer** denominator of the inverse operator on $\mathbb Z[\omega]$.

| Corner size | Matrix sum | Free block count | Raw multiplier | Inverse denominator |
| ---: | --- | ---: | --- | ---: |
| 1 | $1+2\omega$ | 3 | $3+6\omega$ | 9 |
| 2 | $-9$ | 9 | $-81$ | 81 |
| 3 | $-81-162\omega$ | 27 | $-2187-4374\omega$ | 6561 |

The code uses coefficient pairs in the same order as CLVII. Direct enumeration and triangular averaging give independent routes to each matrix sum.

```pycon
>>> from lattice_filtration_equations.matrix_gauss import (
...     PrimePlace, GaussScale, direct_corner, crt_places)
>>> v = PrimePlace(3, 1)
>>> for t in (1, 2, 3):
...     scale = GaussScale((v,), t, n=1)
...     print(t, direct_corner(v, t) == scale.corner(), scale.raw(),
...           scale.operator(inverse=True).cleared().denominator)
1 True (3, 6) 9
2 True (-81, 0) 81
3 True (-2187, -4374) 6561

```

## 1. Removing the lower triangle

Let $R$ be a nonzero finite commutative ring with identity, $q=|R|$, and $\chi$ a multiplicative character of its units extended by zero on nonunits. Suppose the additive character $\psi$ is primitive, meaning that $x\mapsto\psi(ax)$ is nontrivial for every nonzero $a$. Use the positive trace convention of [the upstream Fourier definition](theta-source-index.md#positive-block-fourier-square). Put

```math
g=\sum_{x\in R}\chi(x)\psi(x),
\qquad G_t=\sum_{X\in M_t(R)}\chi(\det X)\psi(\mathrm{tr}(X)).
```

**Triangular averaging.** For every $t\ge0$,

```math
G_t=q^{\binom{t}{2}}g^t.
```

Here and below $\binom{t}{2}=t(t-1)/2$. The empty matrix has determinant one and trace zero. The [literature and source notes](theta-source-index.md#matrix-gauss-sums-and-the-residue-ring) give prior results for finite fields and integer residue rings. The following self-contained argument works under the ring assumptions just stated.

Left multiplication by any upper unitriangular $U$ is a bijection and preserves determinant. Average the sum over its independent entries $u_{ij}$ for $i\lt j$. In the trace, each pairs with the opposite entry of $X$.

```math
\mathrm{tr}(UX)=\mathrm{tr}(X)+\sum_{i\lt j}u_{ij}x_{ji}.
```

For fixed $x$, the average of $\psi(ux)$ over $u$ is one at $x=0$ and zero otherwise. In the nonzero case a translation multiplies the sum by a value different from one. Thus only upper triangular $X$ survive. Their diagonal contributes $g^t$, since determinant is the product of the diagonal entries, and the unconstrained strict upper triangle has $q^{\binom{t}{2}}$ choices. We have used no division inside $R$. All sums and averages take values in $\mathbb C$.

## 2. What primitivity buys

The displayed factorization needed no multiplicative primitivity. To use the Fourier square impose the additional upstream condition that for every $a\ne0$ there is $c$ with $\chi(1+ca)$ neither zero nor one. For the scalar transform $F(a)=\sum_x\chi(x)\psi(ax)$, changing variables at units gives $F(a)=\chi(a)^{-1}g$. At a nonunit $a$ the map $x\mapsto ax$ has a nonzero kernel by finiteness. Take $b\ne0$ there and choose $u=1+cb$ with $\chi(u)$ neither zero nor one. Then $au=a$ and changing $x$ to $ux$ forces $F(a)=0$. Orthogonality gives

```math
|R^\times| |g|^2=\sum_a |F(a)|^2=q\sum_x|\chi(x)|^2=q|R^\times|.
```

Hence $|g|^2=q$. The **matrix** transform at $Y$ is $\chi^{-1}(\det Y)G_t$, with the inverse character also extended by zero. At units substitute $X=Y^{-1}Z$. If $Y$ is singular, choose $0\ne v$ with $Yv=0$ and $v_i\ne0$. Some $U=I+cv e_i^t$ has determinant $1+cv_i$ with nonzero character different from one. Then $YU=Y$ gives vanishing by the same argument. This explains why an inverse character appears even though the Fourier exponent is positive.

**Failed shortcuts.**

* The trivial unit character on $\mathbb F_3$ gives $g=-1$ for the standard additive character and $F(0)=2$. The triangular formula still holds, while the norm and vanishing conclusions fail.
* Inflating the quadratic character modulo three to $\mathbb Z/9$ makes $\chi(1+3c)=1$ for all $c$. With the primitive additive character, summing over each fiber modulo three gives zero. The corner at positive rank cannot be inverted.
* With both characters trivial on their respective groups over $\mathbb F_3$, the rank-two sum counts 48 invertible matrices. Triangular averaging would predict $3\cdot2^2=12$ if one ignored additive primitivity.

## 3. A matched square in all these dimensions

Let $n=|N|$, $t=|T|$ and $m=n+t$. Use block sizes $n,m,t$ in that order. Write $O$ for the two outer blocks taken together and $J$ for the middle one. A left input $X$ is $m\times 2m$ and a right input $Y$ is $2m\times m$. Choose

```math
L(X)=\chi(\det X_O),\qquad L'(Y)=\chi(\det Y_J).
```

These functions transform by the determinant character under the respective changes of frame. For $k$ invertible take $X$ from the outer rows of $k^{-1}$ and $Y$ from the middle columns of $k$. Complementary principal minors give

```math
\det Y_J=\det(k)\det X_O.
```

To see the sign, replace the outer columns of $k$ by the corresponding standard vectors. Expanding those columns leaves the middle principal minor. Multiplying the resulting matrix by $k^{-1}$ on the left instead gives standard middle columns. Expanding them leaves the outer principal minor of $k^{-1}$. In each expansion row and column indices coincide.

Thus $L'(Y)=\chi(\det k)L(X)$, while [matched tests](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean#L63-L85) obey $\Phi(X)=\chi(\det k)\Psi(Y)$. Their products $\Psi(Y)L'(Y)$ and $\Phi(X)L(X)$ agree, even for complex characters of order greater than two. To pass to the two sums, project invertible $k$ to either frame. The possible column frames form one orbit under left multiplication, so all fibers have equal size. The inverse-transpose bijection followed by a fixed column permutation identifies the other projection, after transposing its output, with this one. The fiber sizes therefore agree. Matched tests vanish off the projections. Summing over $k$ and cancelling the common positive fiber size proves the full square law at scalar one.

Now let $p$ be complex-valued data on $m\times n$ matrices and let $Q$ denote the unnormalized positive transform of $\overline p$. The compact graph frame has middle block $I_m$, so its sum is $A=\sum_y Q(y)=q^{mn}\overline{p(0)}$. The enlarged frequency and left input are

```math
x=\begin{pmatrix}a&b\cr c&d\end{pmatrix},
\qquad X_x=\begin{pmatrix}I_n&a&b\cr 0&c&d\end{pmatrix}.
```

Here $a$ is $n\times m$, $b$ is $n\times t$, $c$ is $t\times m$ and $d$ is $t\times t$. The source datum vanishes outside the following blocks.

```math
Z=\begin{pmatrix}\eta&s\cr 0&I_t\end{pmatrix},
\qquad \mathrm{nextDatum}(p)(Z)=\frac{p(-\eta)}{q^{mt}}.
```

Summing over $s$ cancels this denominator at $c=0$ and kills the other frequencies. The transformed conjugate at $c=0$ is $Q(-a)\psi(\mathrm{tr}(d))$. The left weight is $\chi(\det d)$. Thus the $b$ choices survive and the remaining corner contributes $G_t$.

```math
B=wA,\qquad
w=q^{nt}G_t=q^{nt+\binom{t}{2}}g^t,
\qquad
\gamma=w^{-1}=\frac{\overline w}{q^{D}},
\qquad D=t(t+2n).
```

In particular $|w|^2=q^D$. The constant datum $p=q^{-mn}$ gives $A=1$ and forces this phase. The term $q^{nt}$ counts different entries from the $q^{mt}$ averaged in the datum. The [chain application](theta-source-index.md#where-the-fourier-square-enters-the-chain) additionally multiplies $\gamma$ by its own exchange scalar. Neither the finite normalization nor its absolute value determines that second factor.

## 4. Splitting places without losing phase

Over $R=\prod_v k_v$ a product of fields, use the additive character on the $v$-th summand given by inserting $x$ at $v$ and zeros elsewhere. For a multiplicative character on units insert the local unit at $v$ and ones elsewhere. Both global characters factor, and so do the Gauss sums by independent summation. Primitivity of each global character is equivalent to nontriviality of every corresponding local character. For the multiplicative assertion isolate a nonzero component of $a$ and prescribe $1+ca$ to be a suitable unit there and one elsewhere. Conversely a trivial component fails the test on its own idempotent. The additive assertion follows by the same isolation and field multiplication.

Even over the integers one can choose the wrong local additive phase. For squarefree $M$ and $\psi(x)=\exp(2\pi i ax/M)$ with $\gcd(a,M)=1$, the idempotent at $p$ is represented by $(M/p)(M/p)^{-1}_{\bmod p}$. The local frequency is $a(M/p)^{-1}\bmod p$. At $M=21$ and $a=1$ the frequencies are 1 and 5. The latter is a nonsquare modulo seven. With both quadratic characters, replacing it by 1 changes the rank-one sign. At rank $t$ the ratio is $(-1)^t$.

```pycon
>>> places = crt_places(((3, 1), (7, 3)))
>>> tuple(v.additive for v in places)
(1, 5)
>>> naive = (PrimePlace(3, 1), PrimePlace(7, 3))
>>> for t in (1, 2, 3):
...     actual = GaussScale(places, t).operator()
...     wrong = GaussScale(naive, t).operator()
...     print(t, actual.agreement(wrong).rank)
1 0
2 12
3 0

```

This is cancellation of a real discrepancy by a power. The second-rank operators agree on the entire rank-12 lattice. At odd ranks the equalizer is zero. Equal norms alone cannot certify this distinction.

## 5. Coefficient lattices and implementation limits

The [Python module](../src/lattice_filtration_equations/matrix_gauss.py) handles nontrivial characters on products of odd prime fields. In `PrimePlace(p,k,a)` the least primitive root has value $\exp(2\pi i k/(p-1))$ and the additive frequency is $a$. Use explicit places for repeated fields. Two copies of $\mathbb F_5$ have zero divisors but no nonzero nilpotents, unlike $\mathbb Z/25$.

Take the least common multiple of the primes and character orders. If it is twice an odd number, halve it since the sign of a root is available over the integers. Call the resulting order $L$. All coefficients are reduced modulo the cyclotomic polynomial $\Phi_L$ in the power basis of $\mathcal O=\mathbb Z[\zeta_L]$. For example, at $L=3$ this keeps the CLVII basis. Typed [weighted kernels](weighted-kernels.md) with unit masses represent multiplication by $w$ and its inverse. Equality is tested in a common coefficient basis. This evaluation changes no graph operator.

The full integral source of normalization is $w\mathcal O$. Indeed an integral input $z$ has integral output if and only if $z=wu$ for an integral $u$. Conjugation is a unimodular involution and $w\overline w=q^D$. Thus multiplication by $w$ has absolute determinant $q^{D\varphi(L)/2}$ and this is the index of the domain. The minimum integer denominator can differ from both $q^D$ and the index. The earlier bounded `integral_source` routine applies through rank eight.

```pycon
>>> scale = GaussScale((v,), 3, 1)
>>> inverse = scale.operator(inverse=True)
>>> inverse.cleared().denominator, inverse.integral_source().index
(6561, 14348907)
>>> scale.operator().then(inverse).apply((4, -7))
(Fraction(4, 1), Fraction(-7, 1))

```

Run `python -m lattice_filtration_equations.matrix_gauss`. The [tests](../tests/test_matrix_gauss.py) include a quartic character at five, a singular frequency, direct enumeration modulo 21 and independent counts of the free row. The rank-15 check uses the numerical block-size formula only. The default order budget is 2048 and direct enumeration allows 250000 matrices. Large ranks still cost integer bit length and materializing operators costs quadratic space in the basis size. [CLXI](nine-fourier.md) adds the field with nine elements. A number field modulus and the prescribed adelic additive character remain outside the implementation.

[Local Lean](../lean/MatrixGauss.lean) checks product matching, a rank-three trace expansion, the triangular count, the norm exponent and an abstract inverse-image argument. The finite ring and square proofs above are written reconstructions. No claim of novelty or automorphic realization is made.
