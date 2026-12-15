# CLXVIII — Signed heights and auxiliary columns

A line has length but encloses no area. To use a determinant bound on a line in a plane, add a second column. We now have to account for its length, the cost of making its image integral, and the change in area under the map. A single choice of map determines the last two quantities together.

## 1. Why the two factors travel together

Start with $Y=e_1$ and complete it by $Z=e_2$ in the standard plane. At the prime 2 allow the identity and two maps scaling the vertical axis. Choose the scalar $\gamma$ so that $\gamma T Z=e_2$. At every other prime use the identity. The first column is fixed, so its correction index is 1.

| Map at 2 | Auxiliary scalar | Scalar factor | Squared volume factor | Product |
| --- | ---: | ---: | ---: | ---: |
| Identity | 1 | 1 | 1 | 1 |
| Double the vertical coordinate | $1/2$ | $1/4$ | 4 | 1 |
| Halve the vertical coordinate | 2 | 4 | $1/4$ | 1 |

Dropping the volume factor in the second row gives $1/4$. Dropping the scalar factor in the third gives the same error. Taking the smallest entry in each factor column gives $1/16$, even though every possible product equals 1. The lower bound proved below requires a product at least 1.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.auxiliary_heights import AuxiliaryLift, complete_basis, signed_height, ternary_completion
>>> from lattice_filtration_equations.transformations import Lattice, identity_matrix
>>> I = identity_matrix(2)
>>> up = AuxiliaryLift(Lattice("U", I), ((1, 0), (0, 2)), F(1, 2))
>>> down = AuxiliaryLift(Lattice("D", I), ((1, 0), (0, F(1, 2))), 2)
>>> def row(name):
...     return complete_basis(I, 1, (up, down), ((2, ("I", "U", "D"), name),))
>>> a, b = row("U"), row("D")
>>> a.scalar.minimum, a.volume.minimum, a.bound
(Fraction(1, 4), Fraction(4, 1), Fraction(1, 1))
>>> a.scalar.minimum * b.volume.minimum, a.coupling_factor
(Fraction(1, 16), 16)

```

## 2. A signed height computed without logarithms

Let $y_p$ be nonzero rationals with a fixed nonzero rational value outside finitely many primes. At each prime the value is independent of the embedding. Use $v_p(p)=1$. Set

```math
q=\prod_p p^{v_p(y_p)},\qquad \mathcal H(y)=1/q .
```

Only finitely many exponents are nonzero. The positive rational $q$ has precisely the prescribed local absolute values. In particular a datum at 2 divisible by 3 contributes nothing at 3. Replacing the default at a prime **replaces** its order.

For a fixed rational multiplier $H\ne0$, the smallest exponential of the upstream height budget is

```math
\lvert H\rvert\prod_p p^{\max(0,-v_p(Hy_p))}
=\lvert H\rvert \mathrm{den}(Hq)
=\frac{\lvert\mathrm{num}(Hq)\rvert}{q}.
```

Indeed the real term is the logarithm of the absolute value of the multiplier. The finite terms are constrained to be nonnegative and must cover every local denominator. In reduced form the last numerator has magnitude at least one, proving the minimum $\mathcal H(y)$. The rational minimizers are exactly $H=\pm 1/(kq)$ for positive integers $k$. The minimum is multiplicative for pointwise products, by addition of the orders.

```pycon
>>> h = signed_height(1, ((2, 4), (3, F(1, 3))))
>>> h.orders, h.representative, h.cost(1), h.minimum
(((2, 2), (3, -1)), Fraction(4, 3), Fraction(3, 1), Fraction(3, 4))
>>> h.cost(F(-3, 8)) == h.minimum
True

```

**Why complex multipliers cannot improve it.** This step invokes the [pinned height lemmas](theta-source-index.md#signed-heights-and-completion). Apply `HeightLe.mono` in both directions to replace the family by the constant $q$, since the norms agree at every place. The multiplier $1/q$ attains $-\log q$ by `inv_const`. Conversely `neg_le_of_norm_map_le` for $q$ gives $-c\le\log q$ for every admissible budget $c$. Every field automorphism fixes $q$. Thus even in that definition the exact least budget is $\log\mathcal H(y)$. It can be negative. Compare the [ordinary rational height](rational-height.md), which takes a maximum of numerator and denominator.

**A failed extension.** If the family vanishes at one prime $p$, multiplying a witness by $p^{-k}$ preserves the other finite bounds and the zero datum. The real budget tends to minus infinity. A witness exists initially by clearing the finitely many denominators. The code rejects zero because there is no attained minimum.

## 3. Completing a basis and computing the common index

Work in the standard rational coordinate space of dimension $d=n+m$, with $n\ge1$ original columns $Y$ and $m\ge0$ auxiliary columns $Z$. The square matrix $X=[Y\mid Z]$ must be invertible. Define

```math
D=\det(X)^2,\qquad D_Y=\det(Y^tY),\qquad
M=\max_j\lVert z_j\rVert^2,\qquad C=D_Y M^m .
```

Use $M=1$ for an empty completion. Each map $T_t$ has $d$ columns and full column rank, a positive definite rational target metric $G_t$, and a nonzero rational scalar $\gamma_t$. Put $V_t=\det(T_t^t G_t T_t)\gt0$. The identity has standard metric and scalar 1. Every prime allows the identity, and only finitely many admit other maps. For **every** allowed map at $p$ require a $p$-integral metric and $p$-integral $\gamma_t T_t Z$. In particular $Z$ is integral.

Find the largest coefficient lattice

```math
E_p=\lbrace a\in\mathbb Z^n:\ T_tYa\in\mathbb Z_{(p)}^{d_t}
\ \text{for all allowed }t\rbrace ,
```

where $d_t$ is the target dimension and $\mathbb Z_{(p)}$ consists of rationals with denominator prime to $p$. Stack the matrices $T_tY$, clear their common denominator $b$ and solve the resulting linear congruences modulo $p^{v_p(b)}$. In Smith coordinates a diagonal entry $s$ requires a multiple of the modulus divided by its gcd with $s$. This proves maximality and yields a column Hermite basis $U_p$ of index $i_p=\lvert\det U_p\rvert$, a power of $p$. Set $J=\prod_p i_p$.

This construction is an intersection of inverse images. Equivalently it is the kernel of the joint map to the direct sum of the coordinate quotients by the local integral modules. Every coefficient homomorphism meeting all the conditions factors uniquely through the inclusion. It expresses simultaneous integrality, distinct from equality of rational paths. The maps are evaluated before this test, leaving the category-equation graph operators unchanged.

Even $D=1$ can hide a nontrivial local index. In the following plane the first coordinate of the image is integral exactly when the two input coefficients have the same parity.

```pycon
>>> Y = ((F(1, 2), F(1, 2)), (0, 2))
>>> r = complete_basis(Y, 2)
>>> r.basis_gram, r.places[0].correction.columns, r.index
(Fraction(1, 1), ((2, 1), (0, 1)), 2)

```

## 4. A factorization with an equality test

Choose one allowed $t=t(p)$ per prime. Use the same choice to form both families

```math
A=\mathcal H((\gamma_{t(p)}^{-2})_p),\qquad
R=\mathcal H((1/V_{t(p)})_p).
```

Let $F_p$ be the Gram determinant in metric $G_t$ of the columns $[T_t Y U_p\mid\gamma_t T_t Z]$. Then

```math
C J^2 A^m R
=\frac{C}{D}\prod_p p^{v_p(F_p)}\ge 1 .
```

**Finite part.** Pull the target metric back to the source by $T_t$. In the basis $X$ its determinant is $D V_t$, also for a rectangular map. The block change of columns multiplies this by $i_p^2\gamma_t^{2m}$. Thus $F_p=D V_t i_p^2\gamma_t^{2m}$. It is positive by injectivity and independence, and $p$-integral by the two integrality tests and the metric assumption. Multiplying its local powers yields $D J^2 A^m R$ by the rational product formula. This is a positive integer. Its value is 1 exactly when every corrected determinant is a local unit. The schedule, the denominator primes of $Y$ and the prime support of $D$ suffice. At every omitted prime $F_p=D$ is a unit.

**Real part.** Orthogonalize the columns of $Z$ after $Y$. The squared volume $D$ is $D_Y$ times the product of the squared residual lengths, each at most $M$. Hence $C/D\ge1$. Equality holds precisely when the auxiliary columns are perpendicular to the original span, pairwise perpendicular and of equal length. For $m=0$ these conditions are vacuous. Joint equality requires both the finite and real tests.

```pycon
>>> X = ((1, 1, 0), (0, 1, 0), (0, 0, 2))
>>> r = complete_basis(X, 1)
>>> r.basis_gram, r.finite_loss, r.real_loss, r.bound, r.verifies(X, 1)
(Fraction(4, 1), 4, Fraction(4, 1), Fraction(16, 1), True)

```

The square of the longest auxiliary length is 4. The two residual squared lengths are 1 and 4. The upper estimate uses 4 twice. The factor 4 from this substitution is independent of the factor 4 from the determinant at 2.

## 5. What can be optimized separately?

Keep the basis, maps, scalars and allowed sets fixed. For each prime let $a_t=2v_p(\gamma_t)$ and $r_t=v_p(V_t)$. Minimizing the bound over choices of twists amounts to minimizing $m a_t+r_t$ at each prime. The correction lattice is unchanged since it already uses every allowed twist. The ratio of the best valid bound to the expression using the two separate minima is the positive integer

```math
\prod_p p^{\min_t(m a_t+r_t)-m\min_t a_t-\min_t r_t}.
```

Each exponent is nonnegative. For $m\gt0$ it vanishes precisely when one allowed choice realizes both minima at this prime. With no auxiliary columns only the volume matters. Section 1 has exponent 4 at 2. The method `best_schedule` breaks ties by name. Re-evaluate that schedule to see its witnesses. The formula assumes free choice **across primes**. A requirement to choose one global twist would change the problem.

```pycon
>>> half = AuxiliaryLift(Lattice("H", I), ((F(1, 2), 0), (0, 1)), 1)
>>> third = AuxiliaryLift(Lattice("T", I), ((F(1, 3), 0), (0, 1)), 1)
>>> lifts = (half, third)
>>> r = complete_basis(I, 1, lifts, ((p, ("I", "H", "T"), "I") for p in (2, 3)))
>>> best = complete_basis(I, 1, lifts, r.best_schedule)
>>> r.index, r.bound, tuple(p.selected for p in best.places), best.bound
(6, Fraction(36, 1), ('H', 'T'), Fraction(1, 1))

```

## 6. The ternary chain and the upstream comparison

Use the [evaluated composite](chain-minors.md) $T=-I/3$ at 3. Take $X=I$, $n=m=1$, $\gamma_T=3$. The least common index is 3. Thus $J^2 A=81$. With a standard target $V_T=1/81$ and $R=1/81$. The bound is exact. With the ternary trace metric the matrix has diagonal entries 2 and off-diagonal entries $-1$. Its determinant 3 multiplies $V_T$ by 3. The corrected images are still $-e_1,-e_2$, but now their Gram determinant is divisible by 3. The trivial twist and the original source metric stayed fixed throughout.

```pycon
>>> s, t = ternary_completion(), ternary_completion(trace_metric=True)
>>> s.index, s.scalar.minimum, s.volume.minimum, s.bound
(3, Fraction(9, 1), Fraction(1, 81), Fraction(1, 1))
>>> t.places[0].corrected_gram, t.volume.minimum, t.bound
(Fraction(3, 1), Fraction(1, 27), Fraction(3, 1))

```

[CXVI](index-covolume.md) took the volume multiplier equal to 1 without auxiliary columns. Here the signed volume height can recover a factor that choice loses. In logarithms the new inequality has terms $\log D_Y$, $2\log J$, $m(\log M+\log A)$ and $\log R$. The [upstream argument](theta-source-index.md#signed-heights-and-completion) supplies bounds for these terms from conjugate estimates, auxiliary forms and ratios of lift determinants. It has additional obligations at conjugate places. The elementary choices here do not establish those estimates or give an automorphic theta lift.

**Scope and reproduction.** The factorization and equality test are independent deductions using standard determinant and valuation identities. There is no novelty claim. [Lean](../lean/AuxiliaryHeights.lean) checks integer cost identities, the common-minimizer test and two planar polynomial identities. The higher-dimensional argument and the use of upstream lemmas are written proofs. [Python](../src/lattice_filtration_equations/auxiliary_heights.py) uses exact rationals. The [CX](rational-product-formula.md) limit of $10^8$ applies to reduced components passed to its factorization routine, including the tail, prime labels, original coordinate denominators and $D$. [Tests](../tests/test_auxiliary_heights.py) include direct denominator and residue counts. No new dependency is required.

```bash
python -m lattice_filtration_equations.auxiliary_heights
python -m doctest -v doc/auxiliary-heights.md
python -m unittest discover -s tests -p test_auxiliary_heights.py
```
