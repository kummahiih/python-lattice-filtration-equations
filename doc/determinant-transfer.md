# CLXX — Why the determinant comparison needs more than composition

Suppose two maps measured separately have squared volume factors 4 and 9. A chain associated with them has squared volume factor 576. Where did the extra factor of 16 come from?

## 1. Compare these three calculations

Take standard metrics and the following two arrows. Include a final scaling by 2 in the second arrow.

```math
(x,y)\longmapsto(2x,y,0),\qquad (u,v,w)\longmapsto(2u,6v,14w).
```

The result is $(4x,6y,0)$. Its area factor is 24 and its squared area factor is 576. Compare this with **separate** plane maps $U_1(x,y)=(x,2y)$ and $U_2(x,y)=(3x,y)$.

| Calculation | First quantity | Second quantity | Result |
| --- | ---: | ---: | ---: |
| Use each arrow on its whole domain | 4 | $64\cdot9\cdot49$ | 112896 |
| Use the successive images | 4 | 144 | 576 |
| Use the two separate plane maps | 4 | 9 | 36 before correction |

The first row includes stretching in an unused direction. The second row is [CLXIX](chain-volumes.md). The last row needs a different argument.

The two separate Gram operators are diagonal with entries $(1,4)$ and $(9,1)$. Swap the axes in each to get operators $R_1$ and $R_2$ with diagonals $(4,1)$ and $(1,9)$. Now the **chain** Gram operator has diagonal $(16,36)$, exactly $4R_1R_2$. Taking determinants gives $4^2\cdot4\cdot9=576$.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.determinant_transfer import example, transfer, trace_data, ratio_heights
>>> data = example(scale=2)
>>> result = transfer(data)
>>> result.single_volumes, result.scalar_ratio
((Fraction(4, 1), Fraction(9, 1)), Fraction(4, 1))
>>> result.volume_squared, result.predicted, result.verifies(data)
(Fraction(576, 1), Fraction(576, 1), True)

```

## 2. A finite comparison theorem

For a map $U$ on a selected source of dimension $d$, write $H(U)=U^*U$ for its Gram operator, using the specified metrics. Here the star means **metric adjoint**. In coordinates the matrix is the inverse source Gram matrix times the pullback of the target metric. Write $V(U)=\det H(U)$. Require injectivity on every selected source, so $V(U)\gt0$.

Let $T$ be a chain of length $m$ and $U_j$ the separate maps. Their selected source spaces may differ but must all have the same positive dimension $d$. Supply positive rational scalars $a_j,c$ and operators $R_j$ in one coordinate system on the selected source of $T$. Check both hypotheses.

1. For each $j$, the traces of powers 1 through $d$ of $H(U_j)/a_j$ and $R_j$ agree.
2. The matrix equality $H(T)=cR_1\cdots R_m$ holds in that order.

Then

```math
V(T)=b^d\prod_{j=1}^m V(U_j),\qquad b=\frac{c}{\prod_{j=1}^m a_j}.
```

**Derivation.** For $M$ of size $d$ put $p_i=\mathrm{tr}(M^i)$. In the monic polynomial $\det(tI-M)$ let $c_k$ denote the coefficient of degree $d-k$. Newton's identities give

```math
c_0=1,\qquad k c_k=-\sum_{i=1}^{k}c_{k-i}p_i .
```

For instance, take the formal logarithmic derivative of $\det(I-zM)$, written over a splitting field as the product of $1-z\lambda$ over eigenvalues with multiplicity. Each factor contributes $-\lambda/(1-z\lambda)$. Expanding and multiplying back gives the recurrence by coefficients, with no analytic convergence requirement. The trace formula for powers follows by triangularizing. Division by $k$ is valid over the rationals. A direct use in small positive characteristic would need justification.

Thus the first hypothesis identifies characteristic polynomials, including their constant terms. It gives $V(U_j)=a_j^d\det R_j$. Taking determinants in the second hypothesis proves the formula. Neither a common eigenbasis nor commutativity is required for this calculation. The second hypothesis is a genuine extra test.

## 3. What multiplicities tell us

There are several distinct sources of powers.

| Operation | Effect on the determinant |
| --- | --- |
| An eigenvalue $\lambda$ has algebraic multiplicity $r$ | Its contribution is $\lambda^r$ |
| Take $r$ orthogonal copies of a map | $V(U)^r$ |
| Multiply all output vectors by a rational $s$ | $s^{2d}V(U)$ |
| Multiply the Gram operator by $c$ | $c^d V(U)$ |

Repeating the map with squared volume 36 on two independent copies gives 1296. Doubling each output vector on its original two-dimensional source gives 576. In Section 1 the Gram scalar is 4 because vector lengths were doubled.

```pycon
>>> a = trace_data(((1, 0), (0, 3)))
>>> b = trace_data(((2, 0), (0, 2)))
>>> a.traces, b.traces, a.det, b.det
((Fraction(4, 1), Fraction(10, 1)), (Fraction(4, 1), Fraction(8, 1)), Fraction(3, 1), Fraction(4, 1))
>>> b.multiplicity(2)
2
>>> trace_data(((2, 1), (0, 2))) == b
True

```

**Limits.** The first trace alone misses the difference in determinant. The last example has the same traces as $2I$ for every power but only a one-dimensional eigenspace. The code counts algebraic multiplicity by exact division at a supplied rational root. It does not infer a basis of eigenvectors.

Even two diagonal operators can have matching individual traces of every power while their **joint** multiplicities differ. Put $D=\mathrm{diag}(1,4)$ and $E=\mathrm{diag}(4,1)$. Compare the pairs $(D,D)$ and $(D,E)$. The label $(1,1)$ occurs once in the first pair and never in the second. Both products have determinant 16, yet their traces are 17 and 8. This explains why comparison of individual determinants cannot certify a diagram of operators.

```pycon
>>> from dataclasses import replace
>>> first, second = data.singles
>>> wrong = replace(first, transported=((1, 0), (0, 4)))
>>> transfer(replace(data, singles=(wrong, second)))
Traceback (most recent call last):
...
ValueError: Ordered product does not give the chain Gram operator

```

## 4. Inverse ratios and signed heights

Use a reference comparison indexed by 0. For a finite set of primes supply a comparison indexed by $p$ of the same dimension and length. At all remaining primes use the reference. As in the [upstream lower bound](theta-source-index.md#two-routes-to-the-chain-determinant), take the reference divided by the chosen value.

```math
\frac{V(T_0)}{V(T_p)}
=\left(\frac{b_0}{b_p}\right)^d
\prod_j\frac{V(U_{j,0})}{V(U_{j,p})}.
```

The optimal multiplicative [rational height](auxiliary-heights.md) of a family $(y_p)$ is the product of $p^{-v_p(y_p)}$. Orders add, hence the factorization is **exact** for these signed heights. The upper bounds for general families in the pinned argument can have slack.

In our example, vary the first arrow's horizontal scaling from 2 to $2u$, the unscaled second arrow's vertical scaling from 3 to $3v$ and the final vector scaling to $s$. Adjust the two separate maps accordingly. Then $V(T)=36s^4u^2v^2$. The reference has $u=v=s=1$.

| Prime | $(u,v,s)$ | Scalar ratio before squaring | First single ratio | Second single ratio | Chain ratio |
| --- | --- | ---: | ---: | ---: | ---: |
| 2 | $(1/2,1,2)$ | $1/4$ | 4 | 1 | $1/4$ |
| 3 | $(1,3,1/3)$ | 9 | 1 | $1/9$ | 9 |

```pycon
>>> choices = ((2, example(u=F(1, 2), scale=2)), (3, example(v=3, scale=F(1, 3))))
>>> heights = ratio_heights(example(), choices)
>>> heights.scalar.minimum, tuple(h.minimum for h in heights.singles)
(Fraction(4, 9), (Fraction(1, 4), Fraction(9, 1)))
>>> heights.separate_unit_cost, heights.chain.cost(1), heights.factored
(Fraction(144, 1), Fraction(4, 1), Fraction(4, 9))
>>> heights.chain.minimum == heights.factored
True

```

With multiplier one on each factor, the denominator costs are $4^2\cdot1\cdot9=144$. Combine first and only the denominator 4 remains. Allowing a common rational multiplier for the combined family gives $4/9$. This last change uses the signed real term. Every calculation keeps the same prime choices across all factors.

## 5. Relation to the original research

The [proof map](theta-source-index.md#two-routes-to-the-chain-determinant) explains how the actual argument obtains the two hypotheses. It uses good subspaces, trace identities, Rallis series and an exchange argument on a triangle of lifts. Here the scalars and comparison operators are supplied rational data. The example verifies a finite algebraic implication. It supplies no analytic estimates, construction of automorphic lifts or new priority claim.

[Lean](../lean/ChainVolumes.lean) checks the two-dimensional trace implication and a conditional scalar product formula in any dimension. The general trace argument is a written proof using classical [Newton identities](theta-source-index.md#two-routes-to-the-chain-determinant). [Python](../src/lattice_filtration_equations/determinant_transfer.py) checks the recurrence against elimination and requires the ordered matrix identity. [Tests](../tests/test_determinant_transfer.py) also compare with independent characteristic polynomials and a noncommuting example.

```bash
python -m lattice_filtration_equations.determinant_transfer
python -m doctest -v doc/determinant-transfer.md
python -m unittest discover -s tests -p test_determinant_transfer.py
```
