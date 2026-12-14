# A boundary case of the finite Fourier square

The earlier binary matched-test square satisfies the ordinary finite SquareLaw. Its trivial multiplicative character cannot satisfy the Fourier variant's primitivity hypothesis. In the upstream definition, for each nonzero $a$ some $c$ must make $\chi(1+ca)$ neither zero nor one. Over the field of two elements every multiplicative character takes only those values. Thus one cannot apply the Fourier theorem to that fixture by choosing a different additive character.

Use the field of three elements, the quadratic character with values $\chi(0)=0$, $\chi(1)=1$, $\chi(2)=-1$, and the additive character $\psi(b)=\omega^b$ for a primitive cube root of unity. For each nonzero $a$, choose $c=a^{-1}$ and obtain $1+ca=2$. The additive character has trivial kernel. These verify the two character hypotheses. The upstream Fourier sum uses the **positive** trace pairing and no prefactor. Complex conjugation is applied to the input datum.

## Matching the source statement

Take $N$ empty and $T$ a singleton. The theorem quantifies over finite types without a positive-cardinality assumption. Then $p$ on the $1$-by-$0$ matrices is a single complex value, $L$ acts on rows of length two, and $L'$ on columns of length two. Set the square scalar to one. For a column $v=(u,w)^t$, put $Jv=(-w,u)$, define $L((0,b))=\chi(b)$, let $L$ vanish on other rows, and set $L'(v)=L(Jv)$.

Multiplication of a row or column by a unit multiplies either function by its quadratic character. For each nonzero first column $v$, choose a second column giving determinant one. The last row of the inverse is then $Jv$. The matching condition on test functions gives $\Psi(v)=\Phi(Jv)$, and support forces both tests to vanish at zero. Reindexing by the bijection $J$ proves the square identity for **all** matched tests. In these dimensions the block reordering is the identity on the two nonempty coordinates.

## Reconstructing the constant

The datum nextDatum is supported on columns $(s,1)^t$ with value $p/3$. Consequently the Fourier transform of its conjugate at a row $(a,b)$ is

```math
\frac{\overline p}{3}\sum_{s\in\mathbb F_3}\omega^{as+b}
=\begin{cases}\overline p \omega^b & a=0,\cr 0 & a\ne0.\end{cases}
```

The left side of the upstream identity is $\overline p L'((1,0)^t)=\overline p$. The right sum before scaling is $\overline p(\omega-\omega^2)$. Thus this nonzero fixture forces $\gamma=1/(\omega-\omega^2)$, with $3\lvert\gamma\rvert^2=1$ as required when $|N|=0$ and $|T|=1$. The argument works for every scalar $p$. It checks the source theorem on these supplied functions; it does not reconstruct the upstream proof for arbitrary dimensions or all admissible $L,L'$.

The executable check below uses $p=1+\omega$ to exercise the conjugation and reduces polynomials modulo the cyclotomic polynomial. All nine frequencies are checked.

```pycon
>>> from sympy import symbols, rem
>>> w = symbols("w")
>>> def reduce(z):
...     return rem(z, w*w+w+1, w)
>>> bar_p = reduce(1+w**2)
>>> transform = {(a,b): reduce(sum(bar_p*w**((a*s+b)%3)/3 for s in range(3)))
...              for a in range(3) for b in range(3)}
>>> all(transform[a,b] == (reduce(bar_p*w**b) if a==0 else 0)
...     for a,b in transform)
True
>>> chi = (0,1,-1)
>>> right_sum = sum(chi[b]*transform[0,b] for b in range(3))
>>> gamma = -(1+2*w)/3
>>> reduce(gamma*right_sum) == bar_p, reduce(3*gamma*gamma.subs(w,w**2))
(True, 1)

```

**Source and scope.** Read the character and Fourier definitions in [FiniteFourier.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Analysis/FiniteFourier.lean) and the statement and proof of [SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean#L477-L504). The proof applies the ordinary square law to the Fourier transform of the conjugate, cancels equal general-linear group orders, and uses the transformed nextDatum lemma. This independent finite example has an empty block and a genuine nontrivial Gauss sum. [CLVII](ternary-fourier.md) treats both blocks of size one and explains the extra factor of three. An identification with automorphic lifts remains open.
