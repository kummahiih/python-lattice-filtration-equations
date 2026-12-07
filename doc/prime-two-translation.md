# LX. A norm-two element and its prime quotient

Take $N=2$, so $\theta_1=\sqrt2$ and $\mathcal O=\mathbb
Z[\sqrt2]$. Here $C_2(X)=X^2-2$. In the ordered frame
$(1,\sqrt2)$ the columns of the multiplication map for
$2-\sqrt2$ form the matrix

$$
\begin{pmatrix}2&-2\cr-1&2\end{pmatrix}.
$$

Its determinant is $2$, and the quotient by its image
has two elements. More explicitly, $a+b\sqrt2\mapsto a\bmod2$
is the quotient map. It sends $\sqrt2$ to zero since it
equals $2$ in the quotient. The distinct element $2$ has
norm $4$. In the quotient by $(2)$ the class of $\sqrt2$
does *not* vanish, though its square is zero. This
four-element quotient is not a field. In particular,
vanishing of the same polynomial after reduction does
not mean that both quotients behave alike.

    >>> from lattice_filtration_equations.prime_two import prime_two_witness
    >>> coefficients, value_at_two, indices, evaluations, nilpotent = prime_two_witness()
    >>> coefficients, value_at_two, tuple(map(int, indices))
    ((1, 0, -2), 2, (2, 4))
    >>> evaluations, nilpotent
    ((0, 1), (True, True))

The graph-supported evaluation sends the root coordinate
to zero and sends $3+5\sqrt2$ to one in the prime quotient.
In the control ring the root coordinate itself is nonzero
but its square vanishes.

## Lemma 15.3: recurrence, root and degree

Put $C_0(X)=2$, $C_1(X)=X$, and
$C_{j+1}(X)=XC_j(X)-C_{j-1}(X)$ for $j\ge1$.
These polynomials are integral. The first is not monic,
but $C_1$ is monic of degree one, $C_2=X^2-2$ is monic
of degree two, and each next step increases the degree
by one while preserving the leading coefficient.
For invertible $y$, multiplying $y^j+y^{-j}$ by
$y+y^{-1}$ gives the terms of degrees $j+1$, $-j-1$,
$j-1$, and $1-j$. Subtracting the previous pair
leaves exactly $y^{j+1}+y^{-j-1}$. This proves by induction

$$
C_j(y+y^{-1})=y^j+y^{-j}.
$$

Let $z$ be the primitive $4N$-th root and
$\theta_1=z+z^{-1}$ from Definition 15.1. The element
$z^N$ is a primitive fourth root, whose inverse is its
negative. Thus $C_N(\theta_1)=0$. Since $\theta_1$
generates the field of degree $N$ and the vanishing
polynomial is monic of degree $N$, it is the minimal
polynomial. This includes $N=1$ with $\theta_1=0$ and $C_1=X$.

## Norm and quotient

The conjugates of $\theta_1$ are exactly the roots of
$C_N$. Taking the product of $2-\theta_{1,v}$ over all
embeddings gives $C_N(2)=2$, the recurrence identity at
$y=1$. This product is the ordinary field norm, not the
normalized trace used in [LIX](trace-dual-coordinates-translation.md).
Equivalently it is the determinant of multiplication by
$2-\theta_1$ on the field as a rational vector space.
In an integral basis the map preserves $\mathcal O$, and
the determinant gives the index of its image. The quotient
by $\mathfrak p=(2-\theta_1)\mathcal O$ therefore has
cardinality two and is a field, isomorphic to $\mathbb F_2$.
Since $\mathcal O$ is commutative this shows that the
stated ideal is prime. It does not by itself prove a
ramification exponent or classify all ideals above two.

A second way to see the explicit quotient map is to use
$\mathcal O=\mathbb Z[X]/(C_N)$. The presentation holds
since the generator is integral, $C_N$ is monic, and
division by $C_N$ over the integers reduces any other
relation to degree below $N$, where none exist.
Adding the relation $X=2$ gives the quotient
$\mathbb Z/(C_N(2))=\mathbb Z/(2)$. This algebraic
presentation complements the source's norm-and-index proof
rather than replacing it silently.

## What the category equation does

Fix a two-coordinate frame for $1$ and $\theta_1$ in the
example. The quotient relation says the $\theta_1$ tag has
zero evaluation in $\mathbb F_2$. With that fact supplied,
the category residual of the full support by that tag
retains only the constant-coordinate interface. It then
lets us read off which integer coefficient must be
reduced modulo two. In the control $\mathcal O/(2)$,
the same residual would be invalid as a quotient map:
the $\theta_1$ coordinate remains nonzero there. The
graph does not derive the annihilation relation or the
prime index. An ordinary substitution is shorter here;
the graph explicitly checks the retained interface, not
the field computation.

## Original Lean bodies

Printed Lemma 15.3, p. 97 in [the pinned
source](source-proof-index.md).
`proof/QL/Algebra/Polynomial/Chebyshev.lean`,
`aeval_chebyshevC` and `eval_chebyshevC`, give the
recurrence calculation over invertible inputs.
`proof/QL/NumberField/RealSubfield/Field.lean`,
`aeval_add_inv_cN`, `minpoly_eq_cN` and `minpoly_add_inv`,
use the primitive fourth root and degree.
In `PrimeTwo.lean`, `eval_two_cN`, `norm_two_sub_theta`,
`absNorm_prime2` and `nonempty_quotient_prime2`
carry the norm to the ideal index and construct the
quotient field. The local example reuses the same
determinant-as-index step in one explicitly given basis.

Local Lean proves `SlopeProof.chebyshevPairAtTwo_constant`:
the integer pair $(2,2)$ stays fixed under the recurrence
evaluated at two. It does not formalize the symbolic
polynomials, field norm, or quotient ideal in this repo.

Run with `python -m lattice_filtration_equations.prime_two`.

**Python example source:** [`prime_two.py`](../src/lattice_filtration_equations/prime_two.py)
