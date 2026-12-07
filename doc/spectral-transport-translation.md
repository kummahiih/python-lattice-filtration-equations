# LVII. From one rational spectral bound to every real place

For $F=2+\sqrt2$ over $\mathbb Q(\sqrt2)$, [LVI](trace-degree-translation.md)
gives the rational trace Gram matrix $Q$ and its leading minors.
Its determinant is $4$ and its trace is $6$. Thus C.1(b)
gives the exact lower bound $\lambda_{\min}(Q)\ge2/3$.
But at the real place sending $\sqrt2$ to $-\sqrt2$, the form
is the scalar $2-\sqrt2\lt 2/3$, because $\sqrt2\gt 4/3$.
The bound for $Q$ cannot be applied to the real places
unchanged. Halving it gives $1/3$, and the greatest power of
two not exceeding $1/3$ is $1/4$. This bound works at both
places; the weaker scalar exceeds $1/4$ since $\sqrt2\lt 7/4$.
All the radical comparisons here can be decided by rational
squaring with positive sides.

    >>> from lattice_filtration_equations.spectral_transport import spectral_witness
    >>> bounds, selected, exceeds = spectral_witness()
    >>> tuple(map(str, bounds))
    ('2/3', '1/3', '1/4')
    >>> selected, exceeds
    (['input:minus'], (True, False))

The Booleans show that the rational bound exceeds the
selected place's eigenvalue, while the rounded transported
bound does not.

## Lemma C.1(b): extract a positive rational lower bound

Let $Q$ be a rational positive definite Gram matrix of
order $d\ge1$. Its eigenvalues are positive; their product
is $\det Q$ and their sum is $\mathrm{Tr} Q$. For any index
$i$, every other eigenvalue is at most the sum, so

$$
\det Q=\lambda_i\prod_{j\ne i}\lambda_j
 \le\lambda_i(\mathrm{Tr} Q)^{d-1}.
$$

Therefore $b=\det Q/(\mathrm{Tr} Q)^{d-1}$ is positive
and no larger than $\lambda_{\min}(Q)$. For $d=1$ the
empty product is one, giving equality. The numerator of
the positive reduced determinant is at least one, so
$\det Q$ is at least the reciprocal of its denominator.
Clearing denominators lets us bound the denominator by a
power of their product. The common denominator and trace
have polynomial bit length in the explicitly encoded input,
as does the rational bound $b$ (the exponent $d-1$ is at
most the number of input rows). This gives a lower bound
$2^{-p(\beta)}$ for some polynomial $p$ in the input length
$\beta$. A mere nonnegative trace would not suffice:
positive definiteness is needed for the nonzero determinant
and the positive eigenvalue factors.

## Lemma 15.2(a): normalize the coordinates before transport

Use Definition 15.1: $N$ is a power of two, $z$ is a
primitive $4N$-th root, $\theta_0=1$, and
$\theta_j=z^j+z^{-j}$ for $j\gt 0$. The normalized field trace
is the mean over the $N$ real embeddings. For
$0\lt j\lt 2N$ the primitive conjugates of $z^j$ sum to zero:
its order is a power of two at least four, and the residues
of odd powers pair with their translates by half the order.
Consequently $\mathrm{tr}(\theta_j)=0$ in this range.

The normalized real trace gives the same mean for the
real expression $z^j+z^{-j}$, since complex conjugate
embeddings restrict in pairs to each real place.

For positive $j,l\lt N$ with $j\ne l$, expanding the products
gives $\theta_j\theta_l=\theta_{j+l}+\theta_{\lvert j-l\rvert}$.
For $j=l$ it gives $\theta_j^2=\theta_{2j}+2$. This gives
orthogonality and squared lengths $1,2,\ldots,2$ for the
normalized trace form. Multiplication stays in the integral
span of this basis since $\theta_N=0$ and
$\theta_{N+i}=-\theta_{N-i}$ for $0\lt i\lt N$. Each basis
element is an integral polynomial in $\theta_1$ by the
recurrence, and that span contains $1$ and $\theta_1$ when
$N\gt 1$, so equals $\mathbb Z[\theta_1]$. For $N=1$ the sole
basis element is $1$. Also $\lvert\theta_{j,v}\rvert\le2$
by the conjugate root formula, and the integral span and
the first trace value give $\mathrm{tr}(\mathcal O)=\mathbb Z$.

## Lemma C.4(b): halve the bound and round down

Let $F$ be definite at every place, and let $Q$ be the
matrix of $\mathrm{tr}\circ F$ in the coordinate basis
$\theta_j e_a$, positive definite by C.4(a). Work over the
real scalar extension. If $x$ is supported at one place
$v$, say $x_v=y$, then

$$
b\sum_{a,j} x_{a,j}^2\le
\frac1N F_v(y,y).
$$

On the other hand, the trace basis identity with weights
$w_j$ equal to $1$ or $2$ gives

$$
\frac1N\lVert y\rVert^2
 =\sum_{a,j}w_j x_{a,j}^2
 \le2\sum_{a,j}x_{a,j}^2.
$$

Combining the two inequalities gives
$F_v(y,y)\ge (b/2)\lVert y\rVert^2$. The support restriction
does not identify the coordinate and place bases; the
positive trace identity bridges exactly that gap. The
guarantee is independent of the chosen real place. Using
the ordinary trace of the rational matrix for C.1(b)
is different from the normalized field trace that builds
that matrix, and from the relative operator trace in LII.

The exact dyadic choice is $\tau_0=2^{\lfloor\log_2(b/2)\rfloor}$.
For a positive rational $p/q=b/2$, the difference of the
bit lengths of $p$ and $q$ is a candidate exponent. Compare
the rational to that power of two and subtract one from
the exponent if it is too large. The bit lengths guarantee
that one adjustment is enough and that the resulting power
lies in $(b/4,b/2]$. It is a polynomial-bit positive
lower bound and needs no floating logs or approximate
eigenvalues.

## What the category equation does

Fix distinct stars for the two real place blocks. Subtract
the positive-place star from their frozen sum: the remaining
support identifies the block to test with a vector vanishing
at the other place. It does not construct its coordinates
in the $\theta$ basis, infer a norm scaling, or calculate an
eigenvalue. A direct place selector is simpler in the fixed
two-place example; the equation shows which typed support
survives and gives a reusable interface check. The algebraic
determinant and trace bounds are separate mathematical
obligations.

## Original Lean bodies

Source locations: C.1(b) p. 256, 15.2(a) p. 97, C.4(b)
p. 258, in [the pinned paper](source-proof-index.md).
`proof/QL/LinAlg/Positive/Spectral.lean`,
`PosDef.det_div_trace_pow_smul_one_le` isolates one spectral
factor and bounds all the others by the trace.
`proof/QL/NumberField/RealSubfield/Trace.lean`,
`tr_theta_mul` records the diagonal normalized trace pairing;
`mean_mul_eq_sum` in `Places.lean` transports it to real place
coordinates. In `proof/QL/P01/Data/Input/Checks.lean`,
`half_mul_trMat_le` supports a vector at one place and uses
the weights' upper bound two, and `tau0_mul_le` and `tau0_le`
combine the determinant ratio and dyadic lower rounding.
`exists_le_tau0` and `exists_tau0_bounds` in
`proof/QL/P01/Data/Poly/Form.lean` tie the exponent size to
the encoded input. No operational use is translated here.

The local theorem `SlopeProof.sum_trace_weight_cap` checks
the finite arithmetic step on supplied nonnegative integer
units and weights one or two. It neither derives those weights
from the trace pairing nor estimates eigenvalues locally.

Run with `python -m lattice_filtration_equations.spectral_transport`.

**Python example source:** [`spectral_transport.py`](../src/lattice_filtration_equations/spectral_transport.py)
