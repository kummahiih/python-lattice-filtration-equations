# LXII. The same Euclidean lattice over the real subfield

Take $\Lambda=\mathbb Z^4$ with the ordinary dot product.
The signed shift $\zeta$ sends $e_0,e_1,e_2,e_3$ to
$e_1,e_2,e_3,-e_0$, respectively, so $\zeta^4=-I$.
This is rank one over the complex cyclotomic ring of
degree four. Put $T=\zeta+\zeta^{-1}$. Then
$T^2=2I$, and the real subfield degree is $N=2$.
The two vectors $e_0,e_1$ form a real-subfield basis:
$(e_0,Te_0,e_1,Te_1)$ is a unimodular $\mathbb Z$
basis. The real-subfield Gram matrix for the bilinear
metric is

$$
H=\begin{pmatrix}1&\sqrt2/2\cr\sqrt2/2&1\end{pmatrix}.
$$

For example $\langle e_0,e_1\rangle=0$ and
$\langle Te_0,e_1\rangle=1$. The normalized traces of
$\sqrt2/2$ and $\sqrt2(\sqrt2/2)$ are exactly $0$ and
$1$. The matrix $H$ is positive definite at both real
places, with determinant $1/2$. Taking the normalized
trace on the four integral basis vectors gives the same
Gram matrix as pulling back the original dot product.
No vectors were discarded; the integer rank stays four.

A negative control replaces the sum by
$K=\zeta-\zeta^{-1}$. The underlying tagged paths can
have the same endpoints as for $T$, but the new
coefficients make $K$ skew-adjoint, and $K^2=-2I$.
It cannot realize the same real-subfield generator.

    >>> from lattice_filtration_equations.real_subfield import real_subfield_witness
    >>> frame, sums, difference, residual = real_subfield_witness()
    >>> (int(frame[0]), frame[1]), sums
    ((1, True), (True, True))
    >>> difference, residual
    ((True, True, True), ('output:3',))

The frame is unimodular and the two Gram computations
agree. The sum is self-adjoint and squares to $2I$. The
difference has the same first-column support but is skew
and squares to $-2I$. The residual recovers the inverse
endpoint's tag.

## Definition 15.6: the real-subfield action and the new place metrics

Let $\Lambda$ have ring degree $n$ and module rank $k$ as
in [LI](module-definition-concordance.md), and put
$N=\lceil n/2\rceil$. For $n\ge2$ (a positive power of two),
$\zeta$ represents a primitive $2n=4N$-th root and
$\theta_1$ acts as $\zeta+\zeta^{-1}$. This realizes
the restriction to $\mathcal O_N=\mathbb Z[\theta_1]$.
In particular $\Lambda$ is closed under the new action:
both $\zeta$ and its inverse preserve the lattice.
When $n=1$, the real field is $\mathbb Q$ and the
restriction to $\mathcal O_1=\mathbb Z$ is trivial; do not
identify $\theta_1$ with $\zeta+\zeta^{-1}$ in that case.

The real space decomposes by the real places into
eigenspaces of $T$, with the eigenvalue at $v$ given by
$v(\theta_1)$ when $n\ge2$. The eigenvalues are distinct
as the embeddings are determined by the generator. Also
$\zeta^*=\zeta^{-1}$ since $\zeta$ is an isometry, so $T$
is self-adjoint. For different eigenvalues, the
self-adjointness relation gives the difference of the
eigenvalues times the pairing of the corresponding
vectors equal to zero; hence the eigenspaces are
orthogonal. Definition 15.6 assigns to each the metric
$h_v=N\langle\cdot,\cdot\rangle$ on that subspace.

## Lemma 15.7: fixed group, norm, trace and rank

The underlying integer module has not changed. Its
normalized Euclidean metric equals the original dot
product by orthogonality and cancellation of the factor
$N$ against the place mean. In particular leaving out
$N$ would divide the squared norm by $N$. The new
module is finitely generated and torsion-free over
$\mathcal O_N$, hence projective over this ring of
integers. Its rank is $kn/N\le2k$, since a module
basis over the fraction field expands to $N$ times as
many rational coordinates.

For $a\in E_N$ the action on the $v$-space is the scalar
$v(a)$, so

$$
\langle ax,y\rangle
 =\sum_v v(a)\langle x_v,y_v\rangle
 =\mathrm{mean}_v v(a)h_v(x_v,y_v).
$$

For rational lattice vectors $x,y$ this is a
$\mathbb Q$-linear function on $E_N$ with rational values
because the original pairing is rational. The normalized
trace pairing on $E_N$ is nondegenerate: its Gram
matrix in the basis of [LVII](spectral-transport-translation.md)
is diagonal with nonzero entries $1,2,\ldots,2$. Hence
the function is represented uniquely by an element
$h(x,y)\in E_N$ via $a\mapsto\mathrm{tr}(a h(x,y))$.
After extending to real scalars, the evaluations of all
field elements span the full space of place coordinates.
Equality against all these evaluations identifies the
place values of $h(x,y)$ with the given $h_v(x_v,y_v)$.
This establishes that the family is defined over $E_N$,
not just a family with a rational average. The printed
encoding bound is separate and invokes C.3(b); it is not
reproved or implemented in this structural chapter.

## Lemma 15.7: transfer the characterization of the filtration

Take the Euclidean canonical filtration without changing
its definition. Each term is invariant under $\zeta$ by
Theorem 10.1 and uniqueness of the Euclidean canonical
filtration. Thus it is invariant under $\zeta^{-1}$ and
$\theta_1$, and its original saturation as an integer
sublattice gives a saturated $\mathcal O_N$-submodule.
The successive quotient metrics agree: both come from
the same ambient Euclidean orthogonal projection, and
$N$ is the same at every place. In each Euclidean
semistable quotient, saturated $\mathcal O_N$-submodules
give Euclidean sublattices with the same metrics. Their
normalized determinants relate to slopes by (15.1) in
[LXI](normalized-covolume-translation.md) with the same
positive factor $c_N$. So Euclidean semistability implies
module semistability. This implication makes no
claim that *every* Euclidean sublattice is an
$\mathcal O_N$-submodule is needed.

The increasing normalized determinants of successive
Euclidean quotients turn into strictly decreasing
module slopes, because $c_N\exp(-\mu)$ is strictly
decreasing in $\mu$. Thus the transferred flag satisfies
the characterization in Corollary 10.8 and is the
canonical module filtration. This is a proof using
semistability and strict order, not an assertion that
identical ambient metrics force arbitrary lattice
filtrations to agree automatically.

## What the graph computes

For the fixed input $e_0$, combine the two frozen
incidences to the distinct endpoint tags $e_1,e_3$.
The category sum retains both endpoints. Deleting the
forward star gives the inverse endpoint without
hard-coding the surviving coordinate in the residual.
Using the same support for the difference and the sum
exposes the missing hypothesis: the oriented
coefficients decide self-adjointness and the real
field relation. The graph does not supply these signs
or recover the bilinear metric. The general proof of
filtration invariance uses quotient geometry and slope
order rather than graph support.

## Original Lean bodies

Printed Definition 15.6 and Lemma 15.7 (p. 98) in
[the pinned source](source-proof-index.md).
In `proof/QL/P01/Lemmas/LatticeOver.lean`,
`exists_metric_of_selfAdjoint` and
`IsLatticeOver.exists_eigen` realize the orthogonal
places with the metric scale $N$. The bodies of
`IsLatticeOver.imageZ_mod`, `realizes`, `inner_smul`,
`exists_over`, and `rk_eq` distinguish the group, metric,
trace, field definition and rank. The transfer uses
`semistable_of_imageZ` and `IsLatticeOver.term_eq`;
the latter builds the quotient realizations and checks
semistability and strict slope order. The encoding
claim belongs to `proof/QL/P01/Data/PolyZGiven.lean` and
is distinct from these structural proofs.

Local Lean's `SlopeProof.distinct_eigenvalues_pair_zero`
cancels the difference of two distinct supplied integer
eigenvalues to show the mixed pairing vanishes. It does
not construct real eigenspaces, the field-valued metric,
or the canonical flag.

Run with `python -m lattice_filtration_equations.real_subfield`.

**Python example source:** [`real_subfield.py`](../src/lattice_filtration_equations/real_subfield.py)
