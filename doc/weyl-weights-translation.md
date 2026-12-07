# LXVII. Column weights and highest-weight transport

In three dimensions take the row shape $(2,1,0)$. Read its
columns from right to left; they have lengths one and two.
There are nine column-increasing tensors, but the Weyl module
has dimension eight, not nine. The unique weight $(2,1,0)$
in the ambient tensor basis uses the columns $(1)$ and $(1,2)$.

```py
>>> from lattice_filtration_equations.weyl_weights import exact_example, weight_with_occurrences
>>> ambient, weyl, highest, lower, top = exact_example()
>>> ambient, int(weyl), highest
(9, 8, (((1,), (1, 2)),))
>>> lower, top
((1, 1, 3), (2, 3, 3))
>>> weight_with_occurrences(((1,), (1, 2)))
(2, 1, 0)
>>> weight_with_occurrences(((3,), (1, 3)))
(1, 0, 2)

```

## Definition 20.1 and the highest weight

In the [pinned source, printed pp. 121–122](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf),
a tableau fills the Young diagram of a shape $\nu$ by entries in
$[\delta]$. For a column-increasing tableau, record the successive
sets of column entries $A_i$, from right to left. The cardinalities
are the column lengths $c_i$. The weight $\sigma(A)$ is the sum
of their indicator vectors, and $e_A$ is the corresponding product
of exterior basis vectors. These $e_A$ form the standard orthonormal
basis of the ambient tensor space $T_\nu$, complex-linear in the
first metric argument over $\mathbb C$.

A tensor representation here is a rationally defined invariant
subspace of a finite direct sum of tensor products of these
spaces. The weights and weight spaces are for the diagonal torus.
A highest-weight vector is nonzero, of a definite weight, and
fixed by upper unitriangular matrices, equivalently killed by
the raising matrix units acting as derivations.

For $A_i$ of size $c_i$, its indicator is dominated by that of
$[c_i]$: at the $k$-th partial sum, at most $\min(k,c_i)$ slots
can be occupied. Equality at *all* partial sums holds only if
$A_i=[c_i]$. Summing these nonnegative deficits across columns
makes the distinguished weight $\nu$ unique among the tensor
basis vectors: its vector $p_\nu$ comes from the top interval
in every column. Any different basis vector has a smaller
weight in the dominance order. This proves (20.1). Repeated
entries in different columns give multiple weight contributions.

## Exact support and the imported representation theory

Use distinct slot labels for occurrences in the columns. The
fixed rectangular selector removes edges that wrongly join an
entry to a slot. The remaining row counts give the weight.
Collapsing the two occurrences of 1 in the highest example
would incorrectly change its first weight component. This is
a real incidence count; the dominance comparison is the
separate partial-sum deduction, available in the ordinary lane.

Fact 20.2 imports the characteristic-zero highest-weight
classification and its specialization to these Weyl modules.
Record irreducibility, spanning by the stated dense subset
of the lower unitriangular orbit, orthogonal isotypic
decomposition and equivariance of adjoints, and scalar
endomorphisms of a single irreducible. These conclusions
are not deduced by the finite slot check. For the Weyl
dimension formula, the shape $(2,1,0)$ gives numerators
$(2,4,2)$ and denominators $(1,2,1)$, hence dimension eight.
For a rectangle $m\omega_g$ only the $g(\delta-g)$ crossing
pairs have altered numerators, with each ratio at most $m+1$.
For general shapes the factors are at most $1+\nu_1$ after
dividing by the positive gap of their indices. Keep these
bounded dimensions separate from constructing the filtration.
For the unnormalized numerator product, each factor is at most
$\nu_1+\delta-1$, giving the separate bound on that product.

## Remark 20.3: metrics are transported by typed isometries

At a place $v$, a basis change carrying the reference basis
to an $h_v$-orthonormal basis induces isometries for the tensor
and exterior constructions. Equivariance says that the
corresponding square with a given equivariant map commutes,
so its operator norm is unchanged. The proof uses the actual
basis isometries, not merely the graph shape of the square.
The printed unit-flag orbit description uses unitary times
upper-triangular factorization and the highest-weight line.
When invoking it later, distinguish the real flag set from
the complex unitary orbit; an estimate on a larger complex
orbit may imply one on real flags, but these sets should not
be silently identified as real subsets.

The exact finite example checks weights and the dimension
formula on supplied indices; it does not prove Fact 20.2. Local
Lean checks that a zero sum of supplied nonnegative column
deficits forces every deficit to vanish. It does not construct
weights or prove irreducibility.
Run `python -m lattice_filtration_equations.weyl_weights`.

For a fixed rational check, the place metric has Gram
$\mathrm{diag}(4,9,16)$; rescaling the three vectors by
$1/2,1/3,1/4$ makes them orthonormal. The corresponding diagonal
products give isometries on the tensor and exterior powers.
Wedging before or after this typed change gives the same map. The rescaling is a local linear map, not
an integral lattice map. Changing only the first exterior scale from $1/6$ to $1/3$
preserves the support but breaks its isometry and the square.

>>> from lattice_filtration_equations.weyl_weights import place_transport_example
>>> place_transport_example()
(True, True, True, False, False)

For a real flag itself, an invertible real matrix admits a real
QR decomposition. Its upper triangular factor scales the
highest-weight line, so after positive norm normalization one
obtains the real orthogonal orbit up to sign. This is the real
counterpart of the source's unitary/triangular argument on
complexified spaces; it is not an assumption that all complex
unitary images are real.

**Python example source:** [`weyl_weights.py`](../src/lattice_filtration_equations/weyl_weights.py)
