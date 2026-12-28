# When can two Poincaré translates share a denominator?

[Relative costs](shared-obstructions.md#3-what-survives-at-a-finite-place) ·
[The frame and its two actions](fixer-audit.md#1-the-weight-and-its-support) ·
[Projection defect](projection-defect.md)

For the shortened argument there is a strong obstruction to sharing.
If two translates carry a common nonzero class modulo the integral
target, their first frame lines must coincide at **every** component,
in both actions. This also holds for a common nonzero complex vector.
It is a stronger test than asking whether an inner product can be nonzero.

The following are written deductions using both editions at
[72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The new separation argument has no upstream Lean verification.

## Statement

Take the admissible data of either edition. Use the notation of the
[fixer audit](fixer-audit.md). Let $K$ be the rank of the source
hermitian space and $f$ the number of infinite places.
Write $G$ for the finite level group,
$Z$ for its center (independent scalars at the chosen places),
$\bar S$ for the reduction of the Bessel subgroup and $M=p_0p_1$.
Let $V$ be the image of the normalized ramified Poincaré map at the
identity in the target $W$. Write $D=\dim W$ and $n$ for the full
source dimension. For a prime $\ell\nmid M$, fix an embedding,
write $\mathcal O$ for its valuation ring and take the integral
target module $L$ in $W$. In the readable edition intersect over
the allowed twists. In compact take one allowed twist at a time.

For any $s,t\in G$, put $H_s=(sV+L)/L$, and similarly for $t$.
These modules contain the obstruction classes of **any** lists from
the indicated translates. We claim

```math
s^{-1}t\notin Z\bar S
\quad\Longrightarrow\quad
sV\cap tV=0,\qquad H_s\cap H_t=0.
```

This includes every prime charged in the [index calculation](index-allowance.md#proof-at-one-prime).
The small primes are below $x_1\le b$, and $N$ differs from both
level primes, which are at least $b^{10}$. See the
[readable parameters](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L89-L136)
and [compact parameters](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L27-L54).
We make no sufficiency claim inside $Z\bar S$.

## Two actions and one character

At a place of residue size $q=p_i$, put $h=\varrho+1$ and write
$e_1,\ldots,e_\varrho,z=e_h$ for the frame. The matrix group there
is the full general linear group in dimension $K+2\varrho+1$.
Use either its given action or $g^\vee=J^{-1}g^{-T}J$, where $J$ is
the split Gram matrix in the lattice basis. Write $\bar U$ for the
reduced Bessel unipotent group.

**Eigenvectors.** On $V$, each $u\in\bar U$ acts by the same character
$\chi(u)$ on every vector. Indeed take the unprojected Poincaré map
$B$ in the coordinates of the unfolding. Block covariance at the
identity gives

```math
\langle u Bx,Bx\rangle=\chi(u)^{-1}\lVert Bx\rVert^2.
```

The inner product is conjugate linear in the first variable. Unitarity
gives $\lVert u Bx-\chi(u)Bx\rVert^2=0$. The good projector commutes with the
action. Restriction, change of source coordinates and the common
scalar normalization preserve the eigenrelation. In particular
the translate at $s$ has image $sV$.

- Readable uses the [scaled unfolding](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L120-L178),
  [block covariance](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/AmplitudeSums.lean#L841-L863)
  and [translation identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L168-L204).
- Compact uses [Petersson unfolding](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/PoincareSeries.lean#L173-L179),
  [block covariance](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/AmplitudeSums.lean#L181-L194),
  the [column coordinates and projection](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/BesselGeneric.lean#L24-L33),
  [centrality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean#L166) and
  [normalization](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L114-L141).
  The common volume in the inner product cancels.

**Character values.** The character on integral unipotents applies
the self-dual additive character to the simple root sum divided by
$M$. This factors through reduction, since equality of reductions
gives equality also in the inverse adjoint action, hence congruence
of each entry modulo $M$. Its values are $M$-th roots of unity.
The [readable character](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L731-L743)
and [compact character](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L386-L396) have the
same description. Distinct values differ by a unit of $\mathcal O$.
Otherwise their quotient $\zeta\ne1$ would reduce to one and
$1+\zeta+\cdots+\zeta^{M-1}=0$ would reduce to $M=0$.
By [stability of the integral target](gram-floor.md#the-source-and-the-target),
$G$ acts on $W/L$. Thus the eigenrelation descends, and even a
nonzero torsion class cannot have two distinct such eigenvalues
for one operator.

**Transvections.** Work in either action at just one component. For
$1\le j\le\varrho$ let $F_j$ be the span of the first $j$ frame
vectors. If a form $\phi$ kills $F_j$, the element acting there by
$1+t e_j\phi$ and elsewhere by the identity belongs to $\bar U$.
Its character is $\psi(t\phi(e_{j+1}))$ for a nontrivial additive
character $\psi$ of that residue field, fixed for this component
and choice of action.

Here is the lift needed for this assertion. In the Eichler map take
the cut just after $j$, lift the coordinate vector of $e_j$ and
the coefficients of $\phi$ with zero lifted to zero, supported in
residues at the selected place or its conjugate only. The conjugate
of the lifted vector vanishes in all components of the chosen action.
The reduced matrix is the stated transvection, with $t$ the residue
of an arbitrary integral multiplier. The simple root sum reduces to
$t\phi(e_{j+1})$ there and zero at all other places over $M$.
The character on this factor is nontrivial. Otherwise a lift of
the single residue one divided by $M$ would pair trivially with
every integral multiplier, forcing integrality by self-duality.
Its nonzero residue before division rules this out.

See the [readable Eichler construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L915-L998)
and [self-duality test](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean#L568-L608).
In compact this is the construction inside
[the flag argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/BoxPartition.lean#L184-L212)
with [the two reductions and self-duality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/LevelBridge.lean#L117-L152).
The displayed character formula is a specialization of these steps.

## The first line forces the whole flag

Translate back by $s^{-1}$ and write $g=s^{-1}t$. Suppose $v\ne0$
belongs to both images, either in $W$ or in $W/L$. Thus $u$ and
$gug^{-1}$ both act on $v$ by $\chi(u)$ for every $u\in\bar U$.

Fix one component and either action. Write $e=e_1$ and $x=ge$ in
that action. If $e,x$ are independent, choose a form $\phi$ with
$\phi(e)=0$, $\phi(x)=1$, $\phi(e_2)\ne0$. If $e_2$ lies in their
plane the last condition is automatic. Otherwise prescribe it by
extending a basis. Choose $\lambda$ with $\lambda(e)=1$,
$\lambda(x)=0$. Then

```math
X(t)=1+t e\phi,\qquad Y(t)=1+t x\lambda
```

belong respectively to $\bar U$ and $g\bar U g^{-1}$. On the plane
with basis $e,x$ these are the two elementary shears. Both fix
$\ker\phi\cap\ker\lambda$ pointwise. For $a\ne0$ multiply them to get

```math
w(a)=X(a)Y(-a^{-1})X(a),\qquad
w(a)w(-1)=\mathrm{diag}(a,a^{-1})
```

on the plane. Since each factor acts on $v$ by a unit, conjugation
by the product leaves the eigenvalue of $X(t)$ on $v$ unchanged.
Yet it takes $X(t)$ to $X(a^2t)$. Choose $a^2\ne1$, possible since
$q\gt3$. As $t$ varies the two character values must differ somewhere,
contradicting separation of the eigenvalues. Hence $ge_1=c e_1$.

A check over the field of five elements uses the two shears directly.
With $a=2$, the conjugation multiplies each parameter by four.

```pycon
>>> def multiply(A, B):
...     u, v, w, x = A
...     y, z, r, s = B
...     return tuple(n % 5 for n in (u*y+v*r, u*z+v*s, w*y+x*r, w*z+x*s))
>>> def X(t):
...     return (1, t % 5, 0, 1)
>>> def w(a):
...     Y = (1, 0, -pow(a, -1, 5), 1)
...     return multiply(multiply(X(a), Y), X(a))
>>> d = multiply(w(2), w(-1))
>>> d, all(multiply(d, X(t)) == multiply(X(4*t), d) for t in range(5))
((2, 0, 0, 3), True)

```

Now suppose $ge_i-c e_i\in F_{i-1}$ for $1\le i\le j$, with
$F_0=0$ and $j\le\varrho$. For any $\phi$ killing $F_j$, conjugate
$1+t e_j\phi$ by $g$. Its image is $1+t(ge_j)(\phi g^{-1})$.
This is a product of the above transvections along $e_i$ for
$i\le j$, since $\phi g^{-1}$ kills $F_j$. Only $i=j$ contributes
to the character. Equality of eigenvalues for every $t$ gives

```math
\phi(e_{j+1})=c\phi(g^{-1}e_{j+1}).
```

Testing all such $\phi$ gives $ge_{j+1}-c e_{j+1}\in F_j$. This
reproves the needed case of
[propagation of leading coefficients](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L1018-L1037).
The new first-line test uses a **common vector**, a stronger premise
than the agreement used in the two upstream moment proofs.

Apply the conclusion in both actions with scalars $c,c'$. Pairing
$gz$ with $g^\vee z$ gives $cc'=1$, since $z^TJz=-N\ne0$ and
$F_\varrho$ is isotropic and orthogonal to $z$. See the
[readable Gram](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean#L596-L602)
and [compact Gram](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/EichlerFlag.lean#L15-L34).
Divide the matrix by $c$. The first flag makes it preserve all
$F_j$ and act trivially on consecutive quotients. The dual flag
gives the same for their annihilators in reverse order. Thus in
level order it is block upper triangular, with every outer diagonal
entry one. On $F_\varrho^\perp/F_\varrho$ the middle matrix fixes
$z$ and the form $z^TJ_0$, with $J_0$ the middle Gram. This means
it fixes the line pointwise and acts by some invertible matrix on
the $K$-dimensional orthogonal complement of $z$ in that block.

Such matrices belong to $\bar S$. Factor out the block upper
unitriangular part and lift the remaining middle action via the
copy of the group of $X_0$. Concretely, at each chosen place lift
the invertible matrix to the local integers (its determinant stays
a unit), use the inverse adjoint at its conjugate, and set all
other components to the identity. The change to the lattice basis
is integral invertible at these places since $N$ is a unit.
The same paired lift works for the unitriangular factor, as the
Gram reverses block order. This proves the claim.

The readable edition proves the [unitriangular description](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean#L291-L355),
[middle reduction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean#L480-L535)
and [product formula](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean#L584-L624).
Compact gives the [lattice chart](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/LatticeChart.lean#L57-L78)
and [product count](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/GlobalToLocal.lean#L273-L296).
The explicit split-place lift above supplies the middle surjectivity
needed for the compact comparison.

## Consequences and limits

**Local index.** Outside $Z\bar S$, for lists $y,z$ in the two
images, $az+by\in L$ implies $az,by\in L$ separately for integral
coefficient rows $a,b$. Thus the relative carrier for $z$ has the
same possible lower diagonal blocks as a standalone carrier.
The [local infimal costs](shared-obstructions.md#3-what-survives-at-a-finite-place)
add. If the lists are translates of the same list, these costs
agree at every local choice by stability, so taking the supremum
also doubles the cost. Different lists can have different worst
embeddings. Neither conclusion determines the size of one charge.
For an involution $g$ outside $Z\bar S$, this also shows that both
unscaled sign kernels coincide with the original coefficient kernel.
Indeed $(1\pm g)y\in L$ for $y\in V$ forces $y\in L$ by separation.
Stability gives the converse, even at two.

There is a simple case of sharing **inside** the exceptional set.
For $u\in\bar U$ and a list $y$ in $V$, the two lists $sy,suy$
differ by the unit $\chi(u)$. Their joint cost equals the cost of
$sy$ alone at every choice of place and twist, since the second
list can be subtracted off integrally. This saves a positive charge
if there is one, but gives zero rank gain. The argument does not
settle sharing with positive rank gain inside $Z\bar S$.

Inside a left coset of the block upper triangular subgroup, one
can take **any number** of distinct left cosets modulo $Z\bar S$
and get a direct sum of obstruction modules. Translate back to the
subgroup. Its elements normalize $\bar U$. Their conjugated
characters are distinct. Equal characters would imply agreement
and the first lines in both actions are already preserved, so the
flag argument puts their ratio in $Z\bar S$. In a relation, isolate one
term by multiplying operators $u-\chi'(u)I$, one per competing
character $\chi'$, each chosen to kill its competitor and act by
a unit on that term. In the complex space these images are mutually
orthogonal. For arbitrary cosets the pair result alone cannot
prove a direct sum. Three lines generated by $(1,0),(0,1),(1,1)$
in a plane over any field illustrate the logical gap.

**Mean intersection.** Take independent uniform $s,t$. Put
$M_0=n^2/(\mathrm{deg}\cdot\mathrm{mass})$. Both editions give
$D\le |G|n^2/M_0$ and $M_0\ge b^{11Kf}|\bar S|n$ by the
[readable dimension](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L91-L107)
and [admissibility](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L475-L516),
or the [compact dimension](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/RowDimension.lean#L13-L25)
and [admissibility](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L266-L311) with
$\mathrm{tailScale}^{44}=b^{11Kf}$. Since there are $f$ chosen
places at each prime, $|Z|\le M^f\le b^{22f}$. This recovers the
[readable scalar coset count](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L85-L108).
Here the count covers **all** nonzero intersections. The
[readable moment estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L207-L251)
also needs the contribution outside those cosets, and the
[compact energy estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L102-L127)
uses link energies. Disjoint images can still give nonzero inner
products. For intersections alone the count yields

```math
\mathbb E\dim(sV\cap tV)
\le n\frac{|Z| |\bar S|}{|G|}
\le b^{(22-11K)f}\frac{n^2}{D}.
```

For $r=\dim V$ the [pair correction](projection-defect.md#exact-loss-and-equality)
therefore satisfies

```math
G_2\ge\frac{r^2-b^{(22-11K)f}n^2}{D^2}.
```

Indeed the mean of the actual projectors has trace $r$, hence
squared Hilbert–Schmidt norm at least $r^2/D$.
The other terms of the pair correction are nonnegative even with
the cap. Already $r\ge n/3$ by the zero-subspace case of
[readable spread](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L332-L364)
after [restriction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L425-L437),
or directly by [compact ramified spread](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L16-L40).
Thus the correction is positive. Its propagated lower bound can
be tiny at the required horizon. Neither edition can discard the
estimate for the gain against a whole previous span on this basis.
