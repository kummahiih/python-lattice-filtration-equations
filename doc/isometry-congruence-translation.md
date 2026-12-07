# LIV. Isometry congruence and admitted projections

Use two integral coordinates with Gram matrix
$G=\mathrm{diag}(1,2)$. The sign change on the first coordinate
is an isometry, is congruent to the identity modulo two,
and is not congruent to it modulo four. Its shortest moved
vector can be taken as $y=e_1$. With divisor two the vector
$(hy-y)/2$ is $-e_1$, which has the *same* norm as $y$.
That is precisely where a seemingly similar proof for
modulus two loses its strict inequality.

    >>> from lattice_filtration_equations.isometry_congruence import congruence_witness, projection_witness
    >>> sign, shear = congruence_witness()
    >>> sign
    (True, True, False, False)
    >>> shear
    (False, True)

The sign results are, in order: isometry, modulus two, modulus
four, and strict shortening with divisor two.
The last line is a separate control: shearing the second
axis by four copies of the first is not an isometry, though it is congruent to
the identity modulo four.

For the other calculation, the first coordinate projection is
orthogonal and maps $J^\sharp$ into $J$. The second is orthogonal
as well but sends the second dual basis vector to $e_2/2$,
outside $J$. On the standard integer plane the same second
projection passes both checks. The graph calculation is the
relative complement of the first frozen diagonal star in the
two-coordinate identity support; it recovers the second axis.
Metric self-adjointness, integrality, and the order comparison
are then checked with matrices, not inferred from that residual.

    >>> projection_witness()
    ((True, True), (True, False), (True, True), True)

The pairs classify orthogonality and admission, for the first
projection on $J$, the second on $J$, and the second on the
standard plane, respectively. The final Boolean checks that
zero and the first projection satisfy the two endpoint order
relations in its interval. The atom conclusion comes from the
rank-one image argument below, not from enumerating projections.

## Proposition 2.1: why congruence modulo four forces the identity

Let $h$ be a lattice isometry and assume $(h-I)L\subseteq4L$.
If some lattice vector moves, take a shortest moved vector $y$.
This exists: start with any moved point and use finiteness of
the lattice points in the closed ball of its length. Write
$hy-y=4v$ with $v\in L$; since $y$ moves, $v\ne0$.
The triangle inequality and norm preservation give

$$
4\lVert v\rVert=\lVert hy-y\rVert
 \le\lVert hy\rVert+\lVert y\rVert=2\lVert y\rVert.
$$

Thus $\lVert v\rVert\le\lVert y\rVert/2\lt \lVert y\rVert$ and
minimality forces $hv=v$. Apply the isometry to the pairing:

$$
b(y,v)=b(hy,hv)=b(y+4v,v)=b(y,v)+4b(v,v).
$$

This contradicts $b(v,v)\gt 0$. Thus $h$ fixes every lattice
point and hence its rational span. Congruence modulo two would
instead give $\lVert v\rVert\le\lVert y\rVert$; the strict
comparison that forces $v$ to be fixed is then unavailable.
The sign change in the example attains equality. Conversely
a congruent matrix need not be an isometry, as the unimodular shear
control shows.

The paper also mentions the usual finite-order integral matrix
version for modulus four. The calculation here is the printed
lattice isometry proof, not a proof by reducing the given
Gram matrix modulo four.

## Definition 2.2: an order on admitted orthogonal projections

The preamble assumes $J$ is integral of rank at least one, so
$J\subseteq J^\sharp$. The additive group $\mathfrak n$ consists
of rational endomorphisms $X$ with $XJ^\sharp\subseteq J$. In
primal coordinates this requires $XG^{-1}$ to be integral, not
just $X$ itself. Composition preserves the condition because
$J\subseteq J^\sharp$. This is distinct from Proposition 2.1's
congruence on the lattice $L$.

For the integral lattice $J$ in the section, the definition
takes orthogonal projections $p$ on $J_\mathbb Q$ for which
$pJ^\sharp\subseteq J$. In basis coordinates with Gram $G$,
the orthogonal projection tests are $p^2=p$ and
$p^T G=Gp$. The separate admission test is integrality of
$pG^{-1}$, since the columns of $G^{-1}$ are the metric dual
basis in primal coordinates. Even an integral self-adjoint
idempotent can fail this test. The identity belongs precisely
when $J=J^\sharp$ (integrality of $J$ gives the other inclusion).

For admitted $p,p'$, the printed order $p'\le p$ means
$pp'=p'$. The equation is equivalent to containment of images:
$p$ is the identity on its image, so it fixes every point of
$\mathrm{im}(p')$ exactly when this image is contained in
$\mathrm{im}(p)$. Orthogonal projection onto a given image is
unique, which makes the order antisymmetric. An atom is a
nonzero admitted projection with none strictly between it and
zero. Any admitted rank-one projection is an atom, by dimension
of the image. This argument does not assert that every atom is
rank one in every metric. The global Boolean algebra and its
connection with sign changes belong to Proposition 2.3.


## Source concordance and what the equations do

Both printed items are on p. 22 of [the pinned paper](source-proof-index.md).
In the original Lean, `proof/QL/P01/Pair/Basic.lean`,
`eq_id_of_four` embeds the form in a real inner-product space
and finds a shortest moved point in a bounded ball. Its main
steps are the same strict norm inequality and pairing contradiction.
`Pair.minkowski` in that file and the coordinate `minkowski`
in `proof/QL/P01/Sieve/Group/Signs.lean` transport the criterion
to different settings. The local theorem
`SlopeProof.minimal_moved_contradiction` combines the last two
implications with supplied exact integer-scaled values; it does
not construct the shortest point or establish a real norm inequality.

`proof/QLStatement/P01/Text/One/Group.lean` defines `IntLat.nn`
and `BB`. `proof/QL/P01/Pair/Signs.lean` separates the idempotent
and self-adjoint conditions (`IsOrthProj`) from membership in
`nn` (`mem_BB`). `mem_nn_iff_act` in Pair/Basic and
`ratM_mem_BB` and `mem_nn` in Sieve/Group/Signs switch between
lattice action and matrix conditions. In primal coordinates
the matrix bridge is $X=xG$ for integral $x$, equivalently
$x=XG^{-1}$ integral.

In the frozen two-axis interface, with typed stars $a$ and $b$,
the category equation `(a + b) - a = b` finds the surviving support;
it does not assume the second support as part of the subtraction.
Ordinary diagonal support subtraction is just as short in this
example. The metric comparison is stronger evidence about the
boundary: both lattices yield the very same residual graph, but
only one admits the resulting projection. Thus no graph equality
alone can decide admission. For Proposition 2.1 the ordinary
norm and pairing proof does all the deductive work. There is no
operational use of these facts in this chapter.

Run with `python -m lattice_filtration_equations.isometry_congruence`.

**Python example source:** [`isometry_congruence.py`](../src/lattice_filtration_equations/isometry_congruence.py)
