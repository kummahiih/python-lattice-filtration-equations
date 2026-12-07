# LV. Commuting projections and unimodular summands

Start with $J$ having Gram matrix $G=\mathrm{diag}(1,1,2)$.
The first two coordinate axes each give an admitted orthogonal
projection. The third does not: its dual generator is $e_3/2$.
The greatest admitted projection is the join of the first two
and is not the ambient identity.

Here the assertion about the greatest element needs no
enumeration. If $p$ is admitted then $p$ is integral, since
$p=(pG^{-1})G$. Self-adjointness and idempotence imply the
identity below, with $d_i$ the diagonal Gram entries:

$$
d_i p_{ii}=b(e_i,pe_i)=b(pe_i,pe_i)=\sum_j d_j p_{ji}^2.
$$

In particular $p_{ii}\ge p_{ii}^2$, so an integral $p_{ii}$ is
zero or one. The diagonal term then exhausts the sum on the
right, so the off-diagonal entries in that column vanish.
Dual integrality forces $p_{33}/2$ to be an integer and hence
$p_{33}=0$. This independent argument proves that the four
supports on the two admitted axes are the whole Boolean algebra
in this example, not in every lattice.

For two graph supports $A,B$ in a frozen coordinate frame, the
category residual $A-(A-B)$ recovers common support, while
$A+(B-A)$ forms a union without repeating common edges.
Taking the disjoint sum $(A-B)+(B-A)$ recovers symmetric
difference. These calculate support, conditional on the
mathematical identification with commuting coordinate
projections. They do not prove that the original projections
commute or map the metric dual into the lattice.

For a separate negative control take the ordinary integral
plane and the orthogonal projections onto $e_1$ and $e_1+e_2$.
They do not commute. The second projection has every matrix
entry equal to one half, so fails dual integrality, despite
being self-adjoint and idempotent. Formal intersection of
their images does not make the product a projection.

    >>> from lattice_filtration_equations.projection_boolean import boolean_witness, nonadmitted_witness
    >>> boolean_witness()
    ((True, True, True), (True, True, True), (True, False))
    >>> nonadmitted_witness()
    ((True, True), (True, False), False, False)

In the first result, the three graph-derived matrices are all
admitted; their supports, contextual interfaces and sign
product agree with the separate exact checks. The final
pair says that the ambient identity remains orthogonal
but is not admitted. In the control the first projection is
admitted and the second is only orthogonal. The projections
do not commute, and their product is not idempotent.

## Proposition 2.3(a,b): why the sign map is a bijection

Write $\mathfrak n=\mathrm{Hom}(J^\sharp,J)$ in its rational
endomorphism realization. As in LIV it is an additive subgroup
closed under products. For an isometry $h$ of $J$, duality makes
it an isometry of $J^\sharp$. If $h-1\in4\mathfrak n$, the
difference $h-1$ maps $J^\sharp$ into $4J\subseteq4J^\sharp$. Apply Proposition 2.1 to $J^\sharp$ to obtain $h=1$.

For an admitted orthogonal $p$, the endomorphism $h=1-2p$
acts by minus one on the image and by one on the perpendicular
kernel. It is an involutive isometry, maps $J^\sharp$ into
$J^\sharp$ because $pJ^\sharp\subseteq J$, and thereby maps it
onto itself. Duality then preserves $J$. Conversely, an
isometry $h=1+2X$ with $X\in\mathfrak n$ satisfies

$$
h^2-1=4(X+X^2)\in4\mathfrak n.
$$

Part (a) applied to $h^2$ gives $h^2=1$. Put $p=-X$;
expanding $(1-2p)^2=1$ gives $p^2=p$, and
$h^\dagger=h^{-1}=h$ gives $p^\dagger=p$. Moreover $p$ lies
in $\mathfrak n$ by construction, so is admitted. The formula
$p=(1-h)/2$ shows uniqueness.

## Proposition 2.3(c): Boolean structure with a relative top

The isometries of (b) contain the identity and are closed
under multiplication by closure of $\mathfrak n$ under sums
and products. Each is its own inverse, so they form a group;
it is finite as a subgroup of the lattice isometry group.
The product of two elements also equals its inverse, so
$ab=(ab)^{-1}=ba$. Expanding both products for $a=1-2p$ and
$b=1-2q$ and canceling shows $pq=qp$.

It follows that $pq$, $p(1-q)$, and $1-(1-p)(1-q)$ are
orthogonal projections. Write the last two as $p-pq$ and
$p+q-pq$ to see that all three lie in $\mathfrak n$, even
when $1$ is not admitted. In fact a finite commuting family
of orthogonal projections admits a common splitting into
zero/one eigenspaces: split successively into image and kernel;
commutation makes each earlier piece invariant under every
later split. The projections act as indicators on these
pieces. This proves the intersection, difference, and union
laws in the given order; the greatest member $t$ is the join
of the entire finite algebra. The Boolean complement is
$t-p$, not necessarily $1-p$. Expansion of the sign product
gives the sign of the symmetric difference $p+q-2pq$.

Distinct atoms have zero meet, hence mutually orthogonal
nonzero images. Their number is bounded by the rank. Every
member is the join of the atoms below it: if the relative
remainder after joining those atoms were nonzero, finiteness
would give a minimal nonzero element below that remainder,
contradicting the atom list. Zero products turn the join of
the atoms into their sum.

## Proposition 2.3(d): the image is an orthogonal unimodular summand

For admitted $p$, put $P=pJ^\sharp$. Applying $p$ and $1-p$
splits $J^\sharp$ orthogonally into $P$ and $(1-p)J^\sharp$:
each projection preserves $J^\sharp$, as $pJ^\sharp\subseteq
J\subseteq J^\sharp$. Dualize in the two orthogonal spans.
Then $P^\sharp=J\cap P_\mathbb Q$. This contains $P$ by
admission, and is contained in $J^\sharp\cap P_\mathbb Q=P$
by integrality of $J$ and the splitting. Thus $P=P^\sharp$,
and it is an orthogonal summand of $J$.

Conversely, an orthogonal splitting $J=P\perp P'$ with
$P$ unimodular dualizes to $J^\sharp=P\perp P'^\sharp$.
The metric projection onto $P_\mathbb Q$ sends this dual
onto $P\subseteq J$. Its uniqueness proves the bijection.
By the image-containment criterion of LIV the order becomes
inclusion of these summands: an admitted image is exactly
$J^\sharp$ intersected with its rational span. The orthogonal
summands of a unimodular lattice are themselves unimodular
by dualizing the splitting. Conversely a unimodular summand
of $J$ lying in $P$ splits $P$ by restricting the orthogonal
splitting of $J$. Thus atoms correspond exactly to indecomposable
unimodular summands. A norm-one $u$ gives $p(x)=b(x,u)u$:
pairings on $J^\sharp$ are integral, $p(u)=u$, and the image
$\mathbb Zu$ is rank one. This is an atom, not a converse
claim that all atoms are norm-one lines.

The greatest admitted projection is the identity exactly
when $J$ is unimodular, by the admission test for the
identity. For such a $J$ the atoms give the unique orthogonal
indecomposable decomposition, as any decomposition presents
exactly those atoms.

## Proof obligations and original Lean

This chapter uses [LIV](isometry-congruence-translation.md)
for the level-four identity and the admission and order tests,
and [LII](lattice-conventions-concordance.md) for the dual
of an orthogonal direct sum. The graph computes three support
operations instead of repeating their matrix expansions in
the frozen interface. The involution, commutation, duality and
unimodularity arguments are separate algebra and geometry;
the graph does not replace them. The category expression for
intersection needs two residuals, while product is one step
once commutation of typed projections is available. Neither
notation wins every step.

In local Lean, `SlopeProof.commute_if_squares_eq_identity`
isolates the useful implication from involutions of two
elements and their product, requiring only associativity
and the identity laws on the chosen operation. This can be
reused without supplying an inverse operation or a lattice.
It does not prove that the operators of this chapter are
involutions, that arbitrary category products are associative,
or that the metric or Boolean algebra is formalized locally.

Printed pp. 22–23, Proposition 2.3(a–d), in the [pinned source](source-proof-index.md). In
proof/QL/P01/Pair/Signs.lean, Nested.eq_one_of_four invokes the
congruence lemma on the larger lattice. isIsometry_one_sub,
isOrthProj_of_involution, isOrthProj_of_isIsometry and
bijOn_one_sub give the two directions of (b). The level-two
group is proved using closure and finiteness; the proof of
commutation then uses exponent two. Nested.idems checks the
matrix closure formulas separately from the Boolean algebra.
Part (d) is in bijOn_act, isSummand_act_iff and mem_atoms_iff
for nested lattices, with proof/QL/P01/Sieve/Group/Signs.lean
specializing via bijOn_image, isSummand_image_iff_le,
mem_atoms_iff and span_unit. The same file's signs_boolean
assembles the algebra, atom bound and sum; top_BB records the
split between the Boolean top and ambient identity. The
written common-eigenspace explanation is a derivation of the
Boolean laws, not a claim that upstream uses that construction.

Run with `python -m lattice_filtration_equations.projection_boolean`.

**Python example source:** [`projection_boolean.py`](../src/lattice_filtration_equations/projection_boolean.py)
