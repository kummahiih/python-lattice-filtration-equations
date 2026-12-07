# C — Certified duality and subquotient operations

This chapter extends the unified geometry algebra of
[XCVIII](certified-symbolic-geometry.md) and
[XCIX](factored-congruence-witnesses.md) beyond isometric
isomorphisms. A derived certificate is a replayable proof
from an actual dense or factored integral-form root. It is
not an independently supplied dense form in a new basis.
The distinction is important because duality changes the grade
and quotient changes the rank. Finite level labels have no
automatic dual or quotient semantics in this certificate type.

## 1. Proof objects and their premises

An XCVII or XCIX root checks the supplied saturated flag, its
degree polygon and one integral-form witness for every interior
rank. For squared covolume $V$ of any rank-g sublattice, the
verified form gives

```math
V^{m_g}\ge 1/C_g.
```

Keep the pair $(m_g,C_g)$ as a universal rank bound.
A raw RankBound or PolygonState cannot be supplied in place
of an integral-form root. A PolygonProof instead stores the
raw witnesses and a bounded tape of dual, subquotient and
isometry instructions. Every call to check re-verifies the root
and replays the tape. Derived bounds are generated internally
from the following volume identities and checked against the
same exact polygon ledger as XCVII. This is proof by
composition of sufficient conditions, not certificate discovery.

## 2. Duality: complementary ranks and scaled bounds

Let $D=\det G$ and let a saturated rank-k sublattice of the
dual have annihilator $W$ of rank $n-k$ in the primal.
The signed complement calculation of
[XCIV](exterior-geometry.md) gives the squared volume identity

```math
V_{\mathrm{dual},k}=V_{W}/D.
```

Consequently the primal rank-$(n-k)$ bound implies the
dual rank-k bound

```math
V_{\mathrm{dual},k}^{m_{n-k}}\ge
\frac{1}{C_{n-k}D^{m_{n-k}}}.
```

A nonsaturated sublattice has volume at least that of its
saturation, so the bound remains universal. No inverse of
the original integral form is taken; an inverse would
generally lose integrality.

If $B$ is a unimodular adapted row basis, the dual adapted
row basis is the reverse of the rows of $B^{-\mathsf T}$.
The product of the primal basis with the dual basis transpose is the
reverse identity, so each dual prefix is the annihilator of
the complementary primal prefix. The checker recomputes
this pairing and every derived prefix determinant.
For the candidate and canonical polygons the transformation is
$p^\vee(k)=p(n-k)-p(n)$, by the volume identity and the
least-concave-majorant construction. Both endpoint values
are exact. The same additive error $\eta=\log S/2$ is
therefore valid for the dual.

## 3. Subquotients: lift and adjoin a prefix

Choose two *supplied flag ranks* $a,b$ with $a\lt b$.
Write $F_a\subset F_b$ for their saturated prefix lattices,
and put $A=V(F_a)$. The subquotient $F_b/F_a$ is equipped
with its projected Euclidean metric, not the trailing
principal submatrix. The typed inclusion of $F_b$ into $L$
and the integral quotient map are constructed separately.
The rational orthogonal lift and projector are checked
using the existing Quotient certificate of the transformation
calculus. The inclusion is isometric; the quotient map is
not asserted to be isometric.

For any rank-k integral sublattice $U$ of the subquotient,
take its inverse image $\widetilde U$ in $F_b$. Choose an
integral basis of $F_a$ and integral lifts of a basis of $U$.
This gives a basis of $\widetilde U$ of rank $a+k$.
The Gram determinant Schur identity yields

```math
V(\widetilde U)=A V(U).
```

The parent rank-$(a+k)$ bound then implies

```math
V(U)^{m_{a+k}}\ge
\frac{1}{C_{a+k}A^{m_{a+k}}}.
```

The supplied subquotient flag is the remaining interval of
prefixes, shifted by $a$. Its squared determinants are
$V(F_{a+k})/A$ at its stage ranks. Its chord polygon is
$p_F(a+k)-p_F(a)$. The rank-wise inherited upper bounds
are at most this chord polygon plus the original slack:
subtracting the attained degree of $F_a$ from the parent
upper bound gives exactly the desired inequality. Concavity,
attainment and endpoint agreement give the subquotient
polygon certificate with the same $S$. This argument works
even if the original supplied flag has positive slack and
is not canonical. It does not assert that an arbitrary
saturated sublattice or arbitrary rank interval has this
particular polygon error.

The verifier recomputes the projected Gram and every stage
volume ratio. A rank-one subquotient has no interior ranks
and needs only its two endpoints. We conservatively retain
the original slack factor even there. The zero lattice is
not represented by this positive-rank API.

## 4. Worked proof tape

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.transformations import Lattice,identity_matrix
    >>> from lattice_filtration_equations.factored_certificates import FactoredForm
    >>> from lattice_filtration_equations.derived_certificates import PolygonProof
    >>> L = Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
    >>> I = identity_matrix(3)
    >>> w = (FactoredForm(L,1,40,1,I),FactoredForm(L,2,40,F(1,4),I))
    >>> p = PolygonProof(L,I,(0,1,2,3),w)
    >>> p.check().determinants
    (Fraction(1, 1), Fraction(1, 1), Fraction(4, 1), Fraction(36, 1))
    >>> p.dual().check().determinants
    (Fraction(1, 1), Fraction(1, 9), Fraction(1, 36), Fraction(1, 36))
    >>> p.subquotient(1,3).check().determinants
    (Fraction(1, 1), Fraction(4, 1), Fraction(36, 1))
    >>> q = p.dual().subquotient(0,2).check()
    >>> q.exact,q.bounds[0].bound == 9**40
    (True, True)
    >>> p.dual().dual().check().adapted_rows == p.adapted_rows
    True

The root factor rank may be enormous; the derived operations
do not expand its tensor form. A compatible integral
isometry may also be appended, retaining the rank bounds
and transporting the actual adapted rows. Double dual
recovers the Gram and basis but not the original object
name: the existing named dual types are retained.
The dual of a subquotient corresponds to the complementary
subquotient of the dual via the usual induced isometry;
the two adapted coordinate systems need not be literally
identical. The tests compare the derived ledgers, not
unrelated named map objects.

For a positive-slack example use the same diagonal lattice
and only ranks $(0,1,3)$. The grade-two chord has squared
covolume six, whereas the sharp bound is four. Thus
$S=3/2$ suffices. Passing the certificate does not claim
that this coarse flag is canonical. The dual and the
subquotient interval $(1,3)$ retain that certified slack.

    >>> a = PolygonProof(L,I,(0,1,3),w,F(3,2))
    >>> a.subquotient(1,3).check().slack_factor
    Fraction(3, 2)
    >>> a.dual().check().exact
    False

## 5. Scope and controls

The tests use independent SymPy Schur complements and the
existing small-rank canonical solver, plus nested quotient,
duality, named-bidual and large factored-root controls.
They reject unverified root bounds, invalid roots, nonisometric
maps, non-unimodular bases, wrong flag endpoints and
over-budget tapes. The proof tape has at most 64 instructions;
exact power comparisons reuse the existing bit budget.
The root is rechecked rather than trusted from cached
metadata. No general efficiency or new Lean formalization
is claimed; no new dependencies or category operators are
introduced. Browser-rendered math was not independently
inspected.

Run with `python -m lattice_filtration_equations.derived_certificates`.

**Python example source:** [`derived_certificates.py`](../src/lattice_filtration_equations/derived_certificates.py)
