# Worked examples XI: unequal A2 components and discovered adapted bases

Let $`K=\begin{pmatrix}a&b\cr b&c\end{pmatrix}`$, $a\gt 0$, $D=ac-b^2\gt 0$, and $`H=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$.
The rank-four lattice with Gram $G=K\otimes H$ has a complete canonical
filtration for every such real K; the executable solver accepts exact
rational entries. Unlike X, the swap need not be an isometry.
We use the same increasing-slope convention and existence/uniqueness
of the canonical filtration. No unsuccessful search proves semistability.

## 48. A rotation and a minimum identity

Write a vector in block coordinates as $(x,z,y,w)$, and put $p=(x,y)$,
$q=(z,w)$. Set $Q(t)=t^TKt$. The squared norm is

$$
Q(p)+Q(q)+Q(p+q).
$$

For integral p,q not both zero, at least two of p,q,p+q are nonzero.
Let m be the minimum of Q on nonzero integer vectors (it exists by
positive definiteness). The norm is at least $2m$, attained by taking
p a shortest vector and $q=0$. Thus the exact shortest squared norm of G
is $2m$, without searching a four-dimensional ball.

The blockwise integral rotation $R=\mathrm{diag}(J,J)$, $`J=\begin{pmatrix}0&-1\cr 1&1\end{pmatrix}`$,
preserves G and satisfies $R^2-R+I=0$. Every canonical stage is invariant
under R by uniqueness. An invariant real subspace is even-dimensional:
on it $(2R-I)/\sqrt3$ squares to -I, giving a complex vector-space
structure. Consequently the only possible proper canonical stage has
rank two.

    >>> from lattice_filtration_equations.unequal_classification import verify_universal_identities
    >>> verify_universal_identities()
    True

## 49. All invariant planes have a triangular integral basis

Let W be any saturated R-invariant rank-two sublattice and choose a
shortest nonzero vector u of W. Then u,Ru are independent (R has no
real eigenline), with equal squared norms n and inner product n/2:
$R^{-1}=I-R$ and R is an isometry. They span W over the reals.
For any v in W write $v=\alpha u+\beta Ru$. Subtract integer multiples
of u,Ru by rounding the two coefficients to nearest integers.
The residual belongs to W and has squared norm
$n(s^2+st+t^2)\le3n/4$, since $|s|,|t|\le1/2$.
By minimality it must be zero. Thus u,Ru form an integral basis of W,
and its squared covolume is $3n^2/4\ge3m^2$.

The full squared covolume is $9D^2$. A proper first stage of a nontrivial
canonical filtration must have smaller slope than the whole lattice.
For a rank-two stage this requires its squared covolume squared
to be strictly less than $9D^2$. Therefore if $m^2\ge D$ no invariant
plane can destabilize: the whole rank-four lattice is semistable,
including equality. This is a geometric exclusion proof, not a
heuristic or a finite enumeration.

If $m^2\lt D$, Gauss reduction of K supplies a primitive shortest vector
u and unimodular complement v. Lift that row basis by tensoring with
$`I_2`$. The projected Gram blocks are mH and $(D/m)H$ (scalar Schur
complement); each is semistable by the A2 argument in IX, and their
slopes strictly increase because $m\lt D/m$. Saturation follows from
unimodularity. Thus the strict flag is canonical. Write $F$ for the
canonical filtration (the sequence of stages). Equivalently:

$$
F(K\otimes H)=\mathrm{lift}(F(K))
$$

where this statement concerns the stages, not an equality of graph
expressions or maps. It holds for every positive binary K, not just
a prescribed parametric chamber. For any proposed primitive first
row (s,t) with $Q(s,t)\gt 0$, the condition $Q(s,t)^2\lt D$ is sufficient
and necessary for its lifted two-block flag to be strict canonical.
The polynomial inequality is an exact chamber description; the
algorithm uses the existing rank-two solver rather than enumerating
all chambers or solving arbitrary symbolic inequalities.

## 50. Unequal components, rational wall and sign changes

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.unequal_classification import classify_unequal
    >>> weak=classify_unequal(3,2,4)
    >>> weak.canonical_ranks,weak.quotient_determinants
    ((0, 4), (Fraction(576, 1),))
    >>> classify_unequal(1,-2,5).canonical_ranks
    (0, 4)
    >>> mixed=classify_unequal(4,-8,17)
    >>> mixed.canonical_ranks,mixed.basis[:2]
    ((0, 2, 4), ((2, 0, 1, 0), (0, 2, 0, 1)))
    >>> mixed.quotient_determinants
    (Fraction(3, 1), Fraction(48, 1))
    >>> mixed.canonical_flag.canonical
    True
    >>> classify_unequal(4,8,17).basis[0]
    (2, 0, -1, 0)
    >>> classify_unequal(F(4,3),F(-8,3),F(17,3)).canonical_ranks
    (0, 2, 4)
    >>> classify_unequal(1,2,4)
    Traceback (most recent call last):
    ...
    ValueError: Require a>0 and a*c>b*b

The mixed generator has coefficient 2, outside a search restricted
to signed unit combinations. Its primitive line in K is discovered
by exact reduction, not chosen in advance. The existing certifier
independently checks the strict flag, projected metrics and slopes.
The single rank-four block uses the separate invariant-plane proof.
In the weak example $D=8$ and the full squared covolume is $9\cdot8^2$.

    >>> from lattice_filtration_equations.semantics import context_equal
    >>> e,t=mixed.diagram()
    >>> print(t)
    C(Z) * C(W) * C(L)
    >>> context_equal(e,t)
    True
    >>> print(weak.diagram()[1])
    C(Z) * C(L)

W denotes the actual saturated prefix of the returned adapted basis.
Graph selection retains contextual boundary repair; no graph equality
is used to establish the geometric theorem. Run
python -m lattice_filtration_equations.unequal_classification for
bounded discovery and graph saturation controls with matched budgets.
No timing claim is made.

The proof also supplies a larger semistable-block building block:
in an adapted rank-six component basis, take scalar Gram
$T\mathrm{diag}(p,B)T^T$ for a unit lower triangular block matrix T with
bottom-left arbitrary column and bottom-right identity, $p\gt 0$ and
positive binary B. After projecting the first A2 block the remaining
Gram is $B\otimes H$. If B is semistable (minimum squared at least det B)
and $p^2\lt \det B$, ranks 0,2,6 are canonical; equality merges by the
extension theorem in IX. These sufficient conditions are not a full
rank-six classification. The current executable API covers binary K;
a reusable larger-block certifier remains future work.

Lean checks the integer minimum-bound arithmetic with explicit
hypotheses; it does not formalize Gauss reduction, the rounding
argument, or the real invariant-subspace theorem.

**Python example source:** [`unequal_classification.py`](../src/lattice_filtration_equations/unequal_classification.py)
