# Worked examples X: complete classification by symmetry

The [parametric families](parametric-families.md) derived a strict
mixed rank-two flag for strong coupling and left weaker coupling
inconclusive. Here we prove that the *whole* rank-four lattice is
semistable throughout the remaining region, not merely at the
equality wall. The proof uses the standard existence and uniqueness
of the canonical filtration of a Euclidean lattice (as in the main
README's characterization). It does not assume that bounded search
finds every sublattice.

## 45. Two isometries restrict the possible canonical stages

Let $`H=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$, $`K=\begin{pmatrix}a&b\cr b&a\end{pmatrix}`$, $G=K\otimes H$ with
$a\gt 0$ and $|b|\lt a$. Write an ambient coefficient vector as (u,v) with
$u,v\in\mathbb R^2$. Two integral unimodular isometries are

$$
\begin{aligned}
S(u,v)&=(v,u),\cr
R(u,v)&=(Ju,Jv),\qquad J=\begin{pmatrix}0&-1\cr 1&1\end{pmatrix}.
\end{aligned}
$$

Indeed $S^TGS=G$ and $R^TGR=G$. The identity
$J^2-J+I=0$ implies that J has no real eigenline: an eigenvalue lambda
would solve $\lambda^2-\lambda+1=0$, whose discriminant is -3.

    >>> from lattice_filtration_equations.equal_classification import verify_universal_identities
    >>> verify_universal_identities()
    True

Any isometry takes saturated sublattices to saturated sublattices,
preserves projected quotient metrics and slopes, and therefore takes
a canonical flag to a canonical flag. By uniqueness it preserves
each canonical stage (not just the unordered set of their ranks).
In particular its real span E is invariant under S and R.

For every (u,v) in E, invariance under S and linearity give both

$$
\left(\frac{u+v}{2},\frac{u+v}{2}\right)\in E,\qquad
\left(\frac{u-v}{2},-\frac{u-v}{2}\right)\in E.
$$

Consequently E splits as the direct sum of its intersections with
the S-eigenspaces $`E_+=\lbrace (x,x)\rbrace `$ and $`E_-=\lbrace (x,-x)\rbrace `$. Since S commutes with R,
each intersection is invariant under R. On each eigenspace R acts
as J, and no nonzero proper real subspace of a two-dimensional
space is invariant under J. Each intersection is therefore either
zero or the entire eigenspace. The only possible proper nonzero
canonical stages have real span E+ or E-, both rank two.

Saturation identifies the stage itself with $`W_+=L\cap E_+`$
or $`W_-=L\cap E_-`$. Their indicated matching generator bases
are integral and extend to unimodular bases of L. The two
eigenspaces are complementary, not nested, so a canonical flag
can have at most one proper nonzero stage.

## 46. Exact slope comparison completes the proof

The whole lattice has squared covolume $D=9(a^2-b^2)^2$.
The two $`W_s`$ have Gram $2(a+sb)H$ and squared covolumes
$`d_s=12(a+sb)^2`$, $s=\pm1$. They are semistable by the
rank-two criterion explained in the preceding collection.

The slope of a rank-two stage is $`\log(d_s)/4`$ and that of L is
$\log(D)/8$, so a destabilizing stage has $`d_s^2\lt D`$. All quantities
being positive, this is equivalent to

$$
\begin{aligned}
4(a+sb)^2&\lt a^2-b^2\cr
\iff (a+sb)(3a+5sb)&\lt 0\cr
\iff 3a+5sb&\lt 0.
\end{aligned}
$$

The factorization and isometry identities are checked symbolically
by verify_universal_identities, not just at sampled metrics.

If L is not semistable, its canonical flag has a proper first
nonzero stage whose slope is strictly less than the slope of L:
the latter is the rank-weighted average of the strictly increasing
quotient slopes, by multiplicativity of projected covolumes.
The symmetry argument exhausts all such possibilities. Thus
when neither candidate destabilizes, L must be semistable.
At equality the same conclusion follows (or use the equal-slope
extension theorem from IX).

If one candidate destabilizes, the mixed flag has the two
semistable quotient metrics derived in IX and strictly increasing
slopes. This also follows from the existing exact flag certifier.
The complete classification on the positive-definite domain is:

| Condition | Canonical ranks | First proper stage |
| --- | --- | --- |
| $5\lvert b\rvert\le3a$ | 0,4 | None |
| $5b\gt 3a$ | 0,2,4 | W- |
| $-5b\gt 3a$ | 0,2,4 | W+ |

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.equal_classification import classify_equal
    >>> case=classify_equal(1,F(1,2))
    >>> case.candidate_det_squared
    (Fraction(27, 1), Fraction(3, 1))
    >>> case.det_squared
    Fraction(81, 16)
    >>> case.slope_comparisons
    (1, 1)
    >>> case.canonical_ranks,case.verify()
    ((0, 4), True)
    >>> classify_equal(5,3).slope_comparisons
    (1, 0)
    >>> classify_equal(5,3).canonical_ranks
    (0, 4)
    >>> case=classify_equal(1,F(-3,4))
    >>> case.selected_sign,case.canonical_ranks
    (1, (0, 2, 4))
    >>> case.canonical_flag.basis[0]
    (1, 0, 1, 0)

The Python verifier checks the arithmetic premises, isometries and
both supplied rank-two flags. The invariant-subspace exclusion
above is a mathematical proof, not an enumerated Python check or
a complete Lean formalization of canonical filtration.

## 47. Select the canonical inclusion graph

Coordinate components U,V and eigenspace blocks W+,W- are four
distinct saturated proper intermediates. Use an optional direct
edge in the candidate family:

    F = C(Z)*(C(U,V,W+,W-)+I)*C(L).

For a semistable metric, reject all four intermediate paths but
retain the direct edge. Restore exposed boundary ports:

    F - C(Z)*C(U,V,W+,W-)*C(L) + C(Z)*O + O*C(L)
      = C(Z)*C(L).

For a destabilizing eigenspace, reject the other three paths and
the direct edge. This is the existing boundary-repair identity.
The selection is a graph equality checked by context_equal, not
a proof of geometric semistability.

    >>> from lattice_filtration_equations.semantics import context_equal
    >>> weak=classify_equal(1,F(1,2))
    >>> expression,target=weak.diagram()
    >>> print(target)
    C(Z) * C(L)
    >>> context_equal(expression,target)
    True
    >>> print(case.diagram()[1])
    C(Z) * C(W+) * C(L)

The existing restricted API still returns None for a decreasing
proposed mixed flag; that continues to mean *that certificate*
is inconclusive. The new API uses the separate symmetry theorem.

    >>> from lattice_filtration_equations.parametric import equal_components
    >>> equal_components().specialize(1,F(1,2)).canonical_ranks is None
    True
    >>> from lattice_filtration_equations.discovery import discover_block_flag
    >>> control=discover_block_flag(weak.gram,max_candidates=1000)
    >>> control.found
    False
    >>> weak.canonical_ranks
    (0, 4)

The negative control alone would not establish semistability.
The symmetry proof does. Run python -m lattice_filtration_equations.equal_classification
to compare the existing bounded discovery and three graph saturation modes
with the human-selected forms, using the same budgets. No new dependency
or general higher-rank solver is introduced. For unequal diagonal
entries S generally ceases to be an isometry, so the proof does not
extend automatically to general $K\otimes H$. The next research target
is to exploit other verified isometry groups or larger semistable-block
certificates without relying on failure of bounded discovery.

**Python example source:** [`equal_classification.py`](../src/lattice_filtration_equations/equal_classification.py)
