# XCIX — Factored congruence witnesses and symbolic metrics

This increment of unified symbolic geometry extends
[XCVIII](certified-symbolic-geometry.md) and
[XCVII](geometric-certificates.md) with a structured family of
certificates. It does not compress an arbitrary dense witness:
the product structure is a supplied hypothesis checked at its
small factors. No category-equations operator changes.

## 1. A global bound from a small positive form

Fix a rational Euclidean lattice with Gram $G$, an exterior
grade $g$ and a positive tensor exponent $m$. Let $K$ denote
the grade-g compound of $G$. Suppose a supplied symmetric
positive definite integral matrix $P$ satisfies $P\le cK$.
The tensor form $\Phi=P^{\otimes m}$ satisfies

```math
\Phi\le c^m K^{\otimes m}.
```

To see this, choose a real relative eigenbasis for $P$ against
$K$. Its relative eigenvalues are positive and at most $c$;
the tensor relative eigenvalues are all m-fold products,
hence at most $c^m$. Integrality follows from the integer
entries of the factor. The existing XCVII verifier checks
the small factor with exponent one; the product theorem
then proves the full inequality, not merely sampled entries.

There is a second, more compressed mode: supply a positive
integral ambient form $Q\le bG$. By the same relative
eigenbasis argument using distinct indices,

```math
\bigwedge^g Q\le b^g\bigwedge^g G,\qquad
(\bigwedge^g Q)^{\otimes m}\le b^{gm}K^{\otimes m}.
```

The ambient mode therefore checks only an n-by-n matrix
even when the compound cannot fit in memory. It can be
less sharp than a separately supplied compound factor.
For either mode, the XCVII sublattice argument gives
$V^m\ge1/C$ with $C=c^m$ or $C=b^{gm}$, respectively.
The tensor exponent alone does not improve the rank-wise
bound: taking its positive m-th root gives exactly the
bound of the single exterior factor. The gain is symbolic
representation and transport, not a stronger theorem.

## 2. Address entries without enumerating the basis

A tensor basis coordinate is a tuple of m increasing
grade-g supports. The rightmost tensor factor varies fastest,
matching XCI and XCIV. Each form, metric, or induced inverse
map entry is a product of the corresponding factor entries.
In ambient mode each factor entry is an ordinary g-by-g
minor. In compound mode the lexicographic combination rank
locates the stored entry without enumerating supports.

Let $d=\binom ng$ and $N=d^m$. The dense form contains $N^2$
entries; the stored form factor contains $d^2$ entries in
compound mode or $n^2$ in ambient mode. These counts exclude
the common lattice Gram and small metadata; they are
structural entry counts, not measured memory or elapsed time.

    >>> from lattice_filtration_equations.transformations import Lattice,change_basis
    >>> from lattice_filtration_equations.factored_certificates import *
    >>> L = Lattice("diagonal",((1,0),(0,4)))
    >>> I = ((1,0),(0,1))
    >>> w = FactoredForm(L,1,40,1,I,True)
    >>> w.rank,w.stored_entries
    (1099511627776, 4)
    >>> w.verify().determinant_power_lower
    Fraction(1, 1)
    >>> w.materialize()
    Traceback (most recent call last):
    ...
    ValueError: Full form exceeds dense entry budget

The form determinant is stored as a power of its small
factor determinant. In compound mode the exponent is
$m d^{m-1}$; in ambient mode it is
$\binom{n-1}{g-1}m d^{m-1}$. These are the established
compound and tensor determinant laws, not an expansion.

## 3. Congruence commutes with the product representation

For an integral isometry $A:L\to M$, write
$E=\bigwedge^g A^{-1}$. The dense congruence from XCVIII
is equivalently

```math
(E^{\otimes m})^{\mathsf T}P^{\otimes m}E^{\otimes m}
=(E^{\mathsf T}PE)^{\otimes m}.
```

Thus in compound mode transport only the compound factor.
In ambient mode, Cauchy–Binet moves the congruence even
further down, so transport only $Q$ by $A^{-1}$ and then
take the compound and tensor symbolically. The relative
bound is unchanged. The target small factor is reverified.
The transport obeys identity, inverse and composition as
in XCVIII, with no dense tensor transformation constructed.

    >>> a = change_basis(L,((1,1),(0,1)),"oblique").inverse()
    >>> z = w.transport(a)
    >>> s = ((1,),)*40
    >>> z.entry(s,s) == 2**40
    True
    >>> z.metric_entry(s,s) == 5**40
    True
    >>> z.transport(a.inverse()) == w
    True

The inverse map entry is also available as a product of
minors, so a selected coordinate can be inspected without
building the matrix. This is not a general sparse matrix-vector
algorithm: a dense image of a sparse vector can still be huge.

## 4. Use the same degree polygon ledger

The XCVII polygon checker is refactored internally to take
a verifier for its raw form witnesses. Its public dense API
retains its old contract. The new factored adapter checks
each factor belongs to the supplied lattice and derives
the VerifiedForm ledger using the global product theorem.
Both paths check the same adapted unimodular basis,
strict concavity, complete interior grades and slack
inequalities. No caller-supplied VerifiedForm is accepted
as proof through the public functions.

    >>> c = certify_factored_polygon(L,I,(0,1,2),(w,))
    >>> c.exact,tuple(map(int,c.determinants))
    (True, (1, 1, 4))

The tensor witness of rank $2^{40}$ can certify this small
polygon even though its dense matrix cannot be built.
A rank-20 ambient mode at grade 10 and exponent three is
also checked without compound expansion. This demonstrates
the representation boundary, not a general solution of
large-dimensional lattice problems.

## 5. Controls and limits

Tests independently compare small compound and Kronecker
matrices, determinants, inverse-map entries and dense
XCVII results, transport composition and inverse, huge
tensor and compound ranks, and rejection of nonintegral,
singular or underbounded factors, wrong types and budgets.
Factor snapshot, evaluation, dense expansion and individual
power/product bit budgets are explicit. The latter do not
bound every intermediate integer inside a minor or Schur
elimination. The factored determinant is a formal ledger
until the form premises are checked. No new dependencies,
runtime benchmark, local Lean theorem, source paper
translation or general certificate discovery are claimed.
Browser-rendered Markdown was not independently inspected.

Run with `python -m lattice_filtration_equations.factored_certificates`.

**Python example source:** [`factored_certificates.py`](../src/lattice_filtration_equations/factored_certificates.py)
