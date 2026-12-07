# CXIII — Clearing denominators one prime at a time

[CXII: relative lattice height](relative-lattice-height.md) · [GRH salvage plan](grh-geometry-salvage-2026-12-06.md)

## 1. A half-length horizontal vector

Take the rational column family $Y=(e_1/2,e_2)$ in the ordinary
two-dimensional integer grid. An integer coefficient pair $(x,y)$
gives the vector $(x/2,y)$. This is integral precisely when x is even.

The allowed coefficient lattice is $2\mathbb Z\oplus\mathbb Z$.
It has index 2 in $\mathbb Z^2$. Multiplying the columns by the
diagonal correction $U=\mathrm{diag}(2,1)$ makes them integral.
The corrected family is the standard basis.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.denominator_clearing import diagonal_clearing, local_correction
    >>> c = diagonal_clearing((F(1, 2), 1))
    >>> c.coefficient_index, c.prime_losses
    (2, ((2, 1),))
    >>> c.minimal_local(2).loss
    1
    >>> c.verify()
    True

In CXII we had a pair of physical lattices L and M and their
intersection K. Here the allowed coefficient lattice is the
inverse image of K under the map from coefficients to M.
Its index is therefore the right-hand index of CXII, not the
left-hand index or the maximum of the two indices.

## 2. Local integrality is less restrictive

At a prime p, a rational is p-integral if its reduced denominator
is not divisible by p. This includes zero. For example, 1/3 is
2-integral but not 3-integral or globally integral.

Given a rational family Y with one or two columns, check a square
nonsingular correction U. Require every entry of U and YU to be
p-integral. The local loss is the nonnegative integer $v_p(\det U)$.
For the half-length example, the identity correction fails at 2.
The correction $\mathrm{diag}(4,1)$ succeeds, but has loss 2 rather
than the minimum 1.

    >>> w = local_correction(c.family, ((4, 0), (0, 1)), 2)
    >>> w.loss, w.verify()
    (2, True)
    >>> local_correction(c.family, ((1, 0), (0, 1)), 2)
    Traceback (most recent call last):
    ...
    ValueError: Corrected columns are not p-integral

A local correction may contain denominators prime to p. Thus the
correction with diagonal entries 2 and 1/3 is valid at 2:

    >>> w = local_correction(c.family, ((2, 0), (0, F(1, 3))), 2)
    >>> w.loss, w.corrected[1][1]
    (1, Fraction(1, 3))

A supplied witness is an upper bound on the minimum loss. It is
not automatically an optimal witness.

## 3. Two denominators, separate prime budgets

Take $Y=\mathrm{diag}(1/2,1/3)$. The global correction is
$\mathrm{diag}(2,3)$, with coefficient index 6. At prime 2 only
the first column needs correction; at prime 3 only the second
does.

    >>> c = diagonal_clearing((F(1, 2), F(1, 3)))
    >>> c.coefficient_index, c.prime_losses
    (6, ((2, 1), (3, 1)))
    >>> [c.minimal_local(p).loss for p in (2, 3, 5)]
    [1, 1, 0]

For diagonal scales $q_i=a_i/b_i$ in reduced form, put
$e_i=v_p(b_i)$. A p-integral correction U makes the family
p-integral only if every entry of its row i is divisible by
$p^{e_i}$ in the local ring. Indeed, if $e_i$ is positive,
the numerator $a_i$ is a p-adic unit and cannot cancel the
denominator's p-power. If $e_i=0$, integrality of U already
gives the needed row condition.

Consequently $U=\mathrm{diag}(p^{e_i})V$ with V p-integral.
Taking determinants gives

```math
v_p(\det U)=\sum_i e_i+v_p(\det V)\ge\sum_i e_i.
```

The diagonal correction with entries $p^{e_i}$ attains equality.
This proves minimality among all nonsingular p-integral correction
matrices, not just diagonal corrections. Globally, each coefficient
must be divisible by $b_i$, so the minimum coefficient index is
$\prod_i b_i$. The prime budget $\sum_p e_p\log p$ is its logarithm;
we store the prime ledger and index exactly, without evaluating logs.

Permuting coordinates merely permutes the row constraints. Permuting
family columns multiplies a correction on the left by the inverse
permutation matrix; its determinant changes at most by sign, so
the minimum loss is unchanged.

## 4. A nondiagonal witness, without an optimality claim

For a family with columns $(1/2,0)$ and $(1/2,1)$, both first
coordinates are halves. The sum of the columns and twice the
second column are integral. The supplied correction has determinant
2 and loss 1 at prime 2.

    >>> y = ((F(1, 2), F(1, 2)), (0, 1))
    >>> w = local_correction(y, ((1, 0), (1, 2)), 2)
    >>> w.corrected
    ((Fraction(1, 1), Fraction(1, 1)), (Fraction(1, 1), Fraction(2, 1)))
    >>> w.loss, w.verify()
    (1, True)

The generic witness checker does not search for an optimal
correction of a nondiagonal family. The tests reject singular,
nonintegral and forged witnesses and independently count
allowed residue classes in the diagonal case.

Run:

```bash
python -m lattice_filtration_equations.denominator_clearing
```

## 5. Source and limits

The pinned [Carries and IndexLe declarations](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L73-L217)
use a matrix over a valuation ring to carry a family into an
integral module, with a bound on determinant valuation. Their
matrix combines vectors by rows; our coefficient-column convention
uses the transpose. The source also combines separate families
by block corrections and controls the sum of prime budgets.

This chapter independently derives the elementary rational
coordinate model. It does not reconstruct the complex
valuation-ring or all-allowed-twists IndexLe predicate. The
diagonal constructor inherits the bounded CXII index domain;
the supplied witness checker supports one or two columns and
primes within the CX bound. No general normal-form search or
new Lean theorem is claimed.

Next: squared areas, Hadamard bounds and the transformation
of Gram determinants under corrections.

**Python example source:** [`denominator_clearing.py`](../src/lattice_filtration_equations/denominator_clearing.py)
