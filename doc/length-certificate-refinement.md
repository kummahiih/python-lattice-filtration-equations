# CV — Arithmetic refinement of geometric length certificates

This chapter extends [CIII](filtration-length-bounds.md) and
[CIV](length-certificate-synthesis.md). The objective remains the
Euclidean successive minima of the
[pinned source definitions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean).
The refinement is elementary rational quadratic arithmetic and
Hadamard's inequality, not a reconstruction of a paper algorithm.

## 1. A discrete grid for squared norms

For rational positive definite Gram G, let delta be the positive
rational gcd of its diagonal and twice-off-diagonal entries.
Clearing denominators reduces this gcd to an integer gcd. For all
integral x,

```math
q(x)=x^{\mathsf T}Gx
=\sum_i G_{ii}x_i^2+2\sum_{i\lt j}G_{ij}x_ix_j
\in \delta\mathbb Z.
```

Conversely the diagonal and cross coefficients are integer linear
combinations of the values on coordinate units and pair sums. Thus
delta generates the additive group of squared norms and is invariant
under unimodular coordinate changes. This does not imply that every
multiple of delta is represented by a vector.

If b is a verified lower bound on an attained squared minimum s,
then the next multiple of delta at or above b is still a lower
bound. The checker finds it by integer binary search, comparing
positive rational powers. A verified upper bound on the attained
value bounds the search interval, even if the upper bound itself
does not lie on this grid. The search is limited to 4096 integer
bits and the existing power budget, with no numerical radicals.

## 2. Round rank volumes before relaxing them to lengths

Every rank-j integral sublattice has an integral decomposable
exterior coordinate vector. Its squared volume is a quadratic
value for the grade-j compound Gram, so the quadratic content of
that Gram is also a valid volume grid. At full rank the grid is
the squared covolume of the whole lattice. A compound grid is
optional when its dimension exceeds the configured budget.
It need not be the largest possible grid for decomposable vectors.

The rank-j determinant lower bound comes from the a=0 window
of CIII, not from an arbitrary lower bound on a length product.
Hadamard on a nested family attaining the successive minima gives
a rank-j sublattice whose squared volume is at most the product
of verified length uppers through rank j. Thus the same integer
grid search can tighten the universal rank-volume lower bound,
before deriving CIII window inequalities.

If $V_j\ge B_j$ is a rounded rank-volume bound, and a checked
saturated prefix of rank a has squared covolume A, CIII gives

```math
\prod_{k=a+1}^{j}s_k\ge B_j/A.
```

Without a volume grid, keep the original power inequality.
The checker combines any verified rank bound with any compatible
verified prefix, regardless of which raw proof supplied it.
An additional refinement isolates *any* squared minimum in a
window using the upper bounds for all the remaining factors.
This is valid because all lengths and bounds are positive.
It also preserves monotonicity and the strongest original lower
bounds. Finally round each individual bound on the norm grid.

## 3. Hexagonal example: closing a previously open interval

    >>> from lattice_filtration_equations.transformations import Lattice
    >>> from lattice_filtration_equations.length_synthesis import synthesize_lengths
    >>> from lattice_filtration_equations.length_refinement import refine_lengths,quadratic_content
    >>> H = Lattice("hexagonal",((2,1),(1,2)))
    >>> base = synthesize_lengths(H)
    >>> base.check().exact
    False
    >>> quadratic_content(H)
    Fraction(2, 1)
    >>> c = refine_lengths((base.certificate,))
    >>> c.check().squared_minima
    (Fraction(2, 1), Fraction(2, 1))
    >>> c.verify()
    True

The raw first bound is 1, but positive squared norms are even.
The two coordinate units attain 2, proving both squared minima
exactly. This is the familiar elementary hexagonal norm argument
expressed as a reusable certificate refinement. No new theorem
about the hexagonal lattice or search speed is claimed.

## 4. Proof portfolios and charts

A portfolio contains one through five raw CIII length certificates
on the same named lattice. Recheck all raw witnesses and take the
strongest available lower bounds and smallest verified upper bounds.
The stronger common rank bounds can be combined with all verified
prefix cuts. The result is a replayable certificate, not a cache
of trusted numerical intervals.

The synthesis adapter accepts up to four additional supplied
integral isometries from alternative named charts to the original
lattice. Run CIV in each chart; transport its raw polygon proof
and upper vectors to the original coordinates before combining.
This is optional chart exploration, not automatic chart discovery
or an assertion that graph equality entails metric equality.
Adding valid proofs cannot weaken the reported interval when the
same budgets are sufficient. Incompatible maps or named metrics
are rejected.

The incidence adapter retains CIV's coordinate labels and rechecks
the actual lazy incidence Gram. It does not expand the symbolic
destination cardinalities.

## 5. Verification and limits

Tests compare against independent CII minima, check rational
quadratic content and volume grids, exact radical boundary
comparisons, optional compound fallback, multiple charts,
cross-window isolation, invalid premises and changed incidence
metadata. The rank budget is 12, compound rank at most 32,
and the existing exact arithmetic entry and power budgets apply.
No dependency, new local Lean theorem, general high-rank solver,
cryptographic procedure, paper-algorithm reproduction or measured
runtime speedup is claimed. The printed paper and browser-rendered
mathematics were not independently inspected.

Run with `python -m lattice_filtration_equations.length_refinement`.

**Python example source:** [`length_refinement.py`](../src/lattice_filtration_equations/length_refinement.py)
