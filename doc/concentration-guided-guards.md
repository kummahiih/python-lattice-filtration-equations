# CXXXVII — Concentration-guided canonical guard selection

A lattice transformation can be valid on a canonical prefix without
being valid on the entire lattice. Use CXXVIII's exact uniform-cell
moment ledger to decide which supplied prefix to try first, then
CXXIX and CXXXIV to certify the actual transformation.

## Mathematical design

In a fixed positive rational orthogonal chart, let the canonical
prefix contain axes I, with squared axis lengths g_i. Its contributions
to the original cell's mean squared distance and variance have shares

```math
m(I)=\frac{\sum_{i\in I}g_i}{\sum_i g_i},
\qquad v(I)=\frac{\sum_{i\in I}g_i^2}{\sum_i g_i^2}.
```

These are not probabilities of membership in a sublattice.
Adding a nonempty block of positive weights strictly increases both
numerators, and both denominators stay fixed. Consequently the two
objectives and canonical prefix rank induce exactly the same order
on this nested family. There is no separate variance-versus-mean
optimization advantage here. Tied slopes enter as one block.
Neither score distinguishes candidates on the same prefix.

[The Lean design](../lean/LatticeConcentration.lean) isolates strict
prefix growth in common integer-cleared units and first-feasible
selection over an explicitly descending finite list. The latter is
optimal among supplied feasible candidates, not among arbitrary
transformations. Its feasibility predicate is a premise, not an
implementation of the geometric tests. For rational weights a
common positive denominator and its square clear the two ledgers.
Lean is a design tool; there is no runtime bridge.

## Exact selection and failure conditions

Every attempted candidate must certify that its detector kernel is the
actual saturated canonical prefix and that the rational reference
agrees there with the integral replacement. Check the rank budget,
then actual injectivity before invoking the norm-volume certificate.
The latter independently checks the target polygon, operator norm
cap and saturation index. An invalid guard or failed budget cannot
be rescued by a high moment score. Unsupported charts, malformed
stage indices and invalid input budgets raise errors. No ambient
equality or completeness over unsupplied candidates is inferred.

Use the diagonal in original axis order (4, 1, 16, 4). The proper
prefix ranks are one and three; the mean shares are 1/25 and 9/25,
and the variance shares are 1/289 and 33/289. The tied length-four
axes cannot be split. The first proposed large-stage replacement is
wrong on one admitted axis; the second differs only on the excluded
long axis.

```pycon
>>> from lattice_filtration_equations.concentration_guided_guards import worked_example, select_guard
>>> r, candidates = worked_example()
>>> report = select_guard(r, candidates, max_rank=3, norm_squared_bound=1)
>>> report.order, report.attempts
((1, 2, 0), ((1, 'ordered-kernel'), (2, 'accepted')))
>>> report.witness.verify()
True
>>> report.witness.injection.saturation_index
1
>>> baseline = select_guard(r, candidates, max_rank=3, norm_squared_bound=1, guided=False)
>>> baseline.winner, report.winner
(0, 2)

```

The example shows the tradeoff: input order finds a smaller valid
prefix in one attempt; guided order finds a larger one in two.
Attempt counts do not measure total arithmetic work. No speedup is
claimed. The comparison uses the same candidates and budgets, and
tests independently enumerate feasible candidates. The executable
example also checks a category rewrite on the selected stage only.

Run `python -m lattice_filtration_equations.concentration_guided_guards`.
The implementation reuses the existing exact filtration, ordered
kernel and injection APIs, with 128 candidates and a configurable
matrix-entry budget. It is not a new general optimizer or
concentration theorem.

**Python example source:** [`concentration_guided_guards.py`](../src/lattice_filtration_equations/concentration_guided_guards.py)
