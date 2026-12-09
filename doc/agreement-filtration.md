# CXLIII — Intrinsic canonical filtrations of agreement domains

[Previous: CXLII](saturated-agreement.md) · [Canonical lattice maps](transformation-calculus.md)

A complete saturated agreement kernel K has its own Euclidean metric.
Its canonical filtration need not be the intersection of K with the
ambient canonical filtration. This matters when using slope stages to
guide further exact symbolic restrictions.

## 1. Compute in the kernel chart

Let J be the certified integral inclusion of K into L from CXLII, and
let G be the ambient Gram. Apply the existing exact rational canonical
filtration solver to the induced Gram.

```math
G_K=J^T GJ.
```

If V is the full unimodular adapted basis in the K chart and V_r
denotes its first r columns at an actual stage, the ambient inclusion
of that stage is JV_r. Its Gram is

```math
V_r^T G_K V_r=(JV_r)^T G(JV_r).
```

Saturation is transitive: if a nonzero integer multiple of an ambient
vector belongs to the stage, that vector first belongs to K by
saturation of K in L, then belongs to the stage by saturation in K.
The stored stage certificate checks both typed isometric inclusions,
unimodularity, all cumulative determinants, quotient determinant
ratios and strictly increasing slopes. The solver supplies canonicality
in its supported cases; these metric checks alone would not prove
semistability for arbitrary proposed flags.

For the guarded composition with final matrices R and E, CXLII
certifies RJ=EJ. Consequently RJV_r=EJV_r. The program checks this
restriction directly as well as factorization through the full
restricted map. It materializes integral typed maps only after these
checks. It does not merge ambient symbolic equality classes.

```pycon
>>> from lattice_filtration_equations.composed_block_guards import worked_example
>>> from lattice_filtration_equations.saturated_agreement import saturated_agreement_domain
>>> from lattice_filtration_equations.agreement_filtration import agreement_filtration, compare_inherited
>>> f = agreement_filtration(saturated_agreement_domain(worked_example()))
>>> f.verify(), f.ranks
(True, (0, 1, 2))
>>> tuple(int(s.quotient_det_squared) for s in f.stages)
(2, 4)
>>> c = compare_inherited(f)
>>> tuple(s.intrinsic_index for s in c.stages)
(0, 1, 2, 2)

```

The ambient stages have ranks 0,2,3,4. Their intersections with K
have ranks 0,1,2,2. Here the two chains agree after repetitions are
removed, even though their quotient slopes differ.

## 2. Intersections in exact coordinates

Let U be a full unimodular ambient adapted basis (columns). Membership
in its rank-r prefix requires all coordinates after r in the U chart
to vanish. Thus the inherited intersection inside the K chart has
the exact detector

```math
D_r=(U^{-1}J)_{r+1:n,:}.
```

Use the CXLII integral kernel constructor on these rows. Its image under
J is precisely the intersection of the ambient stage with K. We retain
repeated intersections, including zero and the full K. A candidate
intrinsic stage matches an intersection exactly if their ranks agree
and its integral basis lies in the intersection. Both are saturated
in K, so rational span equality implies equality of the integral
sublattices. Rank equality by itself is insufficient.

## 3. A reversal of the slope order

Take ambient Gram diag(1,4,9), with the pulled-back detector
x+3y=0. This can be obtained from the ordered-kernel example using
an ordinary integral entry map with rows (0,0,1) and (1,3,0).
The two independent directions of K are

- u=(-3,1,0), of squared length 13;
- v=(0,0,1), of squared length 9.

They are orthogonal and form the entire integer kernel. Intersecting
the ambient flag with K selects u first (at ambient rank two).
The intrinsic flag selects v first, since 9 is strictly smaller
than 13. The inherited nonzero first stage is not canonical in K.

```pycon
>>> from lattice_filtration_equations.agreement_filtration import reversal_example
>>> f = agreement_filtration(reversal_example())
>>> f.verify(), f.ranks
(True, (0, 1, 2))
>>> tuple(int(s.quotient_det_squared) for s in f.stages)
(9, 13)
>>> c = compare_inherited(f)
>>> c.verify(), tuple(s.rank for s in c.stages)
(True, (0, 0, 1, 2))
>>> tuple(s.intrinsic_index for s in c.stages)
(0, 0, None, 2)

```

Both chains contain a rank-one stage, but the actual lines are
different. This is a geometric reason to recompute the canonical
filtration after restriction rather than inheriting the ambient
ordering. The intrinsic stages furnish ordered, certified candidate
domains for further transformations; no performance or global
optimization claim follows.

## 4. Verification and limitations

The solver supports orthogonal rational Grams in any positive rank
and arbitrary positive definite rational rank-two Grams, in the
supplied chart. The ambient comparison separately requires a
supported ambient chart. The zero kernel has just an implicit zero
stage; comparison is restricted to positive kernel rank. Unsupported
nonorthogonal higher-rank charts are rejected, not assigned a
heuristic canonical flag.

Tests compare actual ambient subspaces under a unimodular shear of
the kernel chart, exercise a tied block without artificial splitting,
check bounded integer membership in each inherited intersection,
and reject malformed witnesses. The runnable module checks genuine
restricted symbolic and category equations for each positive stage.

The Lean model [SaturatedAgreement.lean](../lean/SaturatedAgreement.lean)
adds intersection-chart coverage, transitivity of saturation with
supplied scaling and predicates, and the concrete integer length
inequality. It does not prove canonical flag discovery, the matrix
rank or metric bridges, or Python execution.

This is a local integration of the canonical degree and ordered-kernel
ideas from Anthropic Paper 1, not a new translation of an upstream
theorem. The next comparison is with the successive-minima filtration
of Paper 2, building on CIX rather than duplicating its length solver.

Run `python -m lattice_filtration_equations.agreement_filtration`.

**Python source:** [agreement_filtration.py](../src/lattice_filtration_equations/agreement_filtration.py)
