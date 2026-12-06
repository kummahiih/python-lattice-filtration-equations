# A02–A03 paired rewrite: the nonzero-image estimate

Purpose: preregister a same-premise cross-proof lemma that both
languages are allowed to use. This is a draft chunk, not a lane,
and has no measured length. Check A05 threshold statements against
the source before replacing any existing argument.

## Common statement and dependencies

Let f: M → N be a nonzero O-linear map of Hermitian lattices.
Write λ(f) for the weighted mean of its placewise log operator
norms. Then μ_min(M) ≤ μ_max(N) + λ(f). Retain as a stronger
witness the actual chain with Q=M/ker(f) in its quotient metric,
J=im(f) in the restricted metric, and S=sat_N(J) in that same
metric: μ_min(M) ≤ μ(Q) ≤ μ(J)+λ(f) ≤ μ(S)+λ(f)
≤ μ_max(N)+λ(f). This uses A02 Images and Index, the extrema
definitions in A01, and the saturation/kernel facts. Both conventions
can charge it once and cite it in subsequent deductions. Preserve
each intermediate claim if a later boundary test needs equality.

## Conventional cleaned draft

The kernel is saturated because the target is torsion-free; the
nonzero quotient Q therefore has a slope at least μ_min(M).
Images gives μ(Q) ≤ μ(J)+λ(f), with Q of the same positive rank
as J. The index from J to S gives μ(J) ≤ μ(S), and S is one
of the saturated sublattices defining μ_max(N). Concatenation gives
the stated estimate. In 10.6, μ_min(M)≥t and λ(f)≤c would imply
t ≤ μ_max(N)+c < t if f were nonzero. Equality of the weak target
cutoffs can permit a nonzero map; the strict comparison is
essential. For A05 retain the stronger witness on the induced
map to the threshold quotient, not an untyped transfer of norms.

## Category-equation candidate for fair review

Use the context-checked shortcut construction from XXXVIII
on the admitted typed factorization M → Q → J → S → N.
Its category equation generates admissible composites; each
typed path carries a map with specified source/target metrics.
The nonzero-image premise, quotient rank, saturation, logarithmic
norm shift and slope inequalities remain independent of the graph.
The lemma's arithmetic chain is shared unchanged with the
conventional lane. If the graph is only a longer way to name the
chain once, omit it from the hybrid. Test whether a reusable
factor-and-project identity gives a real deduction across A03,
A04 and A05 without silently importing associativity or losing
path interfaces. Any evaluator and reusable graph law required
for such a shortcut must be charged in the primary code.


## Strengthening that both presentations may reuse

For a nonzero map, write $r=\mathrm{rk} J\gt 0$ and let
$\iota=\ln[S:J]/(Nr)\ge0$ be the saturation loss. The index
identity is $\mu(J)=\mu(S)-\iota$, so the same chain gives

$$
\mu_{\min}(M)+\iota\le\mu_{\max}(N)+\lambda(f).
$$

This stronger estimate explains why a nonzero map at the weak
cutoff forces $\iota=0$. Do not substitute equality of a graph
edge for this metric statement. The example in
[XXXVIII](slope-vanishing-translation.md) has nonzero index
loss for the multiplier two, and unchanged support does not
make the boundary tight. A separate control there changes the
claimed norm cap instead of the actual map.

The original lane should keep the 10.6 argument in its printed
order and cite the pinned span, not silently use the new lemma.
The cleaned conventional lane can factor out this estimate.
For the category lane there is a legitimate shortcut computation
on frozen typed paths, but no new numerical inequality in this
block. The initial hybrid therefore uses the conventional
arithmetic here. Any later change to that choice should come
from demonstrated cross-proof reuse, not a preliminary score.

The local theorem `SlopeProof.minimum_image_budget` composes
the existing Images–Index ledger with the two extreme-slope
bounds in a common integer scale. This is a reusable conditional
step, not a proof of the metric bounds or of 10.6 in full.
