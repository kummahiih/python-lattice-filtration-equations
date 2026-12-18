# Proof coverage for the divisibility walk

The main machine-checked statement is **Theorem 1A** on page 2.
It bounds the discrepancy for every subset of labels at every cutoff
of at least two. The proof starts with the adjacency indicator of the
graph. Neither the degree formula nor a divisor estimate is an input.

## What the two measures mean

- The true count at a label is the number of ordered pairs of outgoing
  arcs. The same arc may be drawn twice.
- The model count adds the integer part of the squared ratio of cutoff
  to label to the squared divisor count. The floor is taken after squaring.
- Theorem 1A compares the two separately normalized counts. Its Lean
  statement clears the two denominators. The lemma `totals` proves
  their positivity. Dividing by their product is a written interpretation.
- `S N` sums over positive indices through `N`. The parameter `k` of
  `finite_sieve` is the dyadic exponent called `h` in the paper.
  The event `I` is any Boolean predicate on natural numbers. Only its
  values on the labels enter the sums.

## Declarations

In [DivisibilityFinite.lean](../../lean/LatticeFiltration/DivisibilityFinite.lean)
prefix the names below with `DivisibilityWalk.Finite.`.

| Passage | Declaration | Scope |
| --- | --- | --- |
| Section 1, degree | `degree_formula` | Sum an actual row of the connection matrix. |
| Sections 1 and 2A | `pairs_square` | Count ordered arc pairs at each valid label. |
| Theorem 1A, first bound | `pointwise`, `two_components` | Include the exceptional label 1 and bound the absolute errors before summing. |
| Theorem 1A, dyadic bound | `mass_bound`, `triple_bound`, `finite_l1` | Use dyadic blocks and discrete summation by parts. |
| Theorem 1A, events | `event_bound`, `finite_sieve`, `totals` | Bound the cross-multiplied discrepancy and show positive totals for every cutoff at least two. |
| Proposition 7, weighted sum | `rank_mass` | Count the selected labels in each degree block for any positive number of walkers, expressed as `k+1`. Empty blocks add zero. |

In [DivisibilityWalk.lean](../../lean/LatticeFiltration/DivisibilityWalk.lean)
prefix names with `DivisibilityWalk.`.

| Passage | Declaration | Scope |
| --- | --- | --- |
| Proposition 7 | `inclusion`, `meet`, `stars` | Principal support sets, least common multiple and oriented stars. |
| Theorems 1B and 3 | `square_split`, `covariance`, `local_excess` | Polynomial identities and sign after clearing denominators. The expansion assumes its displayed degree relation. |
| Theorems 5 and 6 | `even_gap`, `odd_gap`, `degree_contrast`, `profile_contrast`, `remainder_injective` | Parity, cancellation of the common center and injectivity in the remainder. The latter is an integer identity for the scaled comparison. |

The notation `tau N i` counts divisors up to the cutoff. For a label
between one and the cutoff every positive divisor lies in that range.
`rankStep` counts the coordinates appearing at one degree. The
identification with intersection ranks uses the coordinate basis in
Section 7.

## Replay from the repository root

Use the version in [lean-toolchain](../../lean-toolchain). Both modules
import only Lean's standard library. The repository build imports them
through [LatticeFiltration.lean](../../lean/LatticeFiltration.lean).

```bash
lake build
lake env leanchecker -v LatticeFiltration.DivisibilityFinite LatticeFiltration.DivisibilityWalk
python -I -S -B verify_divisibility_walk.py
```

The local kernel replay passed for the two named modules with Lean 4.34.0.
The main declarations use only standard Lean axioms. To inspect them
directly, load the corresponding imports and run the following commands
in a scratch Lean file.

```lean
import LatticeFiltration.DivisibilityFinite
import LatticeFiltration.DivisibilityWalk

#print axioms DivisibilityWalk.Finite.finite_l1
#print axioms DivisibilityWalk.Finite.finite_sieve
#print axioms DivisibilityWalk.Finite.totals
#print axioms DivisibilityWalk.Finite.rank_mass
#print axioms DivisibilityWalk.remainder_injective
```

## Written arguments and finite checks

The stationary interpretation, passage to infinite series, analytic
estimates in Theorem 1B through Theorem 6, and the geometric part of
Proposition 7 are written proofs. In particular no asymptotic constant
or eventual sign is claimed as a Lean theorem. The numerical verifier
checks the tables, the worst event at a million labels and small finite
instances. Its execution provides computational evidence. The library
and formalization run independently.

The draft is a candidate for a formal replay of Theorem 1A. Only an
actual journal replay can confer a certXiv tier.
