# Paper companion — A divisibility network in two representations

[Manuscript and replay guide](../paper/divisibility-walk/README.md) ·
[Worked implementation](../src/lattice_filtration_equations/divisibility_walk.py) ·
[Independent tests](../tests/test_divisibility_walk.py)

The [minimization study](divisibility-minimum.md) reduces the twelve-label
network to ten connections and preserves both exposed boundaries.

Join two different labels whenever one divides the other. Consider the
ordinary uniform-neighbor walk in equilibrium. Retain a snapshot of two
independent walkers only if they have the same label. How much does an
even common label tell us about divisibility by three?

## Building the network

Here are two ways to build exactly the same set of oriented arcs.

1. For each label, make a category term for the star to all its larger
   multiples. Add its reverse and take the union of the stars. For
   example, the outward star of 3 at cutoff 12 is
   `C(3) * (C(6) + C(9) + C(12))`. The callback records each arc once.
2. In the free integer lattice on the labels, let the coordinate
   sublattice for each integer be spanned by the multiples of that
   integer. Connect two labels in both directions when one sublattice
   is strictly contained in the other. Use every strict inclusion,
   including those that factor through another label.

The second construction works because the multiples of 6 belong to the
multiples of 3. Conversely 6 is itself a witness. In general the filters
reverse the divisibility order. Each is a direct summand, and intersecting
two keeps the multiples of the least common multiple. Above the cutoff
this gives the zero sublattice.

```pycon
>>> from lattice_filtration_equations.divisibility_walk import network, support
>>> w = network(12)
>>> len(w.arcs), (3, 12) in w.arcs, (12, 3) in w.arcs
(46, True, True)
>>> sorted(support(12, 2) & support(12, 3))
[6, 12]
>>> w.projector(2).then(w.projector(3)) == w.projector(6)
True
>>> w.projector(2).then(w.projector(4)) == w.projector(4)
True

```

The first comparison is about edges. The last two compare exact
compositions of integral endomorphisms on the same metric lattice.
The star product constructs connections. It does not multiply transition
matrices.

## Turning coincidences into a canonical filtration

Choose an outgoing arc uniformly from all arcs. Its tail has probability
proportional to degree. A label with four neighbors contributes sixteen
ordered arc pairs with that same tail. In the free lattice on ordered arc
pairs take the sum of those sixteen unit vectors. Its squared length is
sixteen. Different tails have disjoint support, so the Gram matrix is
diagonal with squared degrees on the diagonal.

The canonical filtration introduces coordinates in increasing degree
order and groups equal degrees. Its sublattices form a chain. In
contrast, the sublattices of multiples of 2 and of 3 are incomparable.

```pycon
>>> w.blocks()
((1, (7, 11)), (2, (5, 9)), (3, (8, 10)), (4, (3, 4, 6)), (5, (12,)), (6, (2,)), (11, (1,)))
>>> w.ranks(2)
(0, 0, 0, 2, 4, 5, 6, 6)
>>> sum(d*d for d in w.degrees)
258
>>> w.mass(2), w.mass(3), w.mass(6)
(Fraction(37, 86), Fraction(61, 258), Fraction(41, 258))
>>> w.covariance(2, 3)
Fraction(423, 7396)
>>> network(3).covariance(2, 3)
Fraction(-1, 36)

```

In each block multiply the increase in intersection rank by the squared
degree. For the even labels this gives 18 + 32 + 25 + 36 = 111. Dividing
by 258 gives the first probability. At cutoff three there is no multiple
of six. The negative covariance there shows why the positive result in
the paper requires sufficiently large cutoffs.

## What the chain forgets

The block of degree two contains both 5 and 9. A filter may select just
one of them. A union of entire blocks cannot do that. Raising the number
of walkers also leaves the coordinate flag fixed while changing its metric
and the probabilities.

```pycon
>>> v = network(12, walkers=3)
>>> w.blocks() == v.blocks(), w.mass(2) == v.mass(2)
(True, False)
>>> w.ranks(5)[2] - w.ranks(5)[1]
1

```

The [finite Lean proof](../lean/LatticeFiltration/DivisibilityFinite.lean)
starts with adjacency, proves the event bound in Theorem 1A and checks
the weighted sum by degree blocks. The [claim map](../paper/divisibility-walk/CLAIM_MAP.md)
lists the scope of each declaration. The [other Lean lemmas](../lean/LatticeFiltration/DivisibilityWalk.lean)
include the filter identities and arithmetic used in the covariance
and parity arguments. The analytic proofs are in the manuscript.
The dense worked example accepts 2 to 32 labels. The standalone
[replay](../verify_divisibility_walk.py) uses a divisor sieve for
the six numerical rows through one million labels.

```bash
python -m lattice_filtration_equations.divisibility_walk
python -m doctest doc/divisibility-walk.md
python -B verify_divisibility_walk.py
```
