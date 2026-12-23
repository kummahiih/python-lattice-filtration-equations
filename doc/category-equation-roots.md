# CCIV — Category equations and their roots

[Collection paper (PDF)](../paper/category-equations/category-equations.pdf) · [LaTeX](../paper/category-equations/category-equations.tex) · [API example](../paper/category-equations/api_roots.py) · [Six published papers](../paper/README.md#zenodo-archives) · [Previous chapter](count-equations.md)

**Two different sieves can give the same probability at every named meeting place. Can their compatible assignments be exactly the roots of one category equation?**

At cutoff 12, write down the children whose prime parent is 3 instead of 2. At cutoff 18, try the same trick. In both experiments we require exactly one change from the least-prime rule. The first equation works. The second cannot work in these coordinates.

The [ordered sieve paper](https://certxiv.org/abs/certxiv:2612.00128v3) supplies the graph family and stationary probabilities. The root construction comes from the API examples [CXCVIII](discard-roots.md), [CXCIX](filter-arrows.md), [CC](filtration-words.md) and [CCI–CCIII](count-equations.md). We apply it here to a different inverse problem. Keep the labels visible, fix the finite cutoff and allow one active prime parent per composite as in Appendix B of the paper.

## The first two roots

Keep the hub 1. Children 6 and 12 are the only composites at cutoff 12 with two eligible prime divisors at most $\sqrt{12}$. Switch exactly one from 2 to 3. Either way the degrees of 1, 2 and 3 are 11, 5 and 3. For two independent stationary walkers conditioned on agreement, the hub has probability $121/182$.

Use flat selections, one connector, ordinary constants without identity ports, and the empty ordinary term $Z=C()$. Each subtraction in the raw product checks only one direction. The [exact two-root test](discard-roots.md#how-to-get-exactly-two-roots) uses both.

```math
\Delta(X,A)=(X-A)+(A-X),\qquad
Z*(\Delta(X,A)*\Delta(X,B))*Z=Z.
```

```pycon
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.discard_roots import two_roots, compile_roots, ForcedRoot, meet, seal
>>> from lattice_filtration_equations.semantics import context_equal
>>> f = Frame((6, 12))
>>> C, Z = f.C, f.C()
>>> A, B = C(6), C(12)
>>> def test(x):
...     return two_roots(f, x, A, B)
>>> [context_equal(test(x), Z) for x in (Z, A, B, A+B)]
[False, True, True, False]
>>> [sorted(f.state(test(x)).edges) for x in (Z, A, B, A+B)]
[[(6, 12)], [], [], [(12, 6)]]
>>> context_equal((A-A)*(A-B), Z)
False

```

The last product has no arrows, but one port is open. The ordinary empty terms at the two ends of the exact test close the ports. A surviving arrow gives two witnesses against the proposed solution.

## Why the third child matters

At 18 there is one more choice, child 18. Any one of the three switches gives degrees 17, 8 and 4 at the first three labels and conditional hub mass $289/414$. Voting over the three choices removes every tick. That changes the mass to $289/424$.

```pycon
>>> g = Frame((6, 12, 18))
>>> try:
...     compile_roots(g, [(6,), (12,), (18,)])
... except ForcedRoot as error:
...     print(sorted(error.forced))
[]

```

The obstruction is mathematical. An arrow of an ordinary term can inspect only its two endpoint bits. The majority of three accepted selections agrees on each pair of bits with at least one of the inputs. Thus the majority must also be accepted. A different equation on the same flat bits cannot remove the fourth answer.

## Encode changes instead

Use two step labels. Interpret no steps as choosing 6, the first step as choosing 12 and both steps as choosing 18. The arrow from the first to the second makes the first a prerequisite.

```pycon
>>> h = Frame((1, 2))
>>> C, Z = h.C, h.C()
>>> H = seal(h, C(1)*C(2))
>>> def cut(x):
...     return meet((C(1, 2)-x)*x, H)
>>> [context_equal(cut(x), Z) for x in (Z, C(1), C(2), C(1, 2))]
[True, True, False, True]
>>> sorted(h.state(cut(C(2))).edges)
[(1, 2)]

```

This is the [step construction of CCIII](count-equations.md#a-word-that-always-works). Here the decoder holds a list of compatible choices. For **all** assignments before fixing a meeting law, give each composite its own path through the list of eligible primes. No list of full assignments is needed. At cutoff 30, seven binary choices and one three-way choice produce nine bits. The single prerequisite arrow leaves 384 roots among 512 selections.

## A test for any feasible labelled law

For known $k\ge2$ and exact conditional probabilities, the degree at $v$ is $(N-1)(u_v/u_1)^{1/k}$. Keep one direct label for every eligible incidence $(p,m)$, where $p$ is a prime divisor of composite $m$ and $p^2\le N$. Relative to one compatible assignment, orient chosen incidences from prime to child and the others from child to prime.

**An ordinary equation exists exactly when distinct simple directed cycles share no edge.** A change that preserves all degrees is a union of directed cycles. Two overlapping cycles and the unchanged assignment vote for just their intersection, which fails a degree constraint. For disjoint cycles an equation can force every cycle to change all together and all other bits to stay fixed.

To build it, let $Y$ be the symmetric difference from the base, $F$ the union of the changeable labels and $H$ a closed cycle of prerequisites on the incidence labels of each switch, summed over switches. Write $U$ for the flat full frame. Solve

```math
P=(U-Y)*Y,\qquad P-(P-H)+Z*((Y-F)*(Y-F))*Z=Z .
```

[The API implementation](../paper/category-equations/api_roots.py) constructs this term directly and checks it on every selection at 12. The [independent replay](../paper/category-equations/root_replay.py) compares the test with all feasible labelled margins for eligibility graphs through three parents and four children. The [Lean model](../lean/LatticeFiltration/SelectionFibers.lean) treats the intersection obstruction.

## Which lattice is measured?

The stationary lattice records the same diagonal of degree powers for every root. The **difference lattice** uses one coordinate for each eligible incidence and is generated by differences between assignment vectors. Disjoint switches are orthogonal. Their squared lengths count changed incidences.

The paper proves that in the prime family with a direct equation, the only possible switch lengths are 4 and 6. The first example with both occurs at 169. Its four roots give a difference lattice with Gram $\mathrm{diag}(4,6)$. The proof uses the children $pq$ for distinct active primes to constrain which switches can coexist.

## From a root set to a checksum

Keep the tag outside the variable and let the raw input be the proposed
record. Fixing a tag selects a root set. Every pair of records that the
reader could confuse must fall in different root sets. The same
majority test used above now bounds the size of each set. In a
majority-closed class, each group of varying coordinates tied by
constant pairwise XOR occurs as the exact difference of two roots.
Thus every such group must survive every allowed erasure. In the
opposite direction the cycle equation of [CCV](component-roots.md)
realizes independent changes of disjoint surviving groups.

For example, the switches at 169 have squared lengths 4 and 6.
Write their activation bits as $x,y$. Keeping $x$ XOR $y$ as one
trusted bit leaves two roots per tag. They differ on both switches,
so each tag has a rank-one difference lattice with Gram $(10)$.
One corrupted switch is detectable. This example measures damage
on switch indices. For physical bit records [CCVII](circular-checksums.md)
proves the storage bound and characterizes equality, and
[CCVIII](alternative-faults.md) treats ambiguous fault types.
See the [comparison with median graphs and coding](../neighbors.md#majority-closure-and-exact-checking).

## Where the other five papers enter

| Paper | Root question in the collection |
| --- | --- |
| [Word lattices](../paper/README.md#online-lattice-geometry-of-words) | Adjacent pairs and scattered pairs give the same cut roots. Can the outgoing Gram recover those roots? |
| [Arithmetic control](../paper/README.md#arithmetic-control-of-canonical-filtrations-in-lattice-agreement-domains) | Append the same letter to two words with the same Gram. Does the cost of opening an intermediate stage remain equal? |
| [Moving boundaries](../paper/sieve-mean-square/README.md) | How can the two probability roots at arrival 3 become two direct roots on count labels after rounding? |
| [Dyadic jumps](../paper/root-tower/README.md) | Which stage data survive when the canonical flag is encoded by a word? |
| [Quantum recovery](../paper/quantum-sieve/README.md) | Three translated valid codes vote for a singleton support. What does that rule out on direct site bits? |

[CCIX](quantum-supports.md) pursues the quantum row further. The
three-translation example shows an obstruction on physical sites.
Even [fixing the error Gram and one word](quantum-supports.md#a-fixed-error-gram-can-still-force-a-false-root)
can leave three rows with an infeasible vote. CCIX classifies the feasible supports at the middle
minimum and counts the equations needed when one word's support
is fixed. It also constructs a single equation in expanded coordinates
and proves a dimension lower bound for affine decoding.

The proofs and the limitations of each comparison are in the [collection paper](../paper/category-equations/category-equations.pdf). The publication list remains the six original papers.

```bash
python -m doctest doc/category-equation-roots.md
python paper/category-equations/api_roots.py
python -I -S -B paper/category-equations/root_replay.py
python -I -S -B paper/category-equations/replay.py
python -m unittest discover -s tests -p test_category_collection.py -v
```

[Next chapter · CCV](component-roots.md) constructs the switches or a majority witness in linear time from the eligible incidences.
