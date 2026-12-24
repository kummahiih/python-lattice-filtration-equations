# Local-to-Global Obstructions in Tensor Filtrations and Digital Filter Cascades

Literature survey · 24 December 2026 · [Survey BibTeX](local-to-global.bib) · [Research neighbors](../neighbors.md)

The [published paper](https://certxiv.org/abs/certxiv:2612.00183v1) covers the tensor and cascade examples. The multiple-input problem below extends the survey beyond the paper. See the [article BibTeX](https://certxiv.org/cite/certxiv:2612.00183v1.bib) and [Lean verification guide](../paper/README.md#local-to-global-obstructions-in-tensor-filtrations-and-digital-filter-cascades).

A choice that works on one part of a problem may have to change on
another part. The three examples below differ in what one is allowed
to change. This distinction matters when citing a local-to-global result.

| Problem | Local choice | What must work globally? | Witness of failure |
| --- | --- | --- | --- |
| [Marked diagonal tensors](tensor-subgrids.md) | Choose factor lengths again after deleting a row or column | One pair of metrics for the entire order | Four balanced comparisons on a 4×4 grid |
| [Labelled cascades](arithmetic-rewrites.md) | Choose an adjacent-swap route separately at each prime | One route through integer states with the clock stopped | The two first moves introduce denominators 3 and 2 |
| [Multiple inputs](block-inverse.md#42-a-two-port-obstruction-invisible-to-scalar-annihilators) | Fit a rational filter separately through each finite horizon | One finite rational system for every horizon | A series with factorial gaps after reduction modulo two |

The third example concerns accepted input records. The cascade example
concerns the internal state of an initialized implementation. A filter
can pass a public output test while a hidden state is fractional.

## Tensor orders and their certificates

**From products to sums.** For marked orthogonal axes with squared lengths
$a_i$ and $b_j$, the order of the products $a_i b_j$ is the order of
$\log a_i + \log b_j$. Thus [CCX](tensor-filters.md) asks a finite
additive measurement question when it asks for a whole flag. With strict
comparisons, the same object is an additive rectangular standard Young
tableau. With ties, several cells enter at one stage. Recovering the
order from unspecified metrics differs from [grouping known slopes](tensor-grades.md).

[Scott (1964)](https://doi.org/10.1016/0022-2496%2864%2990002-1)
places finite measurement problems in the theory of linear inequalities.
For the present problem a balanced list uses each factor label equally
often on both sides. Adding the corresponding score inequalities leaves
no room for even one strict step. [Araujo et al., Proposition 2.1](https://arxiv.org/pdf/2302.09194#page=4)
give a strict obstruction using disjoint sets of cells.
[CCXII](tensor-cancellation.md#why-the-rule-is-sufficient-on-every-finite-grid)
allows repeated comparisons, shared cells and ties. Its converse for
lists does not settle the disjoint-set converse posed in that preprint.

**What does a short certificate count?** [Slinko, §3 and Theorem 1](https://oeis.org/A217090/a217090.pdf#page=6)
distinguishes the number of distinct ordered pairs from the length of
the expanded list. He attributes the bound $1+\sum_i(n_i-1)$ on the
former to [Fishburn (1997), pp. 157–167](https://link.springer.com/book/10.1007/978-3-642-60663-2).
[CCXII](tensor-cancellation.md#a-finite-bound-in-terms-of-factor-sizes)
also tracks a bound on the number of copies of each pair. The number
of rows or columns a certificate touches is a third quantity.

| Shape | Worst-case number of distinct pairs for weak orders | Source |
| --- | ---: | --- |
| 3×4 and 4×4 | 4 | [Fishburn (2001)](https://doi.org/10.1006/jmps.1999.1285) |
| 3×5 | 4 | [Ng (2016)](https://doi.org/10.1016/j.jmp.2016.04.002) |
| 3×6 | 6 | [Li and Ng (2016), p. 397](https://publi.math.unideb.hu/paper/2112/download/10_5486_PMD_2016_7547.pdf#page=9) |
| 4×5 | 6 | [Ng (2018)](https://doi.org/10.1016/j.jmp.2017.10.003) |

The two shapes requiring six pairs are incomparable under rectangular
restriction. Ng (2018) also supplies detection families. The 276
equations in CCXII describe the particular family checked here.
No minimality of that number follows from the width bound.

**Why use 4×4?** The four arrows of [CCXI](tensor-subgrids.md#four-comparisons-settle-both-examples)
use every row and column once on each side. All eight single deletions
have explicit solutions. Compare [Fishburn (1996)](https://doi.org/10.1006/jmps.1996.0004),
who gives nonrepresentable orders on subsets of an $n$-element set for
every $n\ge5$ that admit probability representations after any one
element is removed. In indicator coordinates his deletion fixes a binary
coordinate at zero. Here a deletion removes one level of one of two axes.

### Reading the published counts

[Mallows and Vanderbei, §§3.1–3.2](https://cs.uwaterloo.ca/journals/JIS/VOL18/Vanderbei/vand3.pdf#page=5)
discuss forbidden patterns for strict outer sums. On 4×4, CCXI counts
932 strict failures after every 3×3 test passes. Requiring all 3×4 and
4×3 tests as well leaves 216 failures. The smaller number answers the
literal deletion question.

| Strict additive orders | [Ullrich and Wilson, Table 1, p. 626](https://three-mode.leidenuniv.nl/pdf/u/ullrichwilson1993jmp.pdf#page=3) | [Castillo and Labbé, p. 809](https://ems.press/content/serial-article-files/51425#page=23) | Repository |
| --- | ---: | ---: | ---: |
| 4×4 | 6,660 | 6,660 | [6,660](tensor-subgrids.md#how-often-does-the-local-test-fail) |
| 4×5 | 152,934 | 152,933 | [152,933](tensor-cancellation.md#why-the-strict-census-covers-ties) |

The earlier table lists the transposed shape 5×4. Transposition
preserves additivity. The two sources differ by one and the reason is
unresolved. For 4×5, cite the later table alongside the independent
census. The census partitions 1,662,804 strict candidates by first
failure or an integer realization. Subtracting 1,459,657, 50,186 and
28 gives 152,933.

[Manivel, §2.3 and Example 3](https://www.mat.univie.ac.at/~slc/wpapers/s75manivel.pdf#page=11)
also reports 6,660 for 4×4. His 457 maximal relaxations satisfy an
additional condition. CCXI counts all realizable weak orders with
strictly ordered levels in each factor, including the strict cases,
giving 72,179.

## Two questions about permutation paths

[Black and Sanyal, Theorem 5 and §8](https://arxiv.org/pdf/2207.12221#page=4)
give a geometric interpretation of strict tableaux. Choose a subset
of $k$ out of $n$ coordinates and maximize their sum on the permutahedron.
A monotone path corresponds to two permutations and a rectangular
tableau of shape $k\times(n-k)$. Coherence of the path is equivalent
to additive realizability of the tableau. For $n=8$ and $k=4$ the
strict CCXI obstruction therefore gives a noncoherent path.

In [DSP IV](arithmetic-rewrites.md#3-existence-and-certificates) the vertices
are permutations of labelled filter sections. An adjacent swap changes
the coordinates of a specified state. Every visited order must accept
that state. There is no prescribed monotone objective. Even a feasible
route may need extra swaps. Tableau coherence and integer-state
reachability impose different constraints on permutations.

### What changes when a cascade is reordered?

[Liu and Peled (1975), p. 464](https://doi.org/10.1109/TASSP.1975.1162714)
optimize section order and pole-zero pairing for fixed-point roundoff.
[Maheshwari and Sapatnekar (1999), §1](https://doi.org/10.1016/S0167-9260%2899%2900010-3)
require equivalent initial states when retiming digital logic.
[DSP II](filter-equations.md#32-the-state-map-is-forced) instead computes
the exact rational state change for an exchange. DSP IV tests its
integrality along a specified sequence of exchanges. The arithmetic
model includes neither rounding nor clock ticks during the sequence.

[Baez and Erbele, §§3–4](https://math.ucr.edu/home/baez/control.pdf)
give a calculus of linear maps and relations over a field. Here
[category equations](https://github.com/kummahiih/python-category-equations/tree/77fe468c8b05159eb74de25540d649afc9f26395)
encode comparison graphs and circuit connections. A gate table supplies
the numerical interpretation. Equality of connections alone cannot
certify that an initialized state stays integral.

## When a sum of routes succeeds

Write $E$ for the states integral at both endpoints and $L_q$ for
those integral along route $q$. Assume a finite graph with fixed
rational charts, distinct endpoints and at least one route.
[DSP IV, §4](arithmetic-rewrites.md#4-one-prime-is-always-enough-to-connect-locally)
sorts the pole odds by valuation. This constructs a route for the
whole endpoint lattice at each prime. The route can depend on the
prime. The rest of the argument uses [exactness of localization](https://stacks.math.columbia.edu/tag/00CS)
and [detection of zero modules](https://stacks.math.columbia.edu/tag/00HN)
on the quotient of $E$ by the sum of the route domains.

[DSP V, §2](additive-rewrites.md#2-three-exact-tests) separates the tests
for more general graphs. At a fixed prime, one route spanning the
reduction of $E$ is stronger than all route images spanning it together.
In the two-branch example the first route requires an even first
coordinate and the second an even second coordinate. Both have index
two. Neither carries $(1,1)$, yet $(0,1)$ and $(1,0)$ can travel
separately. [Nakayama's lemma](https://stacks.math.columbia.edu/tag/07RC)
explains the spanning test. [Projectivity](https://stacks.math.columbia.edu/tag/05CD)
of the free abelian sum gives a single integer-linear splitting by
lifting a basis.

**A path value can be unattained.** Give an edge the intersection of its
two vertex lattices. In the subgroup lattice the meet along a path is
then $L_q$ and the join over paths is their sum.
[Ghrist, Gould and Lopez, §2, Examples 2–3](https://arxiv.org/pdf/2410.00315#page=4)
show both the role of distributivity in path–cut duality and a join
attained by no individual path. The path expression makes sense here
even when the subgroup lattice fails distributivity. Their general
distributive path–cut equality cannot be assumed in this setting.

**The point of recombination matters.** Add a final test $K$ requiring
equal parities. Applying it on each branch leaves both coordinates
even. Recombining first allows $(1,1)$ through. This is the distinction
between merging before a transfer and merging the results of separate
paths in [Kam and Ullman, §4, Theorem 4 and Figure 2](https://janvitek.org/events/NEU/7580/papers/more-papers/1977-acta-kam-monotone.pdf#page=7).
Reverse their order so that meet means subgroup sum and take the
transfer to be intersection with $K$. [Esparza, Kiefer and Luttenberger,
§8, Proposition 8.4](https://archive.model.in.tum.de/um/bibdb/esparza/JACM-EKL.pdf#page=39)
give the related bound for iteration with subdistributive operations.

The extra step in [DSP V, §§3–4](additive-rewrites.md#4-saturation-with-nested-recombination)
is operational. A derivation specifies how to split the state, move the
parts and add them again. It realizes the enlarged domain for the
specified operations. A split that remains compatible with every
clock tick needs the [additional identities in §3.2](additive-rewrites.md#32-the-clock-obstruction).

## From finite records to one rational filter

[Tether, §§IV–V](https://people.duke.edu/~hpgavin/SystemID/References/Tether-IEEE-TAC-1970.pdf#page=3)
fixes a finite sequence of numerical Markov parameters. [DSP III, §7](stream-equations.md#7-a-single-register-at-every-finite-window-can-still-fail)
fixes which integer words produce integral readings. The transfer
coefficients can change with the horizon. A one-register fit at each
length therefore need not yield one rational filter for all lengths.

[Menken and Aşan, Examples 1 and 2](https://www.ejpam.com/ejpam/article/download/1854/297#page=2)
give the two factorial series used in different ways here. DSP III
uses truncations of the 2-adic example with the initial term removed.
[DSP V, §4.2](block-inverse.md#42-a-two-port-obstruction-invisible-to-scalar-annihilators)
uses the second series in the inverse variable. The obstruction uses
[Hou, López-Permouth and Parra-Avila, §2](https://doi.org/10.1016/j.jpaa.2008.11.011).
Over a finite field, a rational series regular at zero has eventually
periodic coefficients. Infinitely many ones separated by unbounded
gaps violate that condition. DSP V explains why a purported uniform
realization would force precisely this rationality.

**What permits a finite test?** [Willems, Definition II.4 and Proposition II.6](https://homes.esat.kuleuven.be/~sistawww/smc/jwillems/Articles/JournalArticles/1991.4.pdf#page=4)
asks when windows of a fixed length characterize membership of an
entire trajectory. [Kuijper, Pinto and Polderman, Theorem 3.1](https://mathweb.ucsd.edu/~helton/MTNSHISTORY/CONTENTS/2006KYOTO/CONFERENCEWEBSITE/papers/0466.pdf#page=4)
derive polynomial matrix factorization from inclusion of one-sided
kernel behaviors over a prime-power residue ring. A finite record
in DSP V can pass without an accepted continuation. With $m$ inputs,
lag at most $h$ and a common tap denominator whose largest prime
exponent is $e$, [§4.3](block-inverse.md#43-how-many-ticks-under-a-finite-impulse-response-promise)
determines the whole acceptance family from length $1+emh$.
The stated sharpness concerns stabilization of the first input image.

**Why polynomial witnesses exist.** [Rond (2006), Theorem 3.1](https://arxiv.org/pdf/math/0502045#page=5)
and [Rond (2018), Theorem 3.32](https://journalofsingularities.com/volume17/rond.pdf#page=44)
give a linear approximation result over Noetherian rings.
For a *given* rational transfer matrix, use the polynomial relation
of [DSP V, §3.1](block-inverse.md#31-necessity-and-a-terminating-algorithm)
over the integers with ideal generated by the delay variable. A
sufficiently long solution modulo a power of that variable lifts to
an exact polynomial solution with the same constant term. The chapter
also computes when to stop and proves the converse construction from
acceptance data.

## Citation guide for the paper

The keys below refer to [local-to-global.bib](local-to-global.bib).
Pair each result with the chapter that supplies its particular witness
or algorithm.

| Statement being supported | BibTeX keys |
| --- | --- |
| Finite linear inequalities and the width bound | `Scott1964`, `Fishburn1997`, `Slinko2009` |
| Deletion precedent and worst-case cancellation widths | `Fishburn1996`, `Fishburn2001`, `Ng2016`, `LiNg2016`, `Ng2018` |
| Outer sums, strict obstructions and permutation paths | `MallowsVanderbei2015`, `AraujoEtAl2023`, `BlackSanyal2024` |
| Published counts and the meaning of ties | `UllrichWilson1993`, `CastilloLabbe2025`, `Manivel2016` |
| Engineering context and signal diagrams | `LiuPeled1975`, `MaheshwariSapatnekar1999`, `BaezErbele2015` |
| Path joins, localization and splitting | `GhristGouldLopez2024`, `StacksLocal` |
| Merging before or after a transfer | `KamUllman1977`, `EsparzaEtAl2010` |
| Numerical partial realizations and trajectory tests | `Tether1970`, `Willems1991`, `KuijperEtAl2006` |
| Factorial series and eventual periodicity | `MenkenAsan2013`, `HouEtAl2009` |
| Lifting a polynomial relation | `Rond2006`, `Rond2018` |

## Scope of the comparison

This selective survey covers additive measurement, tableau realizability,
cascade implementation, data flow and rational realization. Numbering
follows the linked versions. The comparison uses the printed count
tables and, for the weak-order widths, also the authors' published
abstracts. The chapter links identify the repository's calculations,
algorithms and proof scope. Priority for the combined results remains open.
