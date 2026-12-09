# Paper literature audit — prescribed canonical lattice flags

Working paper: [Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains](arithmetic-flag-control-outline.md).

This is a targeted prior-work comparison and manuscript preparation
note, not a systematic review or an assertion of priority. It
distinguishes source statements actually inspected, deductions from
them, and questions still requiring verification. The separate Lean
workstream is not part of this paper-only increment.

## 1. The exact problem under consideration

Fix a Euclidean lattice L with its metric and a rational flag of
subspaces V_i, with successive ranks r_i and cumulative ranks s_i.
Write A_i = L intersect V_i. For a finite-index M inside L, the
target is that the intersections M intersect V_i, and no additional
stages, form the canonical filtration of M. Minimize [L:M] and
count the actual distinct sublattices at that minimum (or at a
specified index). The prescribed data are the subspaces, not just
the dimension sequence or a target polygon. The metric is fixed;
changing the metric on L, finding the existing canonical filtration,
or minimizing the covolume of a proper sublattice is a different
problem.

In the agreement-domain application a saturated kernel K inside L
is prescribed, and the canonical target is a rational flag in K.
Optimize the ambient arithmetic restriction subject to the flag
in its intersection with K and retention of restricted map equality.

## 2. Source-by-source comparison

### Canonical filtration: established foundations

**Daniel R. Grayson, Reduction theory using semistability,
Commentarii Mathematici Helvetici 59 (1984), 600–634.**
[DOI](https://doi.org/10.1007/BF02566369) ·
[Full text](https://pazuki.perso.math.cnrs.fr/index_fichiers/grayson1.pdf).

Inspected Theorem 1.12, Lemma 1.15, Theorem 1.18, Definition 1.20,
Observation 1.22, Example 1.25, and Corollary 1.30, with page images
of printed pp. 610, 611 and 613. Grayson attributes the foundational
canonical polygon and parallelogram arguments to Stuhler. In
particular Corollary 1.30 on p. 613 is the direct citation for
our criterion: semistable successive quotients with strictly
increasing slopes characterize the canonical filtration.
Lemma 1.15 already proves finiteness of bounded-volume sublattices
via exterior powers. Example 1.25 identifies the rank-two
semistable region in the modular fundamental domain by height
at most one. These are prior results, not contributions of
the present paper.

**Renaud Coulangeon and Gabriele Nebe, Slopes of Euclidean lattices,
tensor product and group actions.**
[arXiv:1806.04984v2](https://arxiv.org/abs/1806.04984v2).

Inspected introductory slope conventions, Theorem 1.5(3),(6),
Definition 1.6 and Proposition 1.7 (preprint pp. 5–7, page image
of p. 6). The multiplicative slope is normalized covolume;
dualization reverses canonical stages through annihilators.
The paper principally investigates tensor-product behavior, not
minimum-index realization of an arbitrary prescribed flag.
Cite the published version after checking its final bibliographic
metadata; the cited theorem numbering here is the preprint's.

**Bill Casselman, Stability of lattices and the partition of
arithmetic quotients.**
[Full text](https://pazuki.perso.math.cnrs.fr/index_fichiers/stability.pdf).

Inspected p. 27, including Lemma 6.1 and the preceding
description of a lattice with a flag as an array of quotient
lattices. The map to quotient lattices has unipotent orbits
as fibres; the flag profile is determined by the successive
quotient profiles. This is especially close structural prior
work for our separation of diagonal blocks from extension data.
Do not present the quotient-lattice decomposition itself as
new. The finite-index optimization and the cardinalities
of discrete fibres for a fixed ambient lattice are the more
specific questions here. This pass did not inspect every
section of the survey.

### Index enumeration and extension: established tools and related problems

**Michael Baake and Peter Zeiner, Geometric enumeration problems
for lattices and embedded Z-modules.**
[arXiv:1709.07317v1](https://arxiv.org/abs/1709.07317v1).

Inspected Sec. 3, preprint pp. 6–7 (including page images).
The unconstrained planar index-m count is the divisor sum
sigma_1(m); its Dirichlet series and summatory asymptotic
are classical. The geometric enumeration framework includes
well-rounded, similar and coincidence sublattices. Our
unrestricted Hermite multiplicities are standard subgroup
counting. The slope-order filter and fixed-flag target are
the additional constraints in our formula.

**Michael Baake, Rudolf Scharlau and Peter Zeiner,
Well-rounded sublattices of planar lattices, Acta Arithmetica
166 (2014), 301–334.**
[DOI](https://doi.org/10.4064/aa166-4-1) ·
[arXiv:1311.6306v2](https://arxiv.org/abs/1311.6306v2).

Inspected definition in the introduction, paper organization
and Theorem 2 on preprint p. 10. The count of well-rounded
square-lattice sublattices up to index X has order X log X,
whereas the unconstrained count has order X squared.
Well-roundedness requires enough shortest vectors to span
the full plane. In a plane it implies semistability by
the area bound from two independent shortest vectors, but
semistability does not imply well-roundedness. For example
the Gram ((6,3),(3,7)) is semistable (minimum squared length
6 and determinant 33), although its two squared successive
minima are 6 and 7. Hence these counts are not the same
as the semistable index counts of CXLVI.

**Maxwell Forst and Lenny Fukshansky, On lattice extensions.**
[arXiv:2212.08807v2](https://arxiv.org/abs/2212.08807v2).

Inspected the abstract and Theorem 1.1 on p. 2 (page image).
Given a rank-k sublattice of the standard integer lattice,
the theorem constructs a full-rank extension whose intersection
with the original real span is exactly that sublattice and
whose determinant is the gcd of the exterior coordinates
of its basis. It is an index/extension optimization neighbor.
The extension is prescribed at one lower rank; the theorem
does not impose a full canonical slope filtration. Our
two-stage lift count below describes all extensions with
both the intersection and projected image prescribed, and
then the canonical condition filters which images are allowed.

### Stability and minimum volume: established tools

**Daniel Dadush and Daniele Micciancio, Algorithms for the
Densest Sub-Lattice Problem.**
[Author manuscript, 24 December 2012](https://homepages.cwi.nl/~dadush/papers/min-det.pdf).

Inspected the abstract and problem definition on pp. 1–2.
They minimize the volume of a rank-k sublattice of a given
lattice, generalizing the shortest-vector problem. Exact
minimum-volume results for each proper rank can decide
semistability. Our exterior-box procedure is a simple
complete finite reference method, not a new general
densest-sublattice algorithm or a complexity improvement.
The outer objective (least full-rank index realizing a
fixed flag) is not their stated objective.

**Uri Shapira and Barak Weiss, A volume estimate for the set
of stable lattices, C. R. Math. 352 (2014), 875–879.**
[DOI](https://doi.org/10.1016/j.crma.2014.08.019) ·
[Full text](https://www.numdam.org/item/10.1016/j.crma.2014.08.019.pdf).

Inspected Theorem 1, Proposition 2 and the exterior-vector
setup on pp. 875–877 (page image p. 876). Their stable
lattice means our semistable lattice after unit-covolume
normalization. They prove that the Haar fraction of stable
lattices tends to one as dimension increases. They also
use primitive sublattice wedges in the exterior power.
This reinforces that the stability test's basic geometric
objects are established. The limit in dimension must not
be confused with a limit over the index in a fixed rank.

### Hecke points and modifications: related finite-index theory

**Daniel Goldstein and Andrew Mayer, On the equidistribution
of Hecke points, Forum Mathematicum 15 (2003), 165–189.**
[DOI](https://doi.org/10.1515/form.2003.009).

Verified bibliographic metadata and the available abstract
([abstract copy](https://www.researchgate.net/publication/238880574_On_the_equidistribution_of_Hecke_points)).
It states equidistribution of rescaled full-rank integer
sublattices of determinant tending to infinity on the
space of lattices modulo scale, for measurable sets with
null boundary. The primary full text could not be opened
in this audit; do not claim a checked effective error bound
or exact fixed-index formula from it.

**Laurent Clozel, Hee Oh and Emmanuel Ullmo, Hecke operators
and equidistribution of Hecke points, Inventiones Mathematicae
144 (2001), 327–351.**
[DOI](https://doi.org/10.1007/s002220100126).

**Alex Eskin and Hee Oh, Ergodic theoretic proof of
equidistribution of Hecke points, Ergodic Theory and
Dynamical Systems 26 (2006), 163–167.**
[DOI](https://doi.org/10.1017/S0143385705000428).

These are relevant broader Hecke-orbit results. The
available abstracts and bibliographic metadata were
checked; their full theorem hypotheses have not been
audited here. We should regard the qualitative existence
of good shapes among large-index neighbours as classical
rather than make a novelty claim for existence.

**Anthropic, Galactic quasi-polynomial quantum algorithms
for integral and module lattices, Paper 1, Sec. 24.**
Existing project source, pinned at commit
6bb031d7ecd6f25331359cd20e5d4333f389da9b.

Inspected the pinned [Definition 24.2](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDetails/P01/Modifications.lean)
and the statement of [Theorem 24.5](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDetails/P01/PartThree.lean)
in the Lean definitions. Definition 24.2 restricts a
Hermitian lattice by the inverse image of a residue
subspace. Theorem 24.5 relates candidate filtrations
of modified lattices to the original canonical polygon
under supplied approximation hypotheses. This is a
specific close precedent for studying canonical geometry
under arithmetic modifications. The objective here is
different: fix the original metric and target flag, and
minimize index across all finite-index restrictions that
realize it. We do not reproduce the source's algorithm,
assert a correspondence to module-lattice results, or
make a claim about cryptographic applications. The
upstream proof has not been independently rebuilt in
this audit.

## 3. Basis-free proof of the counting factor

This is an elementary alternative proof of the HNF residue
factor in CXLIX. It makes the connection with the classical
quotient decomposition explicit and avoids dependence on
the selected Hermite convention for the count.

Let A be a saturated subgroup of L and B=L/A. Both A and B
are free abelian. Fix finite-index subgroups A' of A and B'
of B. Let P be the inverse image of B' in L. We seek subgroups
M of P such that M intersect A=A' and the projection of M
is exactly B'. Passing to P/A', we obtain the short exact
sequence of abelian groups

```math
0\longrightarrow A/A'\longrightarrow P/A'
\longrightarrow B'\longrightarrow 0.
```

The desired subgroups M/A' are precisely images of sections
of the projection onto B'. Indeed the projection restricts
to an isomorphism on each such image, and its inverse is
the unique section with that image. Since B' is free,
a section exists, and the set of all sections is a torsor
for the homomorphism group from B' to A/A': the difference
of any two sections takes values in the kernel, and adding
any homomorphism to a section gives another section.

If q=[A:A'] and r=rank B, this finite group has q^r elements:
images of an integral basis of B' are independent elements
of the q-element group A/A'. Thus there are exactly q^r
actual subgroups with the specified intersection and image.
Every lift has index [A:A'][B:B'] in L by the induced
short exact sequence on finite quotients.

With the fixed rational flag, take A=A_(i-1), L=A_i and
B=A_i/A_(i-1) at stage i. Fix the projected restriction
of index q_i in the i-th quotient. If the preceding
restriction is fixed, its index in A_(i-1) is the
product of the preceding q_j. The number of extensions
is that product raised to r_i. The orthogonally projected
quotient metric does not depend on the choice of section:
projection annihilates A. Therefore the semistability and
strict slope-order filters depend only on the chosen
quotient restrictions. Multiplying the extension counts
over i, then the semistable block counts S_i(q_i), gives

```math
W(q)=\prod_i S_i(q_i)q_i^{n-s_i}.
```

This establishes the CXLIX multiplicity intrinsically.
It also shows that no extra assumption of orthogonality,
splitting as an isometry, or an adapted metric basis is
needed. The sections split only the abelian groups.
The actual lift metrics can differ; the successive
quotient metrics remain fixed. This is classical
extension algebra specialized to the paper's counting
problem, not an asserted new group-theoretic theorem.

For an ambient group of rank n, removing all geometric
conditions recovers ordinary subgroup counting. At a fixed
tuple the HNF factors for each diagonal block enumerate
its own finite-index subgroups, and the above torsors
supply the remaining HNF entries. This is a consistency
check, not a new zeta function identity.

## 4. Consequences of the prior work for our existence lemma

The elementary A_n minor argument gives strict stability,
which is stronger than merely having an irreducible
automorphism group (Grayson, Observation 1.22, gives
semistability). The rational approximation construction
supplies a concrete index upper bound. These are useful
self-contained proofs even if existence is already
implied by Hecke equidistribution.

For clarity, the following is a deduction from the
available Goldstein–Mayer abstract, pending full-text
hypothesis verification. Let X_n be the unit-covolume
lattice space with Haar probability measure, and S_n its
semistable region. Its boundary is null: if every proper
rank has strictly positive normalized covolume margin,
the minimum in each rank exists by Grayson's finiteness
lemma, and a sufficiently small relative form perturbation
preserves the finite list of rank margins. Conversely a
point outside S_n has a strict violating sublattice and
an open neighborhood outside S_n. Thus boundary points
must have equality for some proper primitive subgroup.
In a fixed local lattice basis, equality for each given
primitive subgroup is a nonconstant real-analytic
determinant equation on the unit-covolume forms. It is
nonconstant by stretching its span and inversely scaling
the complement. Its zero set is null; there are only
countably many primitive subgroups and countably many
basis charts. Hence the boundary has measure zero.
The strictly stable A_n example yields an open set in
S_n, so its Haar measure is positive.

Under the stated equidistribution result, transport the
normalized integer lattice ensemble by the determinant-one
change of real basis for a fixed ambient L. Haar
invariance then yields

```math
\frac{S_L(m)}{a_n(m)}\longrightarrow \mu(S_n),
```

where a_n(m) counts all index-m sublattices. In particular
all sufficiently large indices are admissible, a stronger
qualitative conclusion than the elementary existence proof
needs. For n=2 Grayson's modular region gives unstable
area 1 in total area pi/3, hence the unstable proportion
3/pi. Thus CXLVI's limiting constant is a classical
consequence; the elementary direction count and error
estimate can be used as reference computations without
a priority assertion. No effective bound for large
admissible indices is imported from this argument.
The full Goldstein–Mayer paper must be checked before
using this deduction as an externally sourced theorem
in the manuscript. The main theorem will instead use
the independently derived constructive existence bound.

## 5. Manuscript positioning after this audit

Use Grayson, Corollary 1.30, as the primary slope criterion
citation, with Casselman for quotient decomposition and
Coulangeon–Nebe for the multiplicative slope and duality
formulation. Attribute ordinary subgroup enumeration and
the primitive exterior representation. Present the
existence, greedy argument and counting formula as a
self-contained synthesis for the prescribed-flag problem,
without claiming that the ingredients were previously
unknown. Distinguish the constructive existence bound
from a minimum-index bound; distinguish the exact
reference computation from a complexity claim.

The candidate contribution remains the precise fixed-metric,
fixed-rational-flag inverse problem, the global
componentwise minimum with potentially gapped admissible
index sets, its exact finite counts, and its congruence
realization in a saturated transformation agreement
domain. In the inspected sources we did not locate a
theorem solving that combined problem. This is not a
proof of originality. Hecke point literature and
arithmetic/filtered-group extension results may contain
an equivalent formulation. The agreement-domain result
uses a split integral chart and must be described as
an application of elementary quotient algebra.

Before a submission:
- finish the primary-source audit for Goldstein–Mayer
  and other closely related Hecke/counting papers;
- verify final bibliographic records, in particular
  Stuhler's original results and the published
  Coulangeon–Nebe theorem numbering;
- consolidate the mathematical proofs into one
  self-contained manuscript, including exact conditions
  for ties and saturation;
- independently replay representative finite counts,
  nonmonotone admissibility and the actual agreement
  example in a standalone verifier.

No new numbered research chapter, implementation,
Lean formalization, DOI, or external submission is
created by this literature-audit increment.
