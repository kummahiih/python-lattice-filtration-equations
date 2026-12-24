# CCXVI — Which block isometries survive enlargement?

[Python](../src/lattice_filtration_equations/glue_extension.py) · [Tests](../tests/test_glue_extension.py) · [Lean](../lean/LatticeFiltration/GlueExtension.lean) · [Research directions](../README.md#research-directions)

Start with the square lattice, and add half of the first unit vector.
Reflection in either axis preserves the enlarged lattice.
Interchanging the axes does not: it sends the new half-step to a point
which is missing. Both actions are isometries of the old lattice.

```pycon
>>> from lattice_filtration_equations.glue_extension import Enlargement, glue_transport, signed_permutations, canonical_ranks
>>> from lattice_filtration_equations.transformations import Lattice, LatticeMap, identity_matrix
>>> from fractions import Fraction as F
>>> M, N = (Lattice(name, identity_matrix(2)) for name in ("M", "N"))
>>> X = Enlargement.from_generators(M, "L", 2, [(1, 0)])
>>> Y = Enlargement.from_generators(N, "L'", 2, [(0, 1)])
>>> sign = LatticeMap(M, M, ((-1, 0), (0, 1)))
>>> swap = LatticeMap(M, N, ((0, 1), (1, 0)))
>>> bad = glue_transport(X, X, LatticeMap(M, M, swap.matrix))
>>> good = glue_transport(X, Y, swap)
>>> sorted(bad.source_glue), sorted(bad.image_glue)
([(0, 0), (1, 0)], [(0, 0), (0, 1)])
>>> glue_transport(X, X, sign).onto, bad.onto, good.onto
(True, False, True)
>>> len(bad.image_glue) == len(bad.target_glue)
True

```

So the same two-element abstract group can permit or forbid the same
map. We need the subgroup **with its embedding**, not just its order.

## 1. The extension criterion

Let $M,N$ be free integral modules of the same finite rank equipped
with positive definite real pairings (the pairings need not take
integer values). Take finite-index enlargements $M\subseteq L\subseteq M_{\mathbb Q}$
and $N\subseteq L'\subseteq N_{\mathbb Q}$ in their rational spans,
with the inherited metrics. The argument applies to any specified
integral module isomorphism; orthogonal block sums and isometry
are additional structure.

Suppose $f:M\to N$ is an isometry **onto** $N$. Choose a common
positive integer $d$ such that $dL\subseteq M$ and $dL'\subseteq N$.
For example the least common multiple of the exponents of $L/M$
and $L'/N$ works; the least denominator is not generally the index.

Define the subgroups and the induced map by

```math
H_d=dL/dM\subseteq M/dM,\qquad
H'_d=dL'/dN\subseteq N/dN,\qquad
\bar f_d(x+dM)=f(x)+dN.
```

Since $f$ is bijective and commutes with multiplication by $d$,
$\bar f_d$ is a finite group isomorphism with inverse induced by
$f^{-1}$. On the rational spans there is one and only one rational
linear extension $F$ of $f$: for any $a\in M$ and positive integer $k$,
$F(a/k)=f(a)/k$. If $a/k=b/j$, cross-multiplication and additivity give
$j f(a)=k f(b)$, so the definition is independent of the fraction.
The inverse extends by the same construction. Bilinearity of the
pairing shows that $F$ preserves it, regardless of integrality.

**Proposition (finite glue criterion).** The following conditions
distinguish preservation from transport onto the target.

```math
F(L)\subseteq L'\quad\Longleftrightarrow\quad
\bar f_d(H_d)\subseteq H'_d,
\qquad
F(L)=L'\quad\Longleftrightarrow\quad
\bar f_d(H_d)=H'_d.
```

**Proof.** Write $\pi_M:M\to M/dM$ for the quotient map. For any
$x\in M$, if its class lies in $H_d$, then $x=dy+dz$ for some
$y\in L$ and $z\in M$. Since $M\subseteq L$, this means $x\in dL$.
The converse is immediate. Thus

```math
dL=\pi_M^{-1}(H_d),\qquad
L=\tfrac1d\pi_M^{-1}(H_d).
```

The same holds for $N,L'$. For $x\in dL$ we have $f(x)\in dL'$
exactly when the transported class belongs to $H'_d$. Dividing by
$d$ proves the first assertion. Apply it also to the inverse map
for the second. Conversely, every subgroup of $M/dM$ gives an
enlargement by this inverse-image construction. It contains $M$,
is contained in the discrete lattice $(1/d)M$, and has finite index
over $M$. This establishes a bijective correspondence.

The rational map is always injective and onto the rational span.
If it sends $L$ into $L'$, its restriction is an injective integral
isometric embedding. Only equality makes it an integral
isomorphism. The order of $H_d$ is $[L:M]$: multiplication by $d$
identifies $L/M$ with $H_d$. Equal orders alone do not ensure
preservation. However, **inclusion plus equal orders implies equality**,
by injectivity of the induced finite map.

With $D$ denoting squared covolume, CCXV gives

```math
D(L)=D(M)/[L:M]^2,\qquad D(L')=D(N)/[L':N]^2.
```

Since $D(M)=D(N)$, equal index is equivalent to equal squared
covolume of these enlargements. Neither is equivalent to transport.
An integral inclusion can also have unequal indices.

```pycon
>>> Z = Enlargement.from_generators(M, "Z", 2, [(1, 0), (0, 1)])
>>> t = glue_transport(X, Z, LatticeMap.identity(M))
>>> t.preserves, t.onto, t.extension.is_isometric_embedding, t.extension.is_isometric_isomorphism
(True, False, True, False)
>>> X.index, Z.index, X.lattice.det_squared, Z.lattice.det_squared
(2, 4, Fraction(1, 4), Fraction(1, 16))

```

### Changing the denominator

For a further positive multiplier $k$, the quotient map
$x+dM\mapsto kx+kdM$ is an injection: if $kx-ky=kd z$,
cancel $k$ in the torsion-free module. Its restriction gives a
bijection of $H_d$ onto $H_{kd}$. These injections commute with
the induced maps of $f$. Any pair of clearing denominators divide
their common least multiple, so transport and preservation are
independent of the choice. This is not a reduction from the larger
modulus to the smaller one: such a reduction can kill the glue.

```pycon
>>> good6 = glue_transport(X, Y, swap, 6)
>>> sorted(good6.source_glue), sorted(good6.target_glue), good6.onto
([(0, 0), (3, 0)], [(0, 0), (0, 3)], True)

```

## 2. Count the surviving symmetries

Let $G$ be a specified finite group of isometries of $M$, e.g. the
permutations and sign changes of isometric orthogonal rank-one
blocks. The extendible maps are exactly the stabilizer
$G_H=\lbrace g\in G:\bar g_d(H)=H\rbrace$. Restriction identifies
this group with the isometries of $L$ which preserve $M$ and whose
restriction belongs to $G$. No claim is made about isometries
moving $M$ to a different sublattice.

For two enlargements of $M$, if $g_0$ transports $H$ to $K$, then
the full transporter is both the left coset $g_0G_H$ and the
right coset $G_K g_0$. Indeed $g_0^{-1}g$ stabilizes $H$ exactly
when $g$ transports it. Therefore a nonempty transporter has
size $\lvert G_H\rvert$; the orbit of $H$ has size
$\lvert G\rvert/\lvert G_H\rvert$ by the bijection from cosets
to orbit elements. For different block sums one first fixes an
isometry between the sums and transports the target code back.

In the square lattice all integral isometries are signed
permutations: the columns of an orthogonal integral matrix are
unit coordinate vectors. There are eight. In the half-axis
example the two possible axial glue groups form an orbit of size
two. Four maps survive, and four transport one axis to the other.
For the diagonal half-step the whole group survives.

```pycon
>>> def count(a, b):
...     return sum(glue_transport(a, b, f).onto for f in signed_permutations(a.block, b.block))
>>> diagonal = Enlargement.from_generators(M, "D", 2, [(1, 1)])
>>> count(X, X), count(X, Y), count(diagonal, diagonal)
(4, 4, 8)
>>> count(X, diagonal)
0

```

In dimension three, take three repeated unit blocks and the code
at denominator six generated by $(3,3,0),(0,3,3),(2,0,0)$.
The binary component is the entire even-parity plane, with four
elements. The ternary component is the first coordinate line,
with three elements. Thus the group is noncyclic of order twelve
and exponent six. An adjacent swap preserves the binary plane but
moves the ternary line. The intersection with the code having its
ternary line on the second axis has order four.

```pycon
>>> C = Lattice("C", identity_matrix(3))
>>> A = Enlargement.from_generators(C, "A", 6, [(3, 3, 0), (0, 3, 3), (2, 0, 0)])
>>> B = Enlargement.from_generators(C, "B", 6, [(3, 3, 0), (0, 3, 3), (0, 2, 0)])
>>> s = LatticeMap(C, C, ((0, 1, 0), (1, 0, 0), (0, 0, 1)))
>>> A.index, A.denominator, len(A.glue() & B.glue())
(12, 6, 4)
>>> glue_transport(A, A, s).failed_primes, glue_transport(A, B, s).onto
((3,), True)
>>> count(A, A), count(A, B)
(16, 16)

```

All eight signs act trivially on the binary plane and preserve the
ternary line. The permutation must fix the first coordinate,
leaving two choices. The orbit has three elements and there are
$48/3=16$ stabilizing maps.

### Same determinant and filtration ranks, different groups

At denominator seven compare cyclic codes generated by $(1,0)$
and $(1,2)$. The axial orbit has two elements; for the latter
code the slopes of its distinct signed-permutation images are
$2,-2,2^{-1},-2^{-1}$ modulo seven, all different. The stabilizers
have orders four and two, respectively.

```pycon
>>> a = Enlargement.from_generators(M, "a", 7, [(1, 0)])
>>> b = Enlargement.from_generators(M, "b", 7, [(1, 2)])
>>> [(e.index, e.lattice.det_squared, canonical_ranks(e), count(e, e)) for e in (a, b)]
[(7, Fraction(1, 49), (0, 1, 2), 4), (7, Fraction(1, 49), (0, 1, 2), 2)]

```

A vector of squared length $1/49$ in the first lattice and
$5/49$ in the second is shorter than the normalized squared
covolume $1/7$. Thus both binary lattices are unstable and
have a proper rank-one canonical stage. The canonical ranks alone
lose the actual line as well as the embedded subgroup. This
comparison is an observation within the present examples, not
a historical novelty claim.

## 3. Return to the diagonal and shared-axis sections

In coordinates of the two diagonal blocks, the missing point
$(1,0)$ in CCXV and CLXXI is $(1/2,1/2)$. The glue code of the
square relative to the diagonal sum is generated by $(1,1)$
modulo two, not the half-axis code. Orthogonal block signs now
preserve the glue, as does exchange of the two blocks. Appending
an orthogonal shared axis leaves the code generated by
$(1,1,0)$, since the shared axis occurs only once.

```pycon
>>> from lattice_filtration_equations.joint_projectors import joint_splitting
>>> split = joint_splitting((((0, 1), (1, 0)),), ((1,), (-1,)))
>>> old = Enlargement(split.inclusion(M))
>>> sorted(old.glue()), old.index, old.lattice.det_squared
([(0, 0), (1, 1)], 2, Fraction(1, 1))
>>> from lattice_filtration_equations.full_sections import section_sum
>>> p = section_sum(identity_matrix(3), [(1, 1, 0), (0, 0, 1)], [(1, -1, 0), (0, 0, 1)])
>>> e = Enlargement(p.inclusion)
>>> e.index, len(e.glue()), e.lattice.det_squared
(2, 2, Fraction(1, 1))

```

The Hermite basis of the generated sum need not be the displayed
orthogonal basis; the embedded code changes coordinates with it.
Here the input lattice in CLXXI was called $M$, whereas the smaller
integral domain of all projectors was called $L$. In this chapter
we use the opposite inclusion convention, smaller $M$ and larger
$L$. Integral kernels compute the full sections; HNF retains every
point in their ordinary sum. The enlargement object consumes the
actual integral inclusion, not just its index.

### Precisely when does the old filtration survive?

Let $W_i$ be the rational spans of the canonical stages of $M$,
including zero and the whole space. Put $M_i=M\cap W_i$,
$L_i=L\cap W_i$, $m_i=[L_i:M_i]$, and $r_i=\dim W_i$.
The group $L_i/M_i$ injects into $L/M$ and its image, in cleared
coordinates, is exactly

```math
H_i=H_d\cap\pi_M(M_i),\qquad m_i=\lvert H_i\rvert.
```

Indeed $dx\in M_i$ for $x\in L_i$. Conversely a class in the
intersection has a representative in $M_i$ and, by the preimage
criterion, that representative divided by $d$ lies in $L_i$.
This also gives $m_{i-1}\mid m_i$.

For a proposed inherited grade, the projected $M_i/M_{i-1}$ embeds
in the projected $L_i/L_{i-1}$. The projection kernels intersect
$M_i$ and $L_i$ in their respective previous stages. The quotient
index is $q_i=m_i/m_{i-1}$ by multiplication of indices, or by
taking the quotient of $L_i/M_i$ by the image of
$L_{i-1}/M_{i-1}$. Degree is minus log covolume. With the quotient
metric this yields

```math
\Delta\deg_i=\log q_i,\qquad
\mu_i(L)=\mu_i(M)+\frac{\log q_i}{r_i-r_{i-1}}.
```

These slopes describe the **inherited candidate**, not necessarily
the actual canonical filtration. By the semistable-grade criterion
([CLI](general-flag-control.md)), the old flag (with the stages
saturated in $L$) is canonical exactly if every inherited grade
is semistable and the new slopes remain strictly decreasing.
If semistability holds with neighboring equal slopes and an
otherwise decreasing order, merge the ties. If the slopes reverse
or a grade becomes unstable, recompute. The identity is local
arithmetic; the canonical criterion is the usual geometric
theorem, not a local Lean result.

For the shared-axis example of CCXV use squared block lengths
$4,4,3$. Enlarging by the diagonal half-step creates a horizontal
orthogonal basis of squared lengths $2,2$. The vertical axis used
to come first and now comes last.

```pycon
>>> from lattice_filtration_equations.dual_examples import rational_filtration
>>> W = Lattice("W", ((4, 0, 0), (0, 4, 0), (0, 0, 3)))
>>> J = Enlargement.from_basis(W, "J", ((F(1,2), F(1,2), 0), (F(1,2), F(-1,2), 0), (0, 0, 1)))
>>> from lattice_filtration_equations.glue_extension import stage_glue
>>> [len(stage_glue(J, span)) for span in ([], [(0, 0, 1)], [(1, 0, 0), (0, 1, 0), (0, 0, 1)])]
[1, 1, 2]
>>> sorted(J.glue())
[(0, 0, 0), (1, 1, 0)]
>>> tuple(s.rank for s in rational_filtration(W.gram)), canonical_ranks(J)
((0, 1, 3), (0, 2, 3))

```

For the old first stage the glue intersection is trivial. On
the old horizontal rank-two grade the index is two, so its slope
increases by half of $\log 2$. The canonical order reverses.
An isometry that extends to the larger lattice must transport its
actual canonical flag, since degrees and ranks of every full
section are preserved under isometry. The converse fails even
for a single-stage block-sum flag: preserving that flag is not
enough to preserve the embedded glue.

## 4. The category equation and the missing arrow

For an integral extension there is a typed square of inclusions
and horizontal arrows. The equation for its two paths means
$F\circ i_M=i_N\circ f$ using the restrictions to the indicated
domains. Both inclusions are isometric embeddings. Given a
rational isometry of the block sums, at most one top arrow can
commute: clearing a multiple of any point in $L$ determines it
because the target is torsion-free.

```pycon
>>> d = good.diagram()
>>> O, C = d.O, d.C
>>> left = O * (C("M") * C("N", "L") * C("L'")) * O
>>> right = O * ((C("M") * C("N", "L")) + (C("N", "L") * C("L'"))) * O
>>> d.verify_rewrite(left, right)
True
>>> d.prove_paths(("M", "N", "L'"), ("M", "L", "L'")).verify(d)
True
>>> bad.extension is None
True

```

The capped category equation checks graph equality; the typed
path identity checks the matrices. The bad swap cannot even
supply the integral top arrow. Replacing the valid top arrow by
its negative gives an isometric arrow with exactly the same
endpoints, but breaks the path equation (independent test). The
graph alone forgets that matrix. Even the order of the finite
quotient on each vertex forgets the embedded glue. The image
equality on the finite quotient is the additional condition
that supplies the uniquely determined integral arrow.

## 5. Separate the primes, but not the choices of map

For every prime divisor $p$ of $d$, factor $d=p^a e$ with $p$
not dividing $e$. In $M/dM$, let $H_{(p)}$ be the subgroup of
$H_d$ killed by $p^a$. Bezout gives $c_p e\equiv1\pmod {p^a}$.
The scalar $c_p e$ kills all other primary components and is
identity on the $p$-component. Summing these scalars over the
primes gives one modulo $d$ by the Chinese remainder theorem.
Thus every $h\in H_d$ decomposes uniquely into these components
(which remain in $H_d$ by closure under integer scalars).
The induced isomorphism commutes with all these scalars. Hence

```math
\bar f_d(H_d)=H'_d
\quad\Longleftrightarrow\quad
\bar f_d(H_{(p)})=H'_{(p)}\ \mathrm{for\ every}\ p\mid d.
```

In particular the global stabilizer is the intersection of the
primary stabilizers, and the global transporter is the
intersection of the primary transporters. **Nonempty local
transporters need not have nonempty intersection.** In dimension
two choose the binary and ternary first-axis codes as source.
As target keep the binary line but move the ternary line to the
second axis. Among signed permutations the binary test requires
no swap, the ternary test requires a swap.

```pycon
>>> a6 = Enlargement.from_generators(M, "a6", 6, [(3, 0), (2, 0)])
>>> b6 = Enlargement.from_generators(M, "b6", 6, [(3, 0), (0, 2)])
>>> sorted({glue_transport(a6, b6, f).failed_primes for f in signed_permutations(M, M)})
[(2,), (3,)]
>>> count(a6, b6)
0

```

An order-four cyclic code generated by $(1,1)$ modulo four
provides a separate negative control: a single sign flip is not
trivial there, even though it is trivial modulo two.

The candidate set is shared across primes. Local extension
**counts** alone do not determine their intersection. The
intersection description and degree ledger give a natural
interface to the next chapter on two filtrations at one prime.

## 6. Source audit and scope

Cooke, [Isometric log-unit lattices of totally real Gassmann
fields, v2](https://certxiv.org/pdf/certxiv:2612.00117v2.pdf),
pp. 3–6, is the direct precedent, not a result first discovered
here. Proposition 3.1 uses quadratic norm identities to place
the full log lattice between the reference sum and its quarter
lattice. Four blocks have ranks two, three, three, three;
the norm identity first clears the sextic unit sum by two and
then clears the full lattice by two again. Across the two fields,
conjugations identify the relative blocks. Theorem 4.1 compares
embedded mod-four codes for a prescribed natural map. Theorem 4.2
requires binary glue and cubic saturation so the code is the
graph of an attachment from the relative code domain to the
cubic plane. The cubic isometry group reduces onto the full
binary plane group with two lifts per element; relative sign
choices are trivial modulo two. Equality of domains and kernels
is sufficient: the two attachment images are isomorphic by
sending one attachment value to the other, and that isomorphism
extends to the whole binary plane. Fixing zero, one or two
independent prescribed image vectors leaves six, two or one
plane automorphisms, with sixteen lifts per choice. This gives
the stated 96, 32 or 16 natural maps. Outside the binary locus
one must retain the order-four code. Exhaustiveness among all
isometries is a different question: Section 7 treats concrete
examples; Section 8 invokes the rational Matrix Coefficient
Conjecture for the family.

At [the pinned original Lean root](https://github.com/kmcooke22/Paper-B-Lean/tree/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7),
the [claim map](https://github.com/kmcooke22/Paper-B-Lean/blob/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/CLAIMS.md)
separates the following targets:

- [OpeningFullUnitGeneration1310](https://github.com/kmcooke22/Paper-B-Lean/blob/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/lean/OpeningFullUnitGeneration1310.lean):
  actual integral units of the opening pair belong to the packet
  subgroup. It uses commuting quadratic involutions, cubic and
  relative-sector generation, the fourth-character identity and
  twice the prime-two root-closure test.
- [OpeningMatrixPackets1910](https://github.com/kmcooke22/Paper-B-Lean/blob/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/lean/OpeningMatrixPackets1910.lean)
  uses an actual full-unit basis and reduced Gram bounds, then proves
  completeness of the integer-column and pairwise Gram filter.
  [OpeningActualOrdinaryBound2010B](https://github.com/kmcooke22/Paper-B-Lean/blob/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/lean/OpeningActualOrdinaryBound2010B.lean)
  injects actual isometries into the 96 candidate packets. This is
  an upper bound, not realization of every packet. The uniform
  relative sign check and opposite-sign orthogonality identity
  likewise do not by themselves prove integral extension.
- The [separately packaged evidence](https://github.com/kmcooke22/Paper-B-Lean/tree/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/certificates)
  includes four actual-field exact counts (opening, half-only,
  top-only and supplementary mixed pair), with original axiom
  receipts. The checked-results supplement contains a separate
  rank-one mixed count and a cofinal one-prime result. These are
  stronger source claims than the original root, not fresh local
  replays. In the four-count archive, `NoGlue55185ExactGlue`
  derives the three trivial half-glue indices and the full top
  generation using the two no-top-glue modules. `NoGlue55185ExactCount`
  counts the model via a product of the cubic and relative
  automorphism groups, using positive cubic scale below 128 and
  the certified metric bands. Its final actual-field theorem
  transports the count through norm-preserving charts.
  `Half371CountCertified` uses a metric gap, complement map and
  relative-block sign classification; `Mixed5355ExactCount` counts
  the sixteen doubled sign actions and transfers them through the
  actual doubled charts. The original marked-prime theorem in
  `PaperBActualMarkedMetric1610` takes an analytic rank-cap
  assumption; it is not the whole unconditional Section 10.
  We inspected the sources and archive scope without rebuilding
  the Mathlib projects.

Our related ingredients before CCXVI were [integral projectors](joint-projectors.md)
and their [parity lemma](../lean/JointProjectors.lean);
[saturated kernels](saturated-agreement.md);
[Hermite coset charts](../lean/GeneralHermite.lean) and
[index uniqueness](../lean/ChartSubgroups.lean);
[CCXV](full-sections.md) for the Gram-index identity;
and [typed maps](../src/lattice_filtration_equations/transformations.py).
The local chapter abstracts the elementary quotient test and
adds finite examples, primary compatibility and a flag ledger.
It does not prove any number-field unit-generation claim, nor
classify the full isometry group of arbitrary log lattices.
We make no claim of historical priority for the group-theoretic
and arithmetic consequences.

## 7. Formalization and executable checks

The [Lean module](../lean/LatticeFiltration/GlueExtension.lean)
models the coordinate quotient using a setoid whose relation is
difference by a multiple of the denominator. The numerator
subgroup has addition and integer scalar closure and contains
every denominator multiple. `glue_preimage` proves recovery
of membership from the actual quotient image. `congruent_iff`
derives respect and reflection of the congruence from a supplied
bijective integer-linear map; `induced_injective` and
`induced_surjective` then prove the two properties separately.
`preservation_iff`, `transport_iff` and `onto_iff` distinguish
inclusion, equality and image-onto statements. The quotient operations are well-defined by the coordinate
remainder criterion; the image glue contains zero and is closed under
addition and integer scaling. The induced map respects both operations.
The stage-intersection lemma proves equality of the two quotient images
used in Section 3, at the level of denominator-cleared membership. The quotient
has unique bounded representatives for positive denominators by
`congruent_remainder` and `bounded_representative`, with `bounded_unique`.
`rescale_congruent`, `rescaled_mem_iff` and
`denominator_invariance` prove independence under further
nonzero scaling (restrict to positive scaling for lattices).
The rescaling map of quotients is injective, and its image on the
old glue is proved to be the new glue.
`equal_card_inclusion` proves the finite-list criterion using
a new element to contradict the equality of lengths.

Real metrics and the rational-linear extension are written
arguments; the formal model supplies the linear isomorphism
and works on denominator-cleared coordinates. The prime
decomposition, orbit counting, geometric flag criterion and
Python correctness are not formalized here. CCXV's determinant
identity uses its own nested-product chart representation;
the present quotient uses finite-indexed integer functions,
without a formal conversion between the two representations.

The Python code is independent of Lean. Supply an exact
isometric inclusion or a rational basis (columns), or adjoin
integer numerator vectors using HNF. It checks the induced
metric, the squared-index identity, and a positive common
denominator. BFS by generator addition enumerates the glue, not
the entire ambient residue box. It verifies the order against
the index and compares exact integral basis transport in both
directions. The independent tests enumerate the entire residue
box for small cases and apply the rational map to each basis
column, including its inverse. For a supplied rational span, the stage
glue calculation uses a Hermite chart of the full section plus denominator
multiples, so even rescaled spanning vectors are safe. A configurable order limit
bounds the enumeration, not rank, integer precision or time.
Trial division of the denominator and signed-permutation
enumeration are for small examples. The canonical solver is
the existing supported-shape rational solver, not a general
higher-rank algorithm.

```bash
python -m lattice_filtration_equations.glue_extension
python -m doctest -v doc/glue-extension.md
python -m unittest discover -s tests -p test_glue_extension.py -v
lake build
lake env leanchecker -v LatticeFiltration.GlueExtension
```

Next compare the primary-stage indices with adapted basis
jumps and the local degree-pairing results. The
[continuation prompt](continuation-prompt.md#finite-glue-extension--24-december-2026)
prioritizes this increment before nonorthogonal Voronoi cells.
