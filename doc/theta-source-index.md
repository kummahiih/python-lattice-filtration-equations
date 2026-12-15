# Theta research source index

## Repository semantics at the starting revisions

| Source | Locators and audit |
| --- | --- |
| [Category equations at 89b692a](https://github.com/kummahiih/python-category-equations/tree/89b692af5b861c19be0add210ed5a9253811ea1e) | The term operations construct graphs. Addition combines terms, multiplication connects available endpoints, and frozen operations carry the connection callable. In lean/CategoryEquations.lean the proof of pipe_branch_mapPair uses function extensionality and definitional equality for a Set/product reading. |
| [Lattice repository at 9a9a824](https://github.com/kummahiih/python-lattice-filtration-equations/tree/9a9a824c488e6d9ed3975a2874fd480756f57873) | pyproject.toml pins the category dependency to 77fe468c8b05159eb74de25540d649afc9f26395. transformations.LatticeMap validates integral column maps and typed endpoints. Its then method multiplies in application order. TransformationDiagram evaluates specified paths. shell_counts computes rational-grid theta coefficients for orthogonal charts. euclidean_minima supplies exact dual-coordinate bounds. |
| Local certificates | [Saturated agreement](saturated-agreement.md), [intrinsic filtration](agreement-filtration.md), [arithmetic compatibility](arithmetic-agreement.md). lean/SaturatedAgreement.lean factors a supplied chart through its tail detector, proves uniqueness via the inverse chart, and uses cancellation in the integers for saturation. Python separately constructs and checks a unimodular chart. |
| Published baseline | [Zenodo v2](https://doi.org/10.5281/zenodo.25158318) and [certXiv record](https://certxiv.org/abs/certxiv:2612.00067/arithmetic-control-of-canonical-filtrations-in-lattice-agreement-domains). Title and Zenodo file inventory verified. The repository manuscript treats least full-rank index realizing a prescribed rational flag in a fixed metric, with semistability conditions on quotient blocks. A positive-rank saturated detector kernel can carry the restricted problem. |
| [Anthropic formal-math, 6bb031d](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices) | Separate upstream for lattice geometry. See [existing source audit](../neighbors.md) for paper and declaration locators. |
| Classical comparison | Conway and Sloane, *Four-dimensional lattices with the same theta series*, IMRN (1992), pp. 93–96. [Article](https://doi.org/10.1155/S1073792892000102). Audit explicit forms and the subsequent non-isometry proof before implementing an all-shell example. |

## Chained lifts

Alpöge relates the choice of chain length on the order of the square root of the prime-sum length to multiplicity in Stepanov's method (p. 1). The footnote points to a multipart Lean archive. The source traced below is Sernau and colleagues' **shorter edition** of the argument. Its README reports machine checks. Independent builds of either upstream development and a comparison with the full multipart original are outstanding. [Author's remarks](https://alpo.ge/remark.pdf) · [Shorter edition at 72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).

| Construction | Dependencies, meaning and limits |
| --- | --- |
| [ThetaIntegrals.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/ThetaIntegrals.lean) | For Hermitian spaces over a CM field with Weil data, the two unitary groups act on data on Hom(S,T). Space.Splitting.thetaTerm evaluates a slice of the Weil-transformed datum at a rational matrix. HasIntegrableTerms requires a finite integral of a sum of norms. A kernel formula alone supplies no convergence proof. |
| [TriangleLifts.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/TriangleLifts.lean) | Exchange.lift_modDatum_apply unfolds by rfl to the integral of modKernel times the input on the source quotient with S.quotMeasure. The finite datum is a function on rectangular residue matrices and the archimedean datum is a Fock polynomial. The transpose integrates on the other quotient under the IsEdgeFamily type condition. TriangleForm and triangleLift organize the nodes and arrows. Row-first injectivity/norm uses a fixed level, row bound and Rallis inner product formula. |
| [SquareLaw.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean) | New.Exchange.SquareLaw assumes finite commutative ring, determinant-character covariance on both matrix shapes, and a scalar identity of evaluations for every matched pair. nextDatum divides by the cardinality of a free matrix block. Converting this to equality of two operators on one space requires common test data and normalization. |
| [ChainValuation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean) | Data.chainCombination_eq_sum expresses a jointly invariant combination over class tuples and supported translations. IsWeakChainDatum.gaugeLe_chain accumulates local gauge exponents under level and prime-to-p conditions. This gives a precise future finite-model comparison. |
| [NormOfChain.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean) | On selected forms the volume is the determinant of the adjoint composite. The chain comparison uses multiplicity results, twists and Rallis factors. [Earlier local audit](grh-geometry-salvage-2026-12-06.md) locates the separate height, covolume and determinant estimates. Tracing the auxiliary forms across these bounds remains open. |

## Original multipart archive

Retrieved the fourteen parts linked from the author's remarks on 13 December 2026. SHA-256 of their concatenation in numeric order is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. This identifies the inspected archive independently of its mutable URLs. [First part](https://alpo.ge/lean.tar.gz.part01) · [Last part](https://alpo.ge/lean.tar.gz.part14).

Under `lean/src/Development/AbelianVarietyTheory/`:

* In `BlockTheory/TwistedDiscreteSeries/IteratedLiftChains.lean`, namespace `GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains`, inspect `IsAdmDatum`, `IsIterLift.base`, `IsIterLift.step` and `liftSpace`. At zero the form is smooth automorphic, square integrable on the quotient and belongs to a supplied starting submodule in L². At a successor the datum satisfies theta-function and lattice-vacuum conditions. For every target point the kernel times the preceding form must be integrable on the chosen integration set. The result is the integral against the supplied right-invariant Haar measure. The stage space is the complex span of these iterates. The inductive declaration takes the kernel family as a parameter.
* In `Proofs/DecoratedLatticeProofs/ChainThetaLiftsAdjointOfCuspRapidDecay.lean`, `GlobalTheory.ChainTw.upAdjQ_of_cuspRapidDecay` takes the named cusp rapid decay proposition as a hypothesis. The body uses the actual kernel `thetaKO`, conjugates one inner integral, exchanges the two integrals and uses the defining evaluation identity of the opposite lift. This is an inner-product adjoint identity. An adjunction between functors would need separate categorical data.
* Compare the shorter edition's `Data.chainCombination_eq_sum`: the proof establishes trivial class automorphisms at the selected levels below the chain length before applying the class-sum expansion. Inserting a nontrivial stabilizer denominator at each of these steps would change the formula. Its finite square-law lemma `sum_eq_nextDatum` uses group **orders** on the two sides and averaging over the free block in `nextDatum`. Track these normalizations individually.

These are selected source and proof-body inspections. Equivalence of the two developments and a rebuild of either GRH proof remain unverified here.

## Finite square on the smallest field with two nonempty blocks

At the pinned shorter-edition revision, read `New.AreMatched` in [PartnerAlgebra.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean) and `New.Exchange.SquareLaw` in [SquareLaw.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean). Take the full ring of two elements, two one-dimensional blocks in their standard order, and trivial determinant character. A right test function sees the first column $v=(a,c)$ of an invertible matrix. A left test function sees the last row of its inverse, $(c,a)$, since the determinant is one in this field. Each of the three nonzero columns occurs twice among six group elements. Both tests vanish at the zero vector, and their three free values must match under coordinate swap.

```pycon
>>> from itertools import product
>>> from collections import Counter
>>> gl = [(a,b,c,d) for a,b,c,d in product(range(2), repeat=4) if (a*d-b*c)%2]
>>> incidences = Counter(((a,c),(c,a)) for a,b,c,d in gl)
>>> len(gl), sorted(incidences.values())
(6, [2, 2, 2])
>>> from fractions import Fraction as F
>>> scalar = F(3, 2)
>>> left = {(0,0): 17, (0,1): 2, (1,0): 3, (1,1): 5}
>>> right = {v: scalar*left[row] for v,row in incidences}
>>> right[(0,0)] = -4
>>> def evaluations(selected):
...     lhs = sum(value for v,value in right.items() if v == selected)
...     rhs = sum(value for row,value in left.items() if row == selected[::-1])
...     return lhs, scalar*rhs
>>> all(a == b for a,b in (evaluations(v) for v,row in incidences))
True

```

These three delta tests span the entire matched test space over the complexes. Covariance on each side is automatic because each one-dimensional general linear group is trivial. The scalar was chosen for this finite model. Values at zero are unconstrained: changing either leaves the square law true. This is a finite instance of the stated predicate, obtained without identifying its two arrays with automorphic lifts. For this predicate the sum is over matrix values, each once. Summing over group representatives would introduce the fiber size two. In the separate `nextDatum` construction the denominator is the cardinality of a free rectangular matrix block. For a one-by-one free block over this field it is two. That agreement of numbers has different counting proofs and does not permit replacing the normalization in one formula by the other.

## Lattice comparison

The Gaussian mass equality criterion and the projected-fiber proof are already in Claim 1.3.1 of Stephens-Davidowitz's thesis. The formal-series calculation in [CLIV](theta-fibers.md) gives an explicit least discrepancy and rules out a coefficientwise inequality. [Original thesis, printed pp. 18–19](https://cs.nyu.edu/media/publications/stephens-davidowitz_noah.pdf).

## Weighted composition and the three-block square

[CLV](weighted-kernels.md) constructs two exact paths for an involution with a fixed orbit and a free orbit. [The three-block calculation](theta-square-blocks.md) specializes the finite predicate and the proof of sum_eq_nextDatum with all block dimensions one. Its factor six counts ordered bases and its denominator two averages a free scalar block. The test data and scalar in this example are constructed locally.

For the categorical interpretation of stabilizer weights, Baez, Hoffnung and Walker describe degroupoidification of spans, with weak pullbacks carrying a specified isomorphism at the middle object. This is relevant prior art for turning actual groupoid correspondences into operators. A freely specified rational matrix, in particular one with negative entries, does not itself specify a groupoid span. [Higher-Dimensional Algebra VII: Groupoidification](https://www.tac.mta.ca/tac/volumes/24/18/24-18abs.html)

## Finite action spans

Baez, Hoffnung and Walker, *Higher-Dimensional Algebra VII: Groupoidification*, section 2 and Theorem 36, Lemmas 42 and 44, specify the weak pullback, operator normalization, identity and composition. Inspected PDF SHA-256: `bd9f1aa1d9d7a50e7556ee267bf7bebc86c3868dfe7775fb5390f4579a63a79f`. [Primary source](https://math.ucr.edu/home/baez/hda7.pdf). [CLVI](action-spans.md) reconstructs the finite-action counting proof and compares the explicit composite with CLV's weighted kernel product. No realization as an automorphic lift is assumed.

[Finite Fourier boundary case](theta-fourier-boundary.md) reconstructs the primitivity check, shapes, positive trace pairing, conjugation and constant for an explicit input to the pinned Fourier square theorem. The binary fixture fails its multiplicative-character premise.

## Positive-block Fourier square

[CLVII](ternary-fourier.md) sets both block sizes to one over the three-element field. The links below pin the shorter edition at `72fead102f663d5c7a407964a13dc0cf9d977207`. The finite statement and its proof were inspected in the checkout.

* [PartnerAlgebra.lean, lines 66–85](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean#L66-L85) specifies the submatrices of an invertible matrix and its inverse, support and the determinant factor in `New.AreMatched`.
* [FiniteFourier.lean, lines 84–116](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Analysis/FiniteFourier.lean#L84-L116) fixes the unscaled positive trace pairing, multiplicative primitivity and orthogonality.
* [SquareLaw.lean, lines 53–87](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean#L53-L87) fixes the two covariances, quantification over matched tests, `nextDatum` and `swapFirstTwo`.
* [Lines 394–464](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean#L394-L464) first reduce the transformed datum by orthogonality. They evaluate the remaining corner by a determinant Gauss sum and multiply by the size of the free block. [Lines 477–505](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean#L477-L505) apply `SquareLaw.sum_eq_nextDatum`, cancel equal group orders and invert that scalar in `New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`.

The oriented-plane parameterization, explicit scalar, failure of the fixed-chart converse and integer Smith computations in CLVII are independent finite calculations. For related arithmetic background, Künzer and Weber, [*On the cyclotomic Dedekind embedding and the cyclic Wedderburn embedding*](https://pnp.mathematik.uni-stuttgart.de/lexmath/kuenzer/dedekind.pdf), introduction and sections 3 and 5, study cyclic group rings and integral character evaluations. Our compact map after pairing conjugates evaluates the group ring of the **noncyclic** group of order nine at the trivial character and four representatives. The cyclic result alone does not supply the two integer Smith lists here. Prior-art review for broader generalizations remains open.

## Grassmann code comparison

[CLVIII](ternary-charts.md) identifies the kernel of all compact tests modulo three with the code of evaluations of linear functionals on the Plücker representatives. See Ghorpade and Singh, [*Minimum Distance and the Minimum Weight Codewords of Schubert Codes*](https://arxiv.org/pdf/1609.08265), introduction, equation (1) on p. 1 and the exterior description on p. 3. Their wedge pairing identifies these functionals with bivectors in dimension four. Our representatives are fixed by the first nonzero minor. Beelen and Singh, [*Geometry of Grassmannian and decoding Grassmann codes*](https://backend.orbit.dtu.dk/ws/portalfiles/portal/247786831/Geometry_of_Grassmannian_and_decoding_Grassmann_code.pdf), Theorem 2.7 and the introduction, discuss the role of collinear triples as minimum-weight parity checks. The four signed sums in CLVIII reduce to checks on such triples. The code and the use of collinear triples have prior art. A literature assessment of the specific affine chart covering and lifted integer row lattices remains open.

## Where the Fourier square enters the chain

The following proof-body trace uses the same [shorter-edition commit](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New) as CLVII.

1. [ChainNorms.lean, lines 258–301](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean#L258-L301) constructs `New.Data.exists_squareLaw_triangleReversedLift`. The two functions are scalar evaluations of composites on point data split by columns or rows. The square constant is $\kappa/c(\vartheta)$ with $c(\vartheta)\ne0$. The proof invokes `one_square_identity_of_isEdgeFamily`, discharges rank, sign, range, weight and character conditions, and uses the empty product of L-values for equal middle ranks.
2. [Lines 312–369](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean#L312-L369) prove `New.Data.exists_triangleLift_triangleReversedLift_comm` for the twisted triangle, $i+n+1\lt m$ and the two `IsReversedPair` conditions. The proof chooses the inverse tame character, uses both primitivity lemmas and calls the finite Fourier square at `D.Y n` and `Fin D.t`. Substitution of an inner product against an arbitrary test form and expansion of the reversed lifts in point data give equality of pairings. The resulting factor is $\gamma(\vartheta)\kappa/c(\vartheta)$. Only the first factor is the finite Fourier constant. The conclusion controls absolute value up to a norm power.
3. [AdmissibleData.lean, lines 107–120](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L107-L120) assumes $r=3^{e+1}$. [Lines 199–203](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L199-L203) define $t=5r$. The [block recursion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LabelsAndIndexTypes.lean#L177-L194) and [`Y` and `card_rowIndex`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LabelsAndIndexTypes.lean#L263-L280) give $|Y_n|=r+nt$. Thus $t\ge15$, and the exponent of the residue-ring cardinality in the inverse squared modulus of the **finite** factor is

```math
t(t+2|Y_n|)=5r^2(7+10n).
```

In particular the singleton fixture cannot be admissible chain data. The [local Lean model](../lean/TernaryCharts.lean) checks only the algebraic substitution and the obstruction $5r\ne1$. No upstream proof was imported or rebuilt for this calculation.

## Matrix Gauss sums and the residue ring

[CLIX](matrix-gauss.md) evaluates the corner at the identity. Li and Hu, [*Gauss sums over some matrix groups*](https://arxiv.org/pdf/1105.4513v1), equation (2.1) and Theorem 2.1, give the finite field formula. Their dot product uses the transpose of our frequency. This preserves rank and determinant. Hu, He, Meng and Li, [*Gauss sums of some matrix groups over Z/nZ*](https://arxiv.org/pdf/1805.09729v2), Theorem 3.1, equation (21) and proof (22)–(26), cover the primitive additive case on integer residue rings. Both papers use triangular averaging. The argument in CLIX averages only the unitriangular subgroup and works over a finite commutative ring with primitive additive character. This is a reconstruction with no priority claim.

Here is the dependency chain at the shorter-edition pin.

* [FiniteFourier.lean, lines 84–116](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Analysis/FiniteFourier.lean#L84-L116) sets the positive pairing. [Lines 150–262](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Analysis/FiniteFourier.lean#L150-L262) prove `Exchange.matrixFourier_eq_inv_det_mul` by change of variables, then `star_matrixFourier_det_mul` by inversion. In `exists_matrixFourier_eq_mul_inv_det` the witness is the determinant-character transform at the identity. It works simultaneously for every left-covariant function on the square corner. The factorization in CLIX computes that witness.
* [SquareLaw.lean, lines 421–464](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean#L421-L464) inserts the corner witness and counts the remaining rectangular block. [Lines 477–505](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean#L477-L505) cancel equal group orders and take the reciprocal.
* [PathData.lean, lines 78–99](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/PathData.lean#L78-L99) specializes the false triangle to `twistModulus ϑ 1`. The true grid has chosen exponent `D.natB`. A squarefree decomposition for it would require extra evidence. For the false grid see [LevelModulus.lean, lines 88–90](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Algebra/LevelModulus.lean#L88-L90) for the product and [lines 126–142](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Algebra/LevelModulus.lean#L126-L142) for joint injectivity of reductions at distinct places. [Moduli.lean, lines 39–48](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/Moduli.lean#L39-L48) computes the cardinality at exponent one as the product of chosen norms times `ϑ.normQ`. Distinct places can have the same residual characteristic. Residue fields can have degree greater than one.
* [TameModulus.lean, lines 307–329](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/TameModulus.lean#L307-L329) defines the product character and `Exchange.IsTameFor`, including the global weight and exact support of its nontrivial local characters. [Moduli.lean, lines 325–359](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/Moduli.lean#L325-L359) proves `isPrimitiveMulChar_of_isTameFor` by isolating one nonzero residue and prescribing a unit there.
* [DualPair/Defs.lean, lines 566–594](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean#L566-L594) specifies `Modulus.primAddChar_reduction` by evaluating `selfDualAddChar E` on the integral adele multiplied by the inverse modulus generator. Recovering a local phase requires restricting this character to the corresponding additive summand. Primitivity alone does not prescribe frequency one.
* [ChainNorms.lean, lines 333–351](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean#L333-L351) takes the **inverse** of the character of the product of the quotient-pair tame part and the twist tame part to power `n + 1`. Both primitivity proofs are inputs. It combines the reciprocal finite factor with the exchange factor as [above](#where-the-fourier-square-enters-the-chain).

These source statements and proof bodies were read at the indicated commit. The tests use separately specified prime-field characters. No upstream rebuild or evaluation of a particular global twist is claimed.

## Valuations and cyclotomic symmetry

* [David Blanchard Chandler, *The Smith Normal Forms of Designs with Classical Parameters*](https://cage.ugent.be/geometry/Theses/8/dchandler.pdf#page=31), University of Delaware, 2004. Section 2.5.4, Definition 2.5.4 and Theorem 2.5.5 use the Teichmüller lift and the **negative** character exponent. The leading term of the Gauss sum has uniformizer exponent equal to the sum of the base prime digits. The local proof on the following pages uses splitting of the additive character. [CLX](gauss-domains.md) reconstructs the prime-field case by a binomial expansion, with an explicit translation from the least primitive root convention. This is classical Stickelberger theory. The dissertation applies Gauss sums to other Smith computations. Its design incidence matrices are different from our coefficient ideals.
* Daniel R. Grayson, [*Reduction theory using semistability*](https://pazuki.perso.math.cnrs.fr/index_fichiers/grayson1.pdf#page=12), Commentarii Mathematici Helvetici 59 (1984), Theorem 1.18, Definitions 1.19–1.20, Remark 1.21 and Observation 1.22. The uniqueness of the sublattices at polygon vertices makes the filtration invariant under isometries. Observation 1.22 explicitly uses the irreducible symmetry of a cyclotomic lattice. In CLX the same root action preserves each integral ideal with the trace metric. Using the coordinate dot product would require a new isometry check.

The [squarefree residue trace](#matrix-gauss-sums-and-the-residue-ring) motivates allowing repeated rational primes. The local comparisons in CLX concern finite products of prime fields with independently specified characters. The digit-sum formula points to an extension-field test. It gives valuations after choosing a compatible embedding, and does not determine the phase.
