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

## Extension fields and the prime-field lemma

[CLXI](nine-fourier.md) separates three statements with different hypotheses.

1. Keith Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf#page=3), Theorem 3.1 and proof on pp. 3–4. The Hasse–Davenport **lifting** formula uses norm and trace, with a minus sign on both the lifted sum and the base sum before exponentiation. The proof compares coefficients using an Euler product. CLXI gives a separate degree-two derivation by counting quadratic fibers.
2. The [digit-sum congruence](#valuations-and-cyclotomic-symmetry) applies to general finite fields. CLXI independently evaluates both primes over three in the chosen field of coefficients. Its failure of fractional valuation labels in degree two concerns an attempted generalization of the next item.
3. [Lib/Cyclotomic/Stickelberger.lean, lines 132–194](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean#L132-L194) proves `New.OddPart.stickelberger` over a **prime field**, with primitive additive character, primitive character family indexed by a cyclic group of order prime to the characteristic, and a chosen place over that characteristic. Inertia fixes a quotient of Gauss sums, making its order integral. This gives additivity modulo integers. Positivity for nontrivial characters and the complementary product of order one give the fractional representatives and injectivity. CLXI shows exactly which inference fails for the full character group over nine elements.

[Lines 196–231](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean#L196-L231) concern a **distribution** identity up to a root of unity, via Kronecker's criterion. [Lines 331–354](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Stickelberger.lean#L331-L354) build the Jacobi family from prime-field Gauss quotients using this valuation labeling. [DerivativeCocycles.lean, lines 974–1000](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean#L974-L1000) invokes that family in `exists_isKolyvaginSystem`. This is a separate use of Gauss sums from the determinant-character Fourier square. It does not supply an extension-field lifting theorem for that square.

## A gauge bound for combinations of chains

For the next comparison see [ChainValuation.lean, lines 207–237](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean#L207-L237). In `gaugeLe_chainCombination` joint level invariance permits expansion into a sum over classes and supported translations. Each individual product is bounded using the local `raises` hypotheses. Integral scalar weights and the ultrametric inequality bound both finite sums by the same upper bound. [Lines 238–266](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean#L238-L266) give `IsWeakChainDatum.gaugeLe_chain` by transporting invariance through the tensor of equivariant maps and imposing coprimality with the twist norm. The bound assumes source gauge at most one. It bounds the endpoint gauge by the product of the step bounds. It gives neither equality nor an assertion about every intermediate integral source. A rational matrix model can examine those two gaps without identifying a coordinate gauge with the upstream Weyl lattice.

## Three applications of the gauge bound

[CLXII](chain-gauge.md) uses the ordinary supremum and operator norms on rational coordinates at a prime. For conventions see Avinash Kulkarni, [*Solving p-adic polynomial systems via iterative eigenvector algorithms*](https://arxiv.org/pdf/1907.03740v1#page=2), Definitions 2.1 and 2.2. The elementary maximum-entry proof, residue tests and simultaneous Smith calculation in the chapter are self-contained.

**What the upstream gauge measures.** All source links in this section use `72fead102f663d5c7a407964a13dc0cf9d977207`. [SmoothAlgebraicForms.lean, lines 121–128](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean#L121-L128) defines `weylGauge` by applying the weight representation of the inverse point after the prescribed embeddings. [PAdicGauge.lean, lines 151–168](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean#L151-L168) gives the unit test at integral points, the ultrametric sum bound and `GaugeLe`, quantified over all points with the specified right shift. [ThetaLiftGauge.lean, lines 69–85](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean#L69-L85) defines `New.Kernel.raises` for all pairs of points and vectors. Its bound is truncated below by zero.

**How a product becomes a sum.** [LiftChains.lean, lines 281–315](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean#L281-L315) supplies `kernelProduct_induction` and `apply_kernelProduct_le_prod_mul`. [ChainValuation.lean, lines 148–166](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean#L148-L166) expands jointly invariant data as a plain class sum. Its proof supplies the freeness of the levels and uses the source form's level property. The [two gauge lemmas](#a-gauge-bound-for-combinations-of-chains) then apply. The following uses have different assumptions.

1. [LocalDivisibility.lean, lines 146–181](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L146-L181). `IsWeakChainDatum.gaugeLe_restrictedChain_of_mem_raises` assumes a prime coprime to the twist norm and different from `D.N`, the given step bounds at identity and an integral source. It applies the identity transformation on data, then restricts. With the prime also different from `P.d`, `gaugeLe_restrictedChain_one` gets exponent zero because the standard datum's norm ratio is one. [Lines 183–216](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L183-L216) instead use `IsSmallNonsplit` and the lower bound on divisibility to obtain the gauge exponent `m * collisionSum + loss - gain` at the empty marking.
2. [ValuationAtLevel.lean, lines 488–503](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean#L488-L503) bounds each direct lift at the level prime using consecutive `diagPointN` shifts. [Lines 516–560](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean#L516-L560) prove `gaugeLe_compositeLift_at_N` for a chain datum and a ramified source with the specified `upIntegralForms` condition. Passing to direct lifts starts from an integral transformed source and costs a scalar of exponent at most `m f b`. The direct steps contribute at most another `m f b`. The shifted restriction cancels its own normalizing division. The conclusion has gauge bound `N^(2 m f b)`.
3. [MarkedPrimes.lean, lines 54–70](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L54-L70) imposes disjointness from the conjugate, exceptionality, induction by the selected places and a small nonsplit prime. [ValuationAtNonSplitPrimes.lean, lines 975–1027](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean#L975-L1027) proves `IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` for such a mark, with coprimality to the twist norm and an integral source. One copy of the product of scaled Hecke operators moves into each lift datum. The proof checks commutation, the lift identity and the new local bound, then applies the weak chain and restriction lemmas. Each summand of the exponent is the marked cardinality times `transferExponent` plus [`liftLoss`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean#L55-L61), which includes a low-column count and subtracts a divisibility bound.

These are readings of source statements and proof bodies. The rational coordinate model implements none of the adelic changes of lattice, joint invariance, level freeness or Hecke transfer. Its cancellation examples do not assert slack in any particular upstream estimate.

## Shared lattices and rank-one products

[CLXIII](path-lattices.md) uses the following prior art. The tests and the local sublattice calculation were developed independently here. No claim of priority follows.

* Richard M. Karp, [*A characterization of the minimum cycle mean in a digraph*](https://doi.org/10.1016/0012-365X(78)90011-0), Discrete Mathematics 23 (1978), 309–311. Negating the weights interchanges minimum and maximum. The example code uses direct bounded walk lengths, without implementing Karp's faster algorithm.
* Sergei Sergeev, Hans Schneider and Peter Butkovič, [*On visualisation scaling, subeigenvectors and Kleene stars in max algebra*](https://arxiv.org/pdf/0808.1992#page=4), Theorem 2.2(1) and Proposition 2.5. Exponentiating adjusted weights converts addition to multiplication, and absent arcs to zeros. The bounded walk closure used here is the additive form of the finite Kleene star. The entrance floors supply the starting values.
* Amir Ali Ahmadi and Pablo A. Parrilo, [*Joint Spectral Radius of Rank One Matrices and the Maximum Cycle Mean Problem*](https://www.mit.edu/~parrilo/pubs/files/AhmadiParrilo-Joint%20spectral%20radius%20of%20rank%20one%20matrices%20and%20the%20maximum%20cycle%20mean%20problem.pdf), Theorem 2.2 and Section II.A, 51st IEEE Conference on Decision and Control (2012). The key comparison is the factorization of products into scalar row-column pairings around a cycle. In our problem, every entrance column pairs with every exit row of its own path to form an endomorphism. This freedom lets us maximize each intervening scalar independently and collapse the graph to one vertex per active path.
* Emmanuel Breuillard, [*On the joint spectral radius*](https://arxiv.org/pdf/2103.09089#page=11), Lemma 13. Its norm-attainment statement for positive radius assumes a value group containing all positive reals. Rational local lattices have integer exponents. The half-integral example in CLXIII explains the rounding needed for that restricted question.

Before treating the largest sublattice formula or finite word cutoff as a publication candidate, compare work on invariant lattices over discrete valuation rings, orders generated by matrix families, joint spectral radii and maximal invariant sets. The general rank-one cycle idea already appears in the literature.

## The prescribed shift at the level prime

At the same GRH source pin `72fead102f663d5c7a407964a13dc0cf9d977207`, [SetupAtLevel.lean, lines 46–86](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean#L46-L86) establishes the split level and defines `diagPoint`, `diagPointN`, `dualPointN` and `conjEmbedGL`. On the selected non-induced places dividing the chosen element above the level prime, the diagonal changes the last coordinate by the prime. At other places of that split level it is the identity. Conjugation reads a matrix in the resulting lattice basis. This explains the shape of the plane example in [CLXIII](path-lattices.md). The example allows all rational bases.

[ChainValuation.lean, lines 288–345](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean#L288-L345) proves `GaugeLe.restrictToY_of_diag` under a specified diagonal identity at every weight embedding. The branching matrix has integral entries. Its intertwining relation produces a scalar whose absolute value agrees with the restriction normalization by a place-by-place calculation. These two steps preserve the bound after restriction. [ValuationAtLevel.lean, lines 542–557](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean#L542-L557) actually invokes the result after bounding the direct chain. The prescribed shift is part of that proof. Varying a middle basis in a matrix model supplies neither the diagonal identity nor an admissible replacement for the shift.

## The planar line with local constraints

* Pauli Rikula, [*Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains*, certXiv v2, page 7](https://certxiv.org/pdf/certxiv%3A2612.00067v2.pdf#page=7), Corollary 5.3. See also the [unchanged TeX source at the base commit](https://github.com/kummahiih/python-lattice-filtration-equations/blob/de7315c797bf1ec37d82ef481fd9c42f57ed462f/paper/arithmetic-flag-control-v2.tex#L268-L276). The corollary gives the geometric minimum and counts all realizations using the line multiplier. [CXLVI](arithmetic-flag-control.md) supplies the existing implementation. [CLXIV](one-prime-flags.md) applies that result in the induced metric and then tests invariance of the resulting subgroup under local operators.
* Tobias Rossmann, [*Computing local zeta functions of groups, algebras, and modules*, Section 2.2, page 5](https://arxiv.org/pdf/1602.00919#page=5), explains submodule zeta functions for a family of endomorphisms. That theory counts finite-index invariant submodules. Our question also fixes a metric and a rational line and requires it to occur as a proper canonical stage. The definitions overlap on the invariance condition. Further work on invariant lattices, local orders and arithmetic flags is needed before assessing priority.
* The [prescribed shift](#the-prescribed-shift-at-the-level-prime) shows a different use of integral structures in the upstream argument. There is no free choice of a metric line in the cited branching calculation. The restriction to full local lattices with signed integer exponents is an assumption of our finite model.

## Simultaneous bounds and gaps

[CLXV](simultaneous-flags.md) uses [the published planar counting formula](#the-planar-line-with-local-constraints) and the [rank-one operator comparison](#shared-lattices-and-rank-one-products). Passing from the local lattice bases to their intersection is the elementary Chinese remainder theorem. The divisor reduction and the all-prime obstruction in the ternary example are direct arguments in the chapter.

Thomas R. Hagedorn, [*Computation of Jacobsthal's function h(n) for n below 50*](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=1), Mathematics of Computation 78 (2009), 1073–1087, opening definition on page 1073. The length in the definition counts consecutive integers including a passing integer. The number of rejected indices can therefore be smaller by one. The values for 6 and 30 are checked here over complete periods. The chapter uses no asymptotic estimate. When a local precision is positive, coprimality is sufficient but can be stronger than the actual constraint.

The interpretation of the Gauss example depends on the exact [finite character conventions](#matrix-gauss-sums-and-the-residue-ring) and [trace metric](#valuations-and-cyclotomic-symmetry). The basis belongs to the power coordinates of the third cyclotomic field. This comparison carries no claim of invariance of a global theta kernel under arbitrary changes of coefficient lattice.

## Invariant lattices in the ternary case

Yassine El Maazouz, Gabriele Nebe and Mima Stanojkovski, [*Bolytrope Orders*, Theorem 5.2, pages 8–9](https://arxiv.org/pdf/2111.11244#page=8), describe a ball order by matrices that are scalar modulo a power of the uniformizer and identify its invariant lattice classes with the corresponding ball. The proof uses the endomorphism ring of a lattice and its reduction modulo that power. See also their definition of an order on page 2. A family of endomorphisms need not generate a full order in general.

In the [ternary computation](all-prime-flags.md#5-deriving-the-two-gauss-thresholds) the scaled outer products, in the basis given by multiplication by the Gauss sum, are all four matrix units multiplied by the same nonzero integer up to sign. Over the local integers at a prime they generate, with the identity, the scalar matrices plus that integer times the full matrix ring. After completion this is exactly the ball order of radius the valuation of the integer. Integrality of rational matrix entries at a prime is unchanged by passing to the completion. The chapter gives a direct Smith comparison. The ball describes homothety classes. Choosing an actual sublattice of a specified plane and computing its shortest canonical direction in the trace metric imposes further conditions.

The [cycle criterion](#shared-lattices-and-rank-one-products), [published planar formula](#the-planar-line-with-local-constraints) and [simultaneous-prime descent](simultaneous-flags.md#3-a-determinant-test-and-a-descent-argument) are the other mathematical inputs. The content calculation packages the scalar inequalities across primes. Priority of this combination has not been established.

## From a local chain bound to a global normalization

[CLXVII](chain-minors.md) uses the sign convention of CLXII. The following locators refer to the shorter grh-lean edition at `72fead102f663d5c7a407964a13dc0cf9d977207`. This is a reading of selected proof bodies. The numbers in the rational example are independent of the upstream parameters.

1. [LocalDivisibility.lean, lines 494–526](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L494-L526), `New.Data.exists_err_gaugeLe_compositeLift`. The proof takes `allowedLoss`, intersects a local module with the integral ramified source, and pulls back the colength condition. At a fixed place the same submodule works for every chain datum with twist modulus coprime to the prime. The bound is the prime raised to error minus gain. The exponent in the colength bound is at most the error times the dimension of the source. These are simultaneous requirements.
2. [ShortAndEnough.lean, lines 74–106](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L74-L106) and [127–193](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L127-L193). The exponent is the **floor** of gain minus error. The rational `invGainFactor` multiplies prime powers with the **negative** of this exponent over small nonsplit primes together with the level prime. At other primes both gain and error vanish. `norm_invGainFactor` uses coprimality to isolate one prime. `log_invGainFactor_le` bounds the real cost of rounding using the error sum and the sum of logs. `normalizedPoincare` also includes the inverse seesaw constant, group order, projection and translate.
3. [Lines 304–379](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L304-L379). A seesaw identity represents the lower chain with a suitable datum. Scaling the gauge and applying the good projection makes the translated forms integral on the submodule. The proof transfers the colength, uses the dimension comparison with the ramified source, and sums over translates to get `indexLe_normalizedPoincare`. This bounds a correction determinant. It does not assert an optimal intermediate lattice.
4. [ArchimedeanSize.lean, lines 436–447](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L436-L447) reduces the untwisted composite to a weak datum and applies the restricted chain estimate. [ShortAndEnough.lean, lines 254–286](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L254-L286) uses the resulting squared Weyl norm bound for each conjugate, adds the cost of the projected translate and uses **twice** the logarithm of the rational normalizing factor to cancel the gains up to the displayed errors.
5. [MainInequality.lean, lines 87–141](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L141). The proof chooses independent images spanning the selected translates, applies Hadamard to the conjugate norms, bounds their index and invokes `integral_forms_long`. The comparison uses nonnegativity of the main amount and an upper bound on the number of chosen forms. This joins a separate lower-bound argument. It does not apply the rational product formula directly to a kernel entry.

**Classical inputs.** Keith Conrad, [*The Local-Global Principle*, Lemma 6.1, p. 8](https://kconrad.math.uconn.edu/blurbs/gradnumthy/localglobal.pdf#page=8), gives the rational product formula. Richard P. Stanley, [*Smith Normal Form in Combinatorics*, Theorem 2.4, p. 3](https://math.mit.edu/~rstan/papers/snf_survey.pdf#page=3), identifies products of invariant factors with gcds of minors. Apply it to the primitive integral matrix. The [cycle calculation](#shared-lattices-and-rank-one-products) supplies the optimization input. The five factors in the example are a bookkeeping identity built from these facts.

## Signed heights and completion

[CLXVIII](auxiliary-heights.md) reconstructs the rational case. These locators refer to selected statements and proof bodies in lsernau/grh-lean at `72fead102f663d5c7a407964a13dc0cf9d977207`. The local Lean build covers a separate elementary model.

1. [Heights.lean, lines 29–68](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L29-L68). `New.PrimePadicIso` packages a prime and a field isomorphism. `New.HeightLe` uses one nonzero complex multiplier, a signed real budget for all its complex conjugates and nonnegative local budgets uniform in the isomorphism at a prime. The sum constraint holds for every finite set of primes. [Lines 77–171](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L77-L171) include comparison by local norm, inverse constants, products and powers. In [175–230](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L175-L230), `HeightLe.nonneg_of_one` deduces algebraicity of the multiplier from the uniform 2-adic estimate, bounds its field norm using products of conjugates and applies `log_product_formula` to a rational number. `neg_le_of_norm_map_le` uses this with the inverse constant. These lemmas justify the exact rational minimum in Section 2, including the comparison against complex witnesses.
2. [TwistedLattice.lean, lines 109–164](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L109-L164). `integralVectors` intersects inverse images over all allowed twists. In `IndexLe` the matrix may depend on the place but must work for all those twists. [Lines 269–342](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L269-L342) bound the logarithm of **squared** covolume. A field automorphism need not commute with complex conjugation. `map_inner_lift_one` uses the automorphism and its conjugate on different sides of the pairing. `CovolumeLe.norm_map_det_gram_le` applies the determinant Cauchy–Schwarz inequality to this mixed pairing. `CovolumeLe.sumElim` uses Fischer and Hadamard.
3. [Lines 353–464](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L353-L464). `volume` squares the norm determinant. Injectivity gives nonvanishing. `exists_matrix_elim_mem_lattice` joins the original correction with a scalar block on the auxiliary columns. `norm_pow_mul_det_gram_le` uses the two corrections at a place and its conjugate, with **the same selected twist**. Both places lie over the same prime, and the original corrections work for every allowed twist. This is why the index cost appears twice in `heightLe_pow_mul_det_gram`.
4. [Lines 466–508](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L466-L508). `covolume_add_index_nonneg` needs an independent completed basis of full dimension, injective lifts and nonzero auxiliary scalars. It factors the trivial Gram determinant into the scaled twisted Gram determinant, the inverse squared scalar raised to the auxiliary count and the trivial-to-twisted volume ratio. The height bound and the bound for all conjugates then apply to the **same nonzero determinant**.
5. [IntegralTargetForms.lean, lines 90–116](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L90-L116) identifies admissibility with coprimality to the twist modulus, uses trivial stabilizers at the last level for the coordinate norm and identifies the volume with `chainDeterminant`. The lower chain restricted to the target subtype is injective.
6. [LongForms.lean, lines 43–129](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L43-L129). `exists_span_isAuxiliaryForm_eq_top` uses the good projection of a spanning family of short lifts and a scalar normalized by its trivial-twist value. The norm formula contains a modulus power and turn ratios. [Lines 139–204](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L139-L204) supply a regular family and factor the **inverse** chain ratio. The product of single-lift ratios has an additional inverse scalar raised to the target dimension, involving pairwise quotient ratios. The proof bounds these factors separately for the same family. Modulus powers cost nothing by coprimality.
7. [Lines 214–248](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L214-L248). `New.Data.integral_forms_long` assumes independent forms of cardinality at least $(1-4/b^2)d$ for target dimension $d$. It extends them to a basis from the auxiliary span. Each added column costs $2x_1^2 b^2+b$ in the logarithmic estimate. `mul_completion_cost_le` bounds the total completion cost by $db$. The chain volume term contributes $d(b+fa\log^4 b-\mathrm{mainAmount})$. Absorbing the two $db$ terms yields $d(\mathrm{mainAmount}-3fa\log^4 b)\le c+2\delta$. [MainInequality.lean, lines 87–141](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L141) combines this with the [upper estimates](#from-a-local-chain-bound-to-a-global-normalization) in `New.star_inequality`. The rational experiments bypass the construction of regular families, the integral-form estimates and the analytic bounds on Hecke values.

## Two routes to the chain determinant

[CLXIX](chain-volumes.md) multiplies the volume changes on successive images. [CLXX](determinant-transfer.md) compares a chain with separate maps on spaces of the same dimension. The second calculation models an implication in the shorter grh-lean edition at `72fead102f663d5c7a407964a13dc0cf9d977207`. The following is a reading of selected proof bodies. Neither experiment rebuilds that development.

```mermaid
flowchart TD
    H["Traces on good forms"] --> P["Characteristic polynomials"]
    H --> D["Equal dimensions"]
    H --> M["Joint multiplicities"]
    P --> R["Equal Rallis determinants"]
    E["Common Hecke operator"] --> R
    R --> S["Single lift determinants"]
    D --> S
    A["Single lift Gram formula"] --> S
    T["Exchange on the triangle"] --> C["Chain Gram formula"]
    S --> F["Determinant ratio"]
    C --> F
    F --> L["Height bound"]
```

### The single maps

1. [NormOfChain.lean, lines 60–112](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L60-L112). `New.normDet_sq_eq_pow_mul_det` identifies the metric adjoint product from an inner product identity and takes its determinant. `liftDeterminant` uses the single lift restricted to good forms on $W_j$ with the $j$-th power of the twist. `chainDeterminant` uses the lower chain restricted to target forms on $Y_0$. Positivity comes from two separate injectivity results. These definitions alone do not identify the good forms on $W_j$ with an intermediate image.
2. [AdjointThetaLift.lean, lines 1012–1022](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Norms/AdjointThetaLift.lean#L1012-L1022). `exists_adjoint_singleLift_comp_eq` identifies the single lift's adjoint product using uniqueness of the sum in the inner product formula. Its scalar is a nonzero constant for the index times `twistFactor`. The remaining operator is `rallisOperator`.
3. [EqualMultiplicities.lean, lines 211–292](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean#L211-L292). Under the parameter gap hypotheses for both signatures, `trace_heckeOnGood_eq` sums the trace identities with label idempotents. The argument for each label uses a primitive polynomial at a chosen place and cuspidality of a test function there. Applying trace equality to all powers of the same Hecke element gives equality of characteristic polynomials, then determinants. [Lines 404–408](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean#L404-L408) take the identity to compare dimensions.
4. [LineDeterminant.lean, lines 70–165](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/LineDeterminant.lean#L70-L165). `charpoly_eq_of_trace_pow_eq` assumes all nonnegative powers, including power zero. The proof compares traces on generalized eigenspaces using independence of exponential sequences on a finite union of spectra. Setting the commuting operator to the identity recovers dimensions and hence root multiplicities. Our finite calculation instead starts with a known common dimension and uses Newton's identities.
5. [EqualMultiplicities.lean, lines 153–209](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean#L153-L209) and [300–344](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean#L300-L344). One Hecke element must represent the Rallis operators on **both** spaces. The paired matrix coefficients of each term lie in an image of finite dimension. This image is closed, so it contains the supplied convergent sum. Restriction then gives `det_rallisOnGood_eq`. [NormOfChain.lean, lines 122–143](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L122-L143) uses this determinant equality and the dimension equality to express each single determinant using an operator on the target forms.
6. [EqualMultiplicities.lean, lines 346–394](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean#L346-L394). The stronger `finrank_goodForms_inf_eigenPart_eq` uses the trace of a projector that works on the finite union of the two systems of labels. It is a separate consequence of trace equality. Comparing the polynomials of individual operators in isolation would miss joint multiplicities.

### The chain and the ratio

1. [TriangleNorms.lean, lines 442–495](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/TriangleNorms.lean#L442-L495). `IsTriangle.exists_inner_weightedChain_eq` assumes nonzero weights, triangle and square-modulus hypotheses and first-arrow inner product formulas. Induction moves to a shorter row, uses the adjoint and range hypotheses and prepends the first operator to the ordered product. The crossed squares supply pair factors.
2. [NormOfChain.lean, lines 158–246](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L158-L246). The first-arrow series are compared with the Rallis operators divided by a matrix cardinality. The triangle argument gives the weighted Gram identity. The last level index, Weyl dimension and Gram normalization cancel the general linear group orders and isolate the common twist factor to the chain length. [Lines 303–342](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L303-L342) pass to the adjoint product. If the scalar at the trivial twist vanishes, injectivity forces the target space to vanish. The finite code works in positive dimension.
3. [Lines 352–428](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L352-L428). Determinants of the Rallis operators and common twist factors cancel in comparing the chain to the separate maps. A scalar on the Gram operator contributes its **target-dimension** power. Taking norms and dividing by the trivial-twist expression removes the constant. The surviving scalar is a power of the modulus norm times pairwise quotient ratios. The theorem includes positivity. This comparison uses powers of the twist with the same modulus.
4. [LongForms.lean, lines 139–204](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L139-L204) reverses the ratio for the lower bound. One regular family gives the estimates for every single lift. The inverse scalar budget is multiplied by the dimension, and the single budgets add. Coprimality deals with the modulus power. The [completion argument](#signed-heights-and-completion) uses this result.

**Classical locators.** Leon Simon, [Introduction to Geometric Measure Theory](https://web.stanford.edu/class/math285/ts-gmt.pdf), Section 3, The Area Formula, equations (3.1)–(3.3), gives the linear Jacobian as a square root. CLXIX works with its square. [The Characteristic Polynomial](https://scipp.ucsc.edu/~haber/ph215/charpoly_18.pdf#page=5), Physics 215, Winter 2018, appendix, equations (18)–(19), gives the Newton recurrence. CLXX uses the monic sign convention.

## Joint labels and integral splitting

[CLXXI](joint-projectors.md) isolates an algebraic step in `New.Data` at `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`. The following locators refer to the declarations and proof bodies. This is a source reading.

1. [HeckeEigensystems.lean, lines 272–292](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/HeckeEigensystems.lean#L272-L292) defines `heckeOperator` at a split place off level and uses zero elsewhere. `eigenPart` intersects the eigenspaces of the entire family on principal forms.
2. [Lines 306–336](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/HeckeEigensystems.lean#L306-L336). `exists_hecke_proj_eigenPart` inducts over a finite set of systems. A coordinate separating the target from an added rival gives a normalized linear factor. The same algebra element works on all the spaces in the statement. Its action is specified only on the indicated parts.
3. [Lines 460–484](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/HeckeEigensystems.lean#L460-L484). `iSup_eigenPart_eq_top` uses the spectral theorem for commuting normal operators, unitarity, sphericality at the selected places and invariance, with finite-dimensional principal forms. This spanning step is separate from interpolation.
4. [EqualMultiplicities.lean, lines 346–367](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean#L346-L367). With the parameter gap assumption, `trace_heckeOnGood_eq_finrank` proves the restriction is a projection onto the intersection with good forms. [Lines 369–394](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean#L369-L394) take the union of the finite supports on the two spaces. Missing parts vanish. Both gap assumptions and `trace_heckeOnGood_eq` feed `finrank_goodForms_inf_eigenPart_eq`. The conclusion compares complex dimensions. It gives no Smith factors for the chosen rational model.

**Classical context.** Kenshi Kida, [Integral representations of cyclic groups](https://projecteuclid.org/journals/sut-journal-of-mathematics/volume-31/issue-1/INTEGRAL-REPRESENTATIONS-OF-CYCLIC-GROUPS/10.55937/sut/1262208366.pdf), Introduction, recalls the Diederichsen–Reiner classification in the prime order setting. CLXXI only needs the elementary index obstruction for two involutions. Peter Sin, [The Smith normal form of Hadamard matrices from Paley’s second construction](https://people.clas.ufl.edu/sin/files/paley-hadamard.pdf), Introduction, notes the Kronecker rule for Smith equivalence. [CLXXII](cube-filtration.md) gives a common left basis for the partial Walsh transforms before intersecting them. For the semistability proof we use uniqueness in [Anthropic's first lattice paper](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf), Corollary 10.8 and Characterization, printed pp. 57–58, via the [Euclidean specialization](slope-module-bridge-translation.md#theorem-101-from-the-slope-results).

## Interference and boundaries

[CLXXIII](reference-phase.md) tests three independent ideas.

* [Pinned category multiplication](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/term.py#L47-L116) joins exposed interfaces. The circuit uses ordinary vertices. Edge sets do not implement coherent addition or a detector law.
* I. Yamaguchi and T. Zhang, [Phase-shifting digital holography](https://pubmed.ncbi.nlm.nih.gov/18185816/), Optics Letters 22 (1997), pp. 1268–1270, abstract, describe measuring a complex field and then propagating it numerically. D. A. Barmherzig et al., [Holographic Phase Retrieval and Reference Design](https://arxiv.org/abs/1901.06453), abstract and Section 1, treat a known reference portion in diffraction imaging. Our pointwise reference experiment illustrates interference. It neither implements their imaging algorithms nor assumes an unknown reference.
* P. G. Doyle and J. L. Snell, [Random Walks and Electric Networks](https://www.stat.yale.edu/~pollard/Courses/251.spring09/Handouts/DoyleSnell.pdf), Section 1.1, discuss uniqueness for prescribed boundary values. The one-interior-site example follows immediately by averaging. Compare J. Maldacena's [large-N proposal](https://arxiv.org/abs/hep-th/9711200), A. Almheiri, X. Dong and D. Harlow on [bulk reconstruction](https://arxiv.org/abs/1411.7041), and F. Pastawski et al. on [explicit quantum code models](https://arxiv.org/abs/1503.06237), abstracts. Their physical settings and encoding structures are absent here. These references delimit the analogy.
* G. 't Hooft, [Dimensional Reduction in Quantum Gravity](https://arxiv.org/abs/gr-qc/9310026), and L. Susskind, [The World as a Hologram](https://arxiv.org/abs/hep-th/9409089), give early proposals. R. Bousso, [The holographic principle](https://arxiv.org/abs/hep-th/0203101), abstract and discussion of light-sheets, explains how a surface is associated to the relevant spacetime region. The [binary rim experiment](reference-phase.md#a-test-of-the-holographic-principle-analogy) compares record capacity with uniqueness under a local constraint. Its finite bit budget is an explicit modelling choice.

## Integer boundaries and graph Laplacians

[CLXXIV](port-lattices.md) uses positive integral conductances on finite
connected graphs. The calculations in [CLXXVI](boundary-theta.md) assume
that the extra mass is uniform and is also added at the ports.

* F. Dörfler and F. Bullo, [Kron reduction of graphs](https://arxiv.org/abs/1102.2950),
  abstract and Section II. Eliminating vertices by a Laplacian Schur
  complement is standard. Our extra question is integrality of the
  solution at the eliminated vertices. For Dirichlet uniqueness see
  also Doyle and Snell in [the previous notes](#interference-and-boundaries).
* A. Holroyd et al., [Chip-firing and rotor-routing on directed graphs](https://personal.math.ubc.ca/~holroyd/papers/sand.pdf),
  Definition 2.7 and Lemma 2.8. For the wired graph identify all ports
  as one sink, discard resulting loops and realize weights by edge
  multiplicities. This gives the reduced matrix $A$ and group $K$.
* D. Jekel, A. Levy, W. Dana, A. Stromme and C. Litterell,
  [Algebraic properties of generalized graph Laplacians](https://arxiv.org/pdf/1604.07075),
  Section 2, especially Proposition 2.20. Their module uses the
  Laplacian from interior vertices to all vertices. In the symmetric
  nondegenerate integer case, its torsion has the Smith factors of
  the cokernel of the transposed block $(-C\ \ A)$. Here that cokernel
  is $K/H$. Three groups must be distinguished in this comparison,
  namely $K$, the boundary obstruction $H$, and $K/H$.
* F. Shokrieh, [The monodromy pairing](https://arxiv.org/pdf/0907.4764),
  Theorem 3.4 and Proposition 3.7. The inverse pairing of CLXXIV is
  the reduced-coordinate calculation after wiring the ports. That
  chapter gives its own index proof.
* J. Baez and B. Fong, [A compositional framework for passive linear networks](https://arxiv.org/abs/1504.05625),
  abstract and introduction. Their terminal behavior motivates
  matching a potential and a current. Our additional admissible drop
  is a discrete lattice constraint. The category expression for the
  wiring uses the [existing operator convention](#interference-and-boundaries).
* E. Curtis, D. Ingerman and J. Morrow, [Circular planar graphs and resistor networks](https://doi.org/10.1016/S0024-3795(98)10087-3),
  abstract. They recover conductances on a given critical circular planar
  graph. E. Blåsten, H. Isozaki, M. Lassas and J. Lu,
  [Gel'fand's inverse problem for the graph Laplacian](https://arxiv.org/abs/2101.10026),
  abstract, give a reconstruction theorem with boundary spectral data
  under geometric hypotheses including one interior neighbour per
  boundary vertex and a two-extreme-points condition. Our ports meet
  several interior vertices. We make no identification of these two
  measurement schemes with the uniform-mass test.
* The [shifted fiber formula](theta-fibers.md) already derives the
  relevant theta decomposition. The graph specialization indexes the
  shifts by the integral boundary obstruction. See the [earlier
  source comparison](#interference-and-boundaries) for the distinction
  between classical reconstruction, holographic quantum codes and
  gravitational entropy bounds.

## Two-vertex divisors

The lower bound of [CLXXV](two-ports.md) has a specific precedent.
D. Brandfonbrener et al., [Two-vertex generators of Jacobians of graphs](https://arxiv.org/pdf/1708.03069),
Theorem 3.5, pp. 9–10 of the preprint, applies after replacing
conductances by parallel unit edges. Add one edge between the terminals,
so their coprimality condition on the number of edges changed holds.

Write $K_0=\det A$, the response as $p/q$ in lowest terms, the voltage
period as $qd$, and $f=K_0/q$. Grounding one terminal and eliminating
the interior shows that the original and augmented reduced determinants
are $pf$ and $(p+q)f$. Their integrality and coprimality of $p,q$ imply
that $f$ is an integer. Their gcd is $f$. The order of the class of the
terminal difference in the original Jacobian is $pd$. Indeed a multiple
is principal exactly when an integer potential produces that current at
the terminals with zero interior current. The least such positive
current is $pd$. Its subgroup therefore has index $f/d$. Theorem 3.5
gives $f\mid(f/d)^2$, equivalently $d^2\mid f$. This is precisely
$qd^2\mid K_0$.

The construction realizing every compatible law at equality, the
multiport interpretation, and the examples with equal uniform-mass
responses are worked results here. No priority claim is made for them.

## Orthogonal switching

A. E. Brouwer and W. H. Haemers, [Spectra of Graphs](https://aeb.win.tue.nl/2WF02/spectra.pdf),
Section 14.2, printed pp. 198–199, discuss orthogonal switching and
the extra row-sum condition in the Laplacian setting. This provides
a comparison for [the seven-vertex pair](boundary-theta.md#the-smallest-simple-two-port-example).
We check the reflection directly, including its action on the port
coupling matrix. Cospectrality alone would not ensure matching
responses. The finite size check concerns the change in the integral
voltage period under the stronger response identity. It makes no
priority claim for the graphs, the method or the minimum.

## Signed shell measurements

The [first-shell experiment](quarter-shell.md) assigns weights only
to the signed coordinate vectors. A frequency is an ordered list of
quarter turns. Observations are exact signed complex amplitudes with
positive phase on the positive point. The [pinned interface rule](#interference-and-boundaries)
still applies. Graph edges specify no numerical detector law.

* T. Bendory, R. Beinert and Y. C. Eldar,
  [Fourier Phase Retrieval, Uniqueness and Algorithms](https://arxiv.org/pdf/1705.09590),
  Section 3.1, describe conjugate reflection among the standard
  ambiguities. With real weights it gives the swap of opposite points
  in CLXXVII. The recovery theorem retains the phase.
* R. P. Stanley, [Smith normal form in combinatorics](https://math.mit.edu/~rstan/papers/snf_survey.pdf),
  Theorem 2.4, gives the determinantal divisor formula. The product
  in CLXXVII follows by taking maximal minors in the two channels
  and accounting separately for the pair transformation.
* B. Alexeev, J. Cahill and D. G. Mixon,
  [Full Spark Frames](https://arxiv.org/pdf/1110.3548), introduction
  and the discussion of erasures on page 4, give the spanning criterion.
  At one redundant reading this is full spark for each transposed
  channel. [CLXXVIII](shell-erasures.md) couples the supports of
  the two channels. Its divisibility criterion concerns the integral
  row lattices. It makes no conditioning or noise claim.

## Binary images and root lattices

* J. Henriksson, A. Kakkar and B. McPeak,
  [Narain CFTs and quantum codes at higher genus](https://doi.org/10.1007/JHEP04(2023)011),
  equations (2.6) and (2.7), recall binary Construction A and the
  theta substitution in the weight enumerator. [CLXXIX](shell-images.md)
  works on the unscaled integer records, so squared lengths are
  twice those after their normalization. The calculation uses only
  this classical code and lattice construction. No field theory is
  needed. The canonical chain uses [the same uniqueness input](#joint-labels-and-integral-splitting)
  as CLXXII.
* M. S. Viazovska, [The sphere packing problem in dimension 8](https://arxiv.org/pdf/1603.04246),
  page 2, gives the coordinate convention for the eight-dimensional
  lattice. The sign change after halving in CLXXIX ensures even sum
  for the half-integral coset. A. V. Sutherland,
  [Arithmetic Equivalence and Isospectrality](https://math.mit.edu/~drew/ArithmeticEquivalenceLectureNotes.pdf),
  Example 1.14, gives the general even-sum construction and the
  classical rank-sixteen comparison.
* C. Poor and D. S. Yuen, [Estimates for dimensions of spaces of
  Siegel modular cusp forms](https://faculty.fordham.edu/poor/files/Estimates96.pdf),
  page 4, state the theorem of Witt, Kneser and Igusa. For these two
  normalized lattices the Siegel theta series agree exactly in degrees
  one through three. [CLXXX](record-grams.md) gives an elementary
  all-length proof at degree one. Its direct higher-degree comparison
  fixes every diagonal entry of the normalized Gram matrix at two.
  For the four-vector witness we count ordered tuples, without
  dividing by automorphisms. No priority claim is made for the
  identities, witness, schedules or classification.

## Correcting one reading

The alphabet in [CLXXXI](shell-correction.md) consists of exact integer
pairs. One substitution can affect both components at one site.
[CLXXXII](shell-designs.md) optimizes the number of readings for
uniqueness. [CLXXXIII](integral-samples.md) also minimizes the index
after **each** pair of losses. Determinants, saturation and coding
distance refer to different parts of these arguments.

* J.-F. Chamberland, K. Narayanan and H. Pfister,
  [A First Course in Digital Communications](https://pfister.ee.duke.edu/courses/ecen455/digicomm.pdf),
  Proposition 6.3.9, Example 6.3.10 and Section 6.3.3, cover the
  binary parity-check criterion, Hamming length and decoding.
  Here the length bound applies to each reduced channel. The actual
  syndrome uses signed integer arithmetic, even for an error divisible
  by two. The two-erasure equivalence is the standard minimum-distance
  argument, proved directly for arbitrary symbols.
* B. Alexeev, J. Cahill and D. G. Mixon,
  [Full Spark Frames](https://arxiv.org/pdf/1110.3548), page 4,
  describe maximal erasure tolerance. In CLXXXII the transposes of
  the two channels at redundancy two must both have full spark.
  P. G. Casazza, R. G. Lynch, J. C. Tremain and L. M. Woodland,
  [Integer Frames](https://arxiv.org/pdf/1307.4328), Theorem 4.2,
  treat full spark equal-norm tight integer frames in dimension two.
  Our two-dimensional check columns need distinct directions.
  We impose no equal-norm or tightness condition on them.
* [The Smith determinantal divisor formula](#signed-shell-measurements)
  gives the two channel indices on each surviving list. Passing the
  binary bound alone does not prove generation over the integers.
  The signed triangular minors in CLXXXIII certify that extra step.

These sources establish the classical inputs. A priority review of
the paired-support constructions and of the four-axis enumeration
remains open. No result here assumes physical holography, a stochastic
error model, an automorphic lift or an upstream GRH claim.
