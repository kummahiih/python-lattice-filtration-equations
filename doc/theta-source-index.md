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
