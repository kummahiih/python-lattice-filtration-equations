# Manuscript plan — Arithmetic control of canonical lattice filtrations

Working title: **Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains**

Pauli Rikula — independent research. This is a working outline, not a manuscript submission or novelty assertion. No employer affiliation is implied. AI assistance will be acknowledged in the manuscript.

## Central question

For a fixed positive-definite Euclidean lattice and a prescribed rational flag, find the least finite index of a sublattice whose canonical slope filtration is exactly the intersection of that flag with the sublattice. Count all minimizers, and realize the minimum by finite congruences inside a saturated agreement kernel of exact typed transformations.

[Read the working manuscript](arithmetic-flag-control-draft.md).

## Proposed theorem sequence

1. **Block classification.** In an integral adapted basis, partition a column Hermite normal form at the prescribed flag stages. Its diagonal blocks determine the orthogonally projected quotient Grams; cross-block residues do not affect them. Use Grayson, Corollary 1.30, for the classical canonical criterion (semistable quotients and strictly increasing normalized covolumes); relate the quotient decomposition to Casselman. Count actual sublattices, not isometry classes.
2. **Greedy minimum and counting.** Let each projected block have determinant D_i and rank r_i. The set of admissible indices is the set admitting a semistable sublattice. Choose its least first index, then the least admissible index above the previous strict slope threshold. Induction gives componentwise minimality among every feasible index tuple. The global minimum is the product of these indices. The count at a fixed index is a sum over ordered factor tuples of the products of local semistable counts and cross-block residue multiplicities. At the global minimum only the greedy tuple contributes. Give both the explicit HNF count and the intrinsic proof: lifts with fixed intersection A' in A and fixed quotient image B' form a torsor under Hom(B', A/A').
3. **Existence in all ranks.** Prove the A_n squared covolume lower bound k+1 by integer minors and Cauchy–Binet; obtain strict stability in every rank. Round a large real change of metric to an integral basis, preserving a quantified strict margin. Scaling supplies arbitrarily large admissible block indices. This closes the existence premise of the greedy theorem for arbitrary flags.
4. **Exact computation.** For rational input metrics, bound potentially destabilizing primitive exterior vectors in each grade using inverse-compound diagonal entries. Recover a saturated sublattice precisely for decomposable vectors using the wedge-kernel chart. Distinguish strict instability, equality and strict stability. Enumerate diagonal-block HNFs using this test, not the full ambient HNFs. The algorithm is finite without artificial bounds; the implementation has explicit resource caps and rank limits. Do not claim efficient general lattice reduction or polynomial complexity.
5. **Agreement domain application.** Start with a full saturated common guard kernel of a composition of typed transformations. Pull membership in a minimum-index restriction back through a unimodular split chart to finitely many congruences. The ambient index equals the kernel index, and the quotient injection gives the lower bound for any competing ambient restriction. Restricted transformation equality remains valid. No claim about minimal image index or optimal operator norm. The draft's Theorem 7.1 also counts all ambient restrictions at fixed index by applying the intrinsic subgroup-lift lemma to the saturated kernel: a kernel index u contributes N_K(u) times the number of quotient subgroups of index m/u times u^(N-k). At the minimum the ambient multiplicity is N_K(m_*) times m_*^(N-k).

## Corollaries and examples

- Complete flags: closed-form successive integer multipliers and exact count of minimizers; prescribed standard cubic coordinate flag costs n!.
- Planar prescribed direction: exact minimum index and divisor-sum directional count.
- Rank-three partial flag: volume lower bound 3, unique optimum 4, diagonal-only optimum 8; a non-diagonal projected HNF is essential.
- General block widths: rank-three projected Gram diag(1,1,2) has semistable counts 0,2,0,1 at indices 1–4. This demonstrates that admissibility is not monotone in the index.
- Mixed (3,1) flag with Gram diag(1,1,2,1): minimum index 4, four minimizers, exact ambient congruence realization.
- Middle-rank instability: two scaled A2 components can pass both primal and dual line tests while a plane destabilizes.
- Duality: minimum sublattice problem corresponds to a minimum superlattice problem, not another sublattice minimum.

The planar asymptotic unstable fraction 3/pi agrees with classical modular-surface geometry and should be treated as secondary background or an appendix, not advertised as novelty. The more promising contribution is the precise inverse-design optimization and counting formulation across arbitrary prescribed flags and its agreement-domain application.

## Evidence map

- [CXLVI: planar results](../doc/arithmetic-flag-control.md)
- [CXLVII: complete flags](../doc/complete-flag-control.md)
- [CXLVIII: partial flags](../doc/partial-flag-control.md)
- [CXLIX: general block theorem](../doc/block-flag-control.md)
- [Arbitrary-rank existence](../doc/stable-sublattice-existence.md)
- [CL: stability certificates](../doc/stability-certificates.md)
- [CLI: integrated optimizer](../doc/general-flag-control.md)
- [CXLII: saturated agreement kernels](../doc/saturated-agreement.md)
- [CXLV: arithmetic intersections](../doc/arithmetic-agreement.md)

## Publication gates

The [targeted literature audit](arithmetic-flag-control-literature.md) compares Grayson, Coulangeon–Nebe, Casselman, Baake–Zeiner, Forst–Fukshansky, densest-sublattice algorithms, stable-lattice measures, Hecke equidistribution and the pinned lattice-modification definitions. The contribution should be framed as the fixed-metric, fixed-rational-flag inverse optimization and count, with an agreement-domain application, rather than a new canonical filtration theory, HNF enumeration method or lattice-existence result. No exact equivalent of the combined theorem was located in the inspected sources; this is not a priority determination. The Goldstein–Mayer full theorem remains to be checked, and the broader prescribed-filtration literature is not exhausted.

The self-contained [working manuscript](arithmetic-flag-control-draft.md) is drafted; the independent [standalone verifier](../verify_arithmetic_flag_control.py) is implemented with fixed finite bounds and both Python CI replays configured. Next verify exact-head CI, consolidate the final reference metadata and audit the manuscript proofs. Use immutable source revisions and record actual verifier execution and artifact hashes. The separate Lean workstream may strengthen the formal proof coverage; until its results are merged and checked, describe only the currently accepted supporting lemmas. A passing Lean build is not a formal proof of the complete paper or the Python implementation.

No external submission, DOI, claim of priority, or finalized paper version is created here.
