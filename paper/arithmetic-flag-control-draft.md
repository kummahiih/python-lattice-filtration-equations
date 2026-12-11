# Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains

**Pauli Rikula — independent researcher**

Working manuscript, revised 11 December 2026. Unsubmitted draft; not an assertion of priority or independent peer review.

## Abstract

Fix a Euclidean lattice and a rational flag of its underlying vector space. We study finite-index sublattices whose canonical slope filtration consists of exactly their intersections with the prescribed flag. The problem differs from computing the canonical filtration of the original lattice or changing its metric. We show that every rational flag is realizable and that the least realizing index is the product of a componentwise minimal sequence of projected quotient indices. The admissibility conditions in each quotient are semistability and strict ordering of normalized covolumes; the admissible index sets need not be monotone. An exact formula counts all realizations at any specified index, including all minimizers, by local semistable counts and finite extension multiplicities. A strictly stable root-lattice target gives a constructive existence bound, and primitive decomposable exterior coordinates give a finite exact semistability decision for rational metrics. We apply the resulting optimization to saturated agreement kernels of integral linear transformations, where the minimum kernel index is attainable by ambient congruence restrictions at the same index. The extension count also determines the number of ambient lifts of minimizing kernel restrictions. These results specialize classical slope theory and lattice enumeration to a fixed-metric inverse-design problem.

**Keywords:** Euclidean lattices; canonical filtration; semistability; finite-index sublattices; Hermite normal form; congruences; exterior powers.

## 1. Introduction

Canonical slope filtrations organize a lattice by successive semistable quotients with increasing normalized covolumes. The theory goes back to Stuhler and Grayson [1–3]; see also Casselman's quotient-lattice description [4] and Coulangeon–Nebe [5] for the multiplicative slope convention and duality. Here the metric and ambient lattice are fixed, but a target flag is specified in advance. We ask how much finite-index arithmetic restriction is necessary to make that flag canonical, and how many such restrictions exist.

We optimize over actual subgroups of the given lattice, not over isometry classes, changes of basis, or metric deformations. Specifying a rational subspace is more restrictive than specifying a rank or a slope polygon. In particular the primitive generator of a target line may change under restriction. The elementary normal-form geometry and semistability criterion are classical; the focus is their combined inverse-design formulation.

Several neighboring problems illuminate the distinction. Ordinary finite-index subgroup enumeration [6] does not require the resulting metric to satisfy a given canonical flag. Planar well-rounded sublattice enumeration [7] involves the spanning property of shortest vectors, which implies planar semistability but is not equivalent to it. The lattice extension problem [8] prescribes an intersection and optimizes a determinant, while densest-sublattice algorithms [9] optimize the covolume of a proper-rank sublattice. Primitive exterior coordinates and the measure of stable lattices are established tools [10]. We use these ideas for a different outer objective: minimizing full-rank index subject to the prescribed exact filtration. We do not claim new complexity bounds for the inner minimum-volume problem, nor originality of the classical tools.

Our proofs use the usual existence and characterization of the canonical filtration. Apart from this established theory and standard linear algebra and integer normal forms, the constructive existence, optimization and counting arguments are given below.

## 2. Notation and the inverse problem

A Euclidean lattice L of positive rank n is a free abelian group of rank n with a positive-definite inner product on its real span. Here sublattice means any subgroup with its induced metric, not necessarily saturated. In particular a finite-index sublattice of L need not be saturated in L. Some slope-theory references, including [5], reserve the word sublattice for saturated subgroups. In a specified integral basis, write G for its Gram matrix and D(L)=det G for its squared covolume. For a nonzero lattice of rank r, define the multiplicative slope by

```math
\mu(L)=D(L)^{1/(2r)}.
```

For a subgroup of smaller rank use its induced metric; for a quotient by a saturated subgroup use the metric of the orthogonal projection away from its real span. We call L semistable if every nonzero proper saturated subgroup U satisfies

```math
D(U)^n\ge D(L)^{\mathrm{rank}(U)}.
```

Strict stability means strict inequality for every such U. Saturation is no restriction for these tests: if U has index h in its saturation, its squared covolume is h squared times the squared covolume of the saturation. A proper-rank nonsaturated subgroup cannot have a smaller slope than its saturation. Rank one is strictly stable vacuously. Equal slopes are permitted in the semistability criterion.

We invoke the classical canonical-filtration theorem: the canonical filtration is the unique saturated filtration with semistable successive quotients of strictly increasing slopes. In particular no extra stage is inserted between equal slopes. See Grayson [3, Corollary 1.30 and preceding canonical-filtration results] and Coulangeon–Nebe [5, Theorem 1.5 and Definition 1.6].

Fix a rational flag

```math
0=V_0\subsetneq V_1\subsetneq\cdots\subsetneq V_l=L_{\mathbb R}.
```

Rationality means that each subspace is spanned by elements of L. Put A_i=L intersect V_i, s_i=rank A_i, and r_i=s_i-s_(i-1). The successive quotient lattices L_i=A_i/A_(i-1), with the projected metric, have ranks r_i. Denote their squared covolumes by D_i. The A_i are saturated, and an integral basis of L adapted to all of them exists by successive extensions of bases of free abelian quotients.

For a finite-index M inside L put M_i=M intersect V_i. We call M a realization if the chain of the M_i is precisely its canonical filtration. For a positive integer q, let S_i(q) be the number of semistable index-q sublattices of L_i, counted as distinct subgroups. These counts refer to the fixed projected metric. For rank one S_i(q)=1. They need not be positive for every q and their positivity need not be monotone.

## 3. Classification and exact counts

**Lemma 3.1 (projected blocks).** In an integral adapted basis, let H be the upper triangular column Hermite normal form of M. Partition H at the ranks s_i and write B_i for its square diagonal blocks and q_i=det B_i. Let Q_i be the Gram matrix of L_i in the projected adapted basis. Then the quotient M_i/M_(i-1) has Gram B_i^T Q_i B_i. Its squared covolume is q_i squared times D_i, and the index of M is the product of the q_i.

*Proof.* The first s_i columns of H generate M_i: if a combination contains a column with index larger than s_i, its last nonzero coefficient produces a nonzero coordinate beyond s_i because H is triangular with positive diagonal. Conversely the indicated columns lie in V_i. Orthogonal projection away from V_(i-1) removes all the preceding coordinates in the i-th block of columns. Thus only B_i survives in the projected basis of L_i. The determinant identity follows by taking the determinant of the restricted Gram; the index identity follows from the determinant of H. The stages M_i are saturated in M since each is the intersection with a real subspace. □

**Theorem 3.2 (classification and counting).** A finite-index sublattice M realizes the flag if and only if all its projected blocks are semistable and its block indices satisfy

```math
(q_i^2D_i)^{r_{i+1}}\lt(q_{i+1}^2D_{i+1})^{r_i}
\quad(1\le i\lt l).
```

For a prescribed positive tuple q satisfying these inequalities, the number of realizations with that tuple is

```math
W(q)=\prod_{i=1}^{l} S_i(q_i)q_i^{n-s_i}.
```

Consequently the number N(m) of realizations at total index m is the sum of W(q) over all ordered positive tuples of product m satisfying the strict inequalities.

*Proof.* The criterion is Lemma 3.1 and the classical canonical-filtration characterization: normalized covolumes are strictly ordered precisely when the displayed positive integer-power comparisons hold. The prescribed target is an exact flag, so internal instability or equal adjacent slopes is not allowed.

In each block B_i choose any of the S_i(q_i) semistable HNFs. In our column HNF convention each entry above the diagonal in row j has independent residue range from zero to one less than the j-th diagonal entry. For each row belonging to block i there are n-s_i columns strictly to the right of that block. Thus the product of their numbers of residue choices is q_i to the power n-s_i. These choices do not affect the quotient metrics by Lemma 3.1. Multiplying the independent factors gives W(q). Uniqueness of column HNF makes this a count of actual sublattices without repetition. The index identity partitions the realizations at m by their ordered tuples. □

**Lemma 3.3 (intrinsic extension count).** Let A be a saturated subgroup of a free abelian group P of finite rank, and B=P/A. Fix finite-index A' in A and B' in B. The subgroups M of P with intersection A' in A and projected image B' in B are in bijection with the sections of the projection of the inverse image of B' modulo A' onto B'. Their number is

```math
[A:A']^{\mathrm{rank}(B)}.
```

Every such subgroup has index [A:A'][B:B'] in P.

*Proof.* Let P' be the inverse image of B'. The sequence of abelian groups

```math
0\longrightarrow A/A'\longrightarrow P'/A'
\longrightarrow B'\longrightarrow0
```

splits because B' is free. The quotient M/A' projects isomorphically to B', so it is the image of a unique section; conversely a section determines such an M. The differences of sections are exactly the homomorphisms from B' to A/A'. Their values on a basis of B' are independent elements of the finite group A/A'. This proves the count. The quotient P/M maps onto B/B', with kernel A/A', giving the index formula. □

An alternative proof of the multiplicity in Theorem 3.2 now follows without normal forms. Apply Lemma 3.3 successively to A_(i-1) in A_i with fixed preceding restriction and fixed projected subgroup. Its multiplicity is the product of the preceding q_j raised to r_i. Projection annihilates the preceding real subspace, so the metric of the quotient is independent of the chosen section. Multiplying over i yields the exponent sum of all subsequent r_i, namely n-s_j for the j-th index. Finally sum over the allowed projected subgroups. This gives exactly W(q), and clarifies that the splitting is algebraic, not an orthogonal splitting of the ambient metric. The quotient decomposition itself is classical; compare [4, Section 6].

## 4. Existence of stable restrictions

For the optimization theorem we need admissible indices of arbitrarily large size in every projected block. A constructive proof is included so the result does not depend on any equidistribution theorem.

**Lemma 4.1 (a strictly stable target).** Let T=I+J, where J is the all-ones matrix of size n. This is the Gram of the root lattice A_n in the basis e_i-e_(n+1). Its determinant is n+1, and every rank-k subgroup has squared covolume at least k+1.

*Proof.* Express k independent generators as the columns of an integer matrix X with n+1 rows whose sum is zero. Choose k independent rows, hence a nonzero k-row minor. Express the remaining rows in this row basis. Their coordinate vectors sum to the vector having minus one in every coordinate, so for each chosen row position some outside row has a nonzero coefficient in that position. Replacing the chosen row by that outside row gives a nonzero minor. The original minor and these k replacement minors have distinct row sets: each replacement omits a different member of the chosen row set and includes one outside it. All are nonzero integers. Cauchy–Binet expresses the squared covolume as the sum of squared k-row minors, hence gives the lower bound k+1. Equality occurs on a coordinate A_k subgroup. The eigenvalues of T are one on the orthogonal complement of the all-ones vector and n+1 along that vector. □

For every proper positive k, strict concavity of log(1+x) gives

```math
(k+1)^n\gt(n+1)^k.
```

Lemma 4.1 therefore proves strict stability of A_n. For rank one the proper-rank condition is empty.

**Theorem 4.2 (constructive existence).** Every positive-rank Euclidean lattice L admits a strictly stable finite-index sublattice. In an integral basis of Gram G, choose a rational epsilon in (0,1) satisfying all the finitely many inequalities

```math
\left(\frac{1+\epsilon}{1-\epsilon}\right)^{2kn}
\lt\frac{(k+1)^n}{(n+1)^k}
\quad(1\le k\lt n).
```

For any positive integer t strictly exceeding

```math
\frac{n\sqrt{\mathrm{tr}(G)}}{2\epsilon},
```

one can construct such a subgroup with index at most

```math
t^n(1+\epsilon)^n\sqrt{\frac{n+1}{\det G}}.
```

*Proof.* A suitable epsilon exists by the strict margin in Lemma 4.1, and halving a positive rational value until the inequalities hold gives one. Choose a real invertible C with C^TGC=T, for example by positive-definite square roots. Round each entry of tC to a nearest integer to obtain H. The error matrix has Frobenius norm at most n/2, so the G-norm of its action on x is bounded by (n/2) times the square root of the trace of G times the ordinary Euclidean norm of x. Since T is at least the identity as a quadratic form, the relative error in the G-norm of tCx is below epsilon for x nonzero. The triangle inequality and its reverse give the form bounds

```math
t^2(1-\epsilon)^2T\preceq H^TGH\preceq t^2(1+\epsilon)^2T.
```

In particular H is invertible. Let M have coefficient basis H. Restrict the lower form bound to any independent integral k-column matrix X, and use determinant monotonicity and Lemma 4.1. For the full determinant use the upper bound. With F=H^TGH the resulting inequality for any rank-k subgroup U of M is

```math
\frac{D(U)^n}{D(M)^k}\ge
\left(\frac{1-\epsilon}{1+\epsilon}\right)^{2kn}
\frac{(k+1)^n}{(n+1)^k}\gt1.
```

Thus M is strictly stable. Since det F=(det H)^2 det G, the upper form bound gives the stated index estimate. □

Scaling this subgroup by any positive integer preserves its slopes relative to one another and its strict stability. Its index is multiplied by the corresponding n-th power. Hence the set of indices admitting semistable sublattices is unbounded, without requiring that it contain all sufficiently large integers. This construction is not an index minimization method.

For rational metrics, the existence construction also has an exact rational variant. Write G=L_0 D L_0^T and T=U_0 E U_0^T with unit lower triangular factors and positive diagonal matrices D,E. The real change of metric C is

```math
C=L_0^{-T}\mathrm{diag}(\sqrt{E_{jj}/D_{jj}})U_0^T.
```

Approximate the square roots by rational dyadic truncations and clear denominators of the resulting matrix C_b by an integer t_b. The resulting integer H_b satisfies $t_b^{-2}H_b^TGH_b\to T$; here the normalization is by the denominator-clearing factor, not by the determinant. To certify its strict stability it is sufficient to find a positive rational c with

```math
cT\preceq H_b^TGH_b=F,\qquad
c^{kn}(k+1)^n\gt(\det F)^k\quad(1\le k\lt n).
```

The same restriction argument proves this certificate. For sufficiently fine approximation one can use c=t_b squared times (1-epsilon) squared with epsilon as above: the normalized Grams converge to T and the strict inequalities have a positive margin. The certificate uses exact positive-semidefinite testing and exact powers; a failed sufficient certificate does not prove instability.

## 5. The global minimum-index theorem

**Theorem 5.1 (greedy realization in all ranks).** For the fixed data of Section 2 define g_1 to be the least positive index q for which S_1(q) is positive. Inductively define

```math
g_{i+1}=\min\left(\lbrace q\in\mathbb Z_{\ge1}:S_{i+1}(q)\gt0,
(g_i^2D_i)^{r_{i+1}}\lt(q^2D_{i+1})^{r_i}\rbrace\right).
```

All these least indices exist. The minimum index realizing the prescribed flag, over all finite-index sublattices of L, is

```math
m_*=\prod_{i=1}^{l}g_i.
```

Every minimizer has the same block-index tuple g. The number of minimizers is

```math
N(m_*)=\prod_{i=1}^{l} S_i(g_i)g_i^{n-s_i}.
```

*Proof.* Theorem 4.2 and positive integer scaling give an unbounded set of admissible indices in each block. For any previous g_i the strict inequality is satisfied at all sufficiently large next indices, so each defining set is nonempty and has a least element by well-ordering. The resulting tuple is feasible: choose semistable HNFs at these indices and set the cross-block entries to zero. Theorem 3.2 gives an actual realization.

Let p be the tuple of any competing realization. Clearly g_1 is at most p_1. If g_i is at most p_i, then

```math
(g_i^2D_i)^{r_{i+1}}\le(p_i^2D_i)^{r_{i+1}}
\lt(p_{i+1}^2D_{i+1})^{r_i}.
```

Since the block at p_(i+1) is semistable, its index is among the candidates for g_(i+1); hence g_(i+1) is at most p_(i+1). Induction gives componentwise domination for the whole tuple, even if admissibility has gaps. Multiplying positive integers proves global minimality. Equality of products forces equality in every component, since a strict increase in any component would strictly increase the product. The count now follows from Theorem 3.2. □

The theorem establishes realizability and a global minimum for every rational flag in every finite positive rank, with arbitrary positive-definite real metric. It does not merely optimize among diagonal or block-diagonal changes. Those changes provide representatives, while the HNF classification covers all restrictions and accounts for every minimizer.

**Corollary 5.2 (complete flags).** If every r_i=1, put a_i=D_i, the squared lengths of the successively projected adapted generators. Then

```math
g_1=1,\qquad g_{i+1}=\left\lfloor g_i\sqrt{a_i/a_{i+1}}\right\rfloor+1.
```

The minimum count is the product of g_i to the powers n-i.

This follows directly because rank-one quotients are always semistable and the strict condition is g_i squared times a_i less than the corresponding next quantity. For the standard coordinate flag of the cubic lattice all a_i=1, so g_i=i and the minimum is n!. For example, n=4 gives index 24 and 12 distinct minimizers. Reversing the dual flag does not give the same sublattice optimization: dualization sends M inside L to the superlattice M* containing L*, preserving index and reversing the canonical stages through annihilators [5, Proposition 1.7].

**Corollary 5.3 (planar target line).** Let v be a primitive generator of the prescribed line of a rank-two L, put a equal to its squared norm, and put D=D(L). The projected quotient determinant is D/a. The minimum index is floor(a divided by the square root of D) plus one. At fixed index m the number of realizing subgroups is

```math
\sum_{k\mid m,\ k^4a^2\lt m^2D}k.
```

Indeed the first block multiplier is k, the other is m/k, both block counts are one, and the cross-block multiplicity is k. For the minimum take the first multiplier one. If v=(s,t) in integral coordinates with gcd(s,t)=1, the realizing lattice of index m_* can be obtained by the single congruence -t x+s y=0 modulo m_*. The covector is primitive and its kernel modulo m_* has this index; in an adapted basis the restriction is generated by v and m_* times the second basis vector.

**Corollary 5.4 (one line and a plane).** For widths (1,2), put a=D_1 and D=D_2. The minimum is the least q with a squared less than q squared times D and S_2(q) positive. All minimizers retain the original primitive line; their number is S_2(q). The lower bound floor(a divided by the square root of D) plus one can be unattainable because the plane must be semistable. Examples are given in Section 8.

## 6. Exact finite stability and optimization

The preceding theorem applies to real metrics as a mathematical statement. We describe an exact finite algorithm for rational Gram matrices. This is a reference computation, not a practical complexity claim.

Let G be a rational positive-definite Gram in rank n, D=det G. For grade k between one and n-1 let C_k(G) denote the compound Gram matrix on the k-th exterior power, indexed by increasing k-subsets of the coefficient indices. A primitive saturated rank-k subgroup determines the integer vector w of oriented minors of its basis, up to sign. It is nonzero, decomposable and primitive (its coordinate gcd is one). Its squared covolume is

```math
Q_k(w)=w^T C_k(G)w.
```

This follows from Cauchy–Binet. Saturation gives primitivity because a basis extends to a unimodular basis. Exterior volume bounds and finiteness of bounded-volume subgroups are classical [3, Lemma 1.15; 10]. The minimum-volume problem in each rank has its own literature [9].

**Proposition 6.1 (finite strict-stability decision).** Every potential violation of strict stability, including equality, occurs among primitive decomposable w with first nonzero coordinate positive and

```math
|w_j|\le R_j,\qquad
R_j=\left\lfloor(D^k B_{jj}^n)^{1/(2n)}\right\rfloor,\quad
B=C_k(G)^{-1}.
```

For each candidate compare Q_k(w) to the threshold by testing Q_k(w)^n against D^k. A strict smaller value gives instability; in the absence of a strict smaller value, equality gives semistability but not strict stability; absence of either gives strict stability.

*Proof.* An offending subgroup has Q_k(w)^n at most D^k. In the compound inner product, Cauchy–Schwarz bounds the square of coordinate j by Q_k(w) B_jj, so raising to n bounds its 2n-th power by D^k B_jj^n. This gives the stated integer radii, all computable by exact power comparisons for rational G. Conversely it remains to test whether a primitive integer vector in this box represents an actual rank-k subgroup.

For nonzero w consider the rational linear map v to v wedge w. If w is a decomposable k-vector its kernel is exactly the k-dimensional span of its factors. Conversely suppose the kernel has dimension k. Extend its basis to a rational basis of the ambient space. The equation that wedging with each of the k kernel basis vectors vanishes forces every nonzero term of w in the exterior basis to contain all those k vectors: terms missing a fixed basis vector would otherwise yield distinct nonzero coefficients. Hence w is a nonzero rational multiple of their wedge. The integral points of this kernel form a saturated subgroup of rank k; an integral basis can be found by integer normal forms. Its wedge is primitive and on the same rational line as w, so it equals w up to sign. This proves the decomposability and recovery criterion, including the need to exclude primitive but nondecomposable candidates. Taking one orientation avoids duplicates. Saturation excludes no possible instability, since saturation only lowers the slope of a proper subgroup. Exhausting the boxes at all proper grades proves the stated decision. □

For reference, the dual annihilator of a saturated rank-k subgroup U is a saturated rank-(n-k) subgroup of the dual L*, of squared covolume D(U)/D(L). Indeed choose an adapted basis; the Gram of L/U is the Schur complement, with determinant D(L)/D(U), and the annihilator is its metric dual, with reciprocal determinant. In rank three this identifies the rank-two stability test with the rank-one test in L*. More generally it transforms the grade-k threshold exactly into the complementary-grade threshold in the dual.

The tests use only exact integer and rational operations, including computation of C_k(G), its inverse (equivalently the compound of G inverse), coordinate bounds, integer kernels and Gram determinants. One may return a violating saturated subgroup as a witness, or an equality witness when all strict violations have been excluded. The finite decision may be very costly as the number of exterior coordinates is binomial in n.

For a rational input, S_i(q) can now be found by enumerating the finite set of column HNFs of determinant q in rank r_i, computing their Gram matrices, and applying Proposition 6.1. In rank one there is no stability test, and in rank two exact Gauss reduction suffices. To compute the optimizer, find the first integer exceeding the strict volume threshold for the previous block; then scan successive integers until the first positive semistable count. The admissible indices are unbounded by Theorem 4.2, so without imposed budgets the procedure terminates at the least indices of Theorem 5.1. The count at the winning index must be complete, not merely a search for the first feasible HNF. The fixed-index formula in Theorem 3.2 uses a finite ordered factorization search. Binary search can locate the monotone volume threshold, but not the possibly nonmonotone predicate S_i(q)>0.

The companion implementation imposes a rank cap of eight, candidate-box and compound-entry budgets, and a total-index cap. A completed optimum or count is exact; an exhausted resource budget is not evidence of instability or a global nonexistence conclusion. The sufficient root certificate in Section 4 is logically separate from the complete decision. No claim of polynomial complexity is made.

## 7. Arithmetic realization in agreement domains

Let P be a Euclidean lattice of rank N, and suppose a collection of exact typed integral linear maps has specified common agreement conditions. Such conditions can be expressed by an integral detector D from P to a finite-rank free abelian group, whose rows are the equality tests. For successive replacements one can pull each detector back through the appropriate preceding maps and stack the rows. The subgroup K=ker D is saturated, since the codomain is torsion-free. We require positive rank k of K, use its inherited metric, and assume the specified transformations actually agree on K. This common guard kernel need not be the full equalizer of the composite maps. Restricting to any subgroup of K preserves that equality.

Fix a rational target flag in K. Let m_* and N_K(m_*) be the minimum index and count from Theorem 5.1 in K. For a finite-index ambient restriction R inside P, the controlled agreement domain is K intersect R. The optimization here is of the ambient index, not the norm or image index of any map. The ambient restriction itself is not required to be contained in K: only its intersection with K is the agreement domain. If K has smaller rank than P, a finite-index subgroup of P cannot be contained in K.

**Theorem 7.1 (ambient realization and count).** The least possible ambient index [P:R] making K intersect R a realization is m_*. The number of ambient minimizers is

```math
N_K(m_*)m_*^{N-k}.
```

More generally, let a_d(b) count all index-b subgroups of the free abelian group of rank d, taking a_0(1)=1 and a_0(b)=0 for b other than one. At any positive ambient index m the number of restrictions whose intersection with K realizes the flag is

```math
\sum_{u\mid m} N_K(u) a_{N-k}(m/u) u^{N-k}.
```

For completeness, the classical ordinary subgroup count in the formula can be calculated directly from upper triangular HNFs. For rank d positive, sum over all ordered positive diagonal tuples of product b:

```math
a_d(b)=\sum_{h_1\cdots h_d=b}\prod_{j=1}^d h_j^{d-j}.
```

This is because row j has d-j independent residues modulo its diagonal h_j. In particular the ambient formula is effective whenever the kernel counts are effective; no additional metric test on the complement is needed.

*Proof.* The inclusion K into P induces an injection of K/(K intersect R) into P/R. Thus the index of the controlled kernel restriction divides the ambient index and is at least m_* when the target is realized. Since K is saturated, choose an integral split chart P=K direct sum C for a free complement C. For any minimizing M inside K, take R=M direct sum C. Its intersection with K is M, and its index in P equals m_*. This proves attainment of the lower bound.

For the general count, fix M inside K of index u and a projected image of R in P/K of index m/u. Lemma 3.3, applied to K inside P, gives exactly u to the power N-k choices of lift. The target criterion uses only M and its inherited metric, so every lift has identical target status. Counting the M and projected images gives the formula. At m=m_* all divisors smaller than m_* have N_K(u)=0, and a_(N-k)(1)=1. □

An ambient congruence description of one minimizer is explicit. Write z for the K coordinates given by the first k rows of the inverse unimodular split chart of P, and let H be an integral coefficient basis matrix of a minimizing M in K. Then take

```math
R=\lbrace x\in P:H^{-1}z(x)\in\mathbb Z^k\rbrace.
```

Clear the denominators of each rational row in the membership test to obtain finitely many homogeneous congruences on x. Since the coordinate projection onto K is a split surjection, the ambient quotient has the same order as K/M. The actual restricted maps agree because their domain is contained in K. The proof does not identify a finite-index arithmetic chain with the saturated canonical flag itself.

## 8. Examples and finite controls

### 8.1. Shape matters even for a plane

Take the rank-three Gram

```math
G=\begin{pmatrix}4&2&0\cr2&2&0\cr0&0&4\end{pmatrix}
```

and prescribe the first coordinate line. The first squared length is four and the projected plane has Gram diag(1,4), determinant four. The volume-only bound of Corollary 5.4 is three. At index three the plane HNFs with diagonal (1,3) retain a vector of squared length one. For diagonal (3,1), the three shear residues give a vector of squared length at most five. These are all below the plane covolume six, so none is semistable. At index four the unique semistable HNF is

```math
B=\begin{pmatrix}4&2\cr0&1\end{pmatrix},
\qquad B^TQB=\begin{pmatrix}16&8\cr8&8\end{pmatrix}.
```

Its shortest squared length and covolume both equal eight. To see uniqueness, for diagonal (1,4) or (2,2) there is a vector of squared length at most four; for diagonal (4,1) the residues zero, one and three give a vector of squared length at most five. Thus the exact minimum is four with one minimizer, whereas a diagonal-only construction costs eight. For the latter, in the projected metric diag(1,4), diagonal scales d,f are semistable precisely when d=2f; the slope constraint then requires f at least two.

### 8.2. Nonmonotone admissibility and a rank-three quotient

For the rank-three Gram diag(1,1,2), exact semistable counts at indices one through four are as follows.

| Index | All sublattices | Semistable |
| ---: | ---: | ---: |
| 1 | 1 | 0 |
| 2 | 7 | 2 |
| 3 | 13 | 0 |
| 4 | 35 | 1 |

The two index-two semistable HNFs are

```math
\begin{pmatrix}2&1&0\cr0&1&0\cr0&0&1\end{pmatrix},
\qquad
\begin{pmatrix}2&1&1\cr0&1&0\cr0&0&1\end{pmatrix}.
```

The index-four semistable HNF is

```math
\begin{pmatrix}2&0&1\cr0&2&1\cr0&0&1\end{pmatrix}.
```

The finite counts can be reproduced by enumerating all HNFs at each index, and testing all candidate short vectors in the primal and dual Gram using the grade-one bounds of Proposition 6.1. In rank three, primitive hyperplanes correspond to primitive dual lines with reciprocal slope comparisons by [5, Proposition 1.7]. This supplies an independent control of the exterior-wedge decision. The table shows directly that admissibility is not monotone in the index.

Now use K of rank four with Gram diag(1,1,2,1) and target ranks 0,3,4 in the coordinate flag. The least index in the first block is two, giving determinant eight and normalized squared covolume two. The last line has initial squared length one; its multiplier must be at least two. The optimal tuple is (2,2) and the minimum is four. Each of the two first-block HNFs gives two choices of the connecting column, so there are four minimizers in K.

For an ambient example take P with Gram diag(1,1,2,1,9) and the two linear maps to a free group of rank four given by

```math
f(x)=(x_1,x_2,x_3,x_4),\qquad
g(x)=(x_1+x_5,x_2,x_3,x_4).
```

Their exact agreement kernel is K given by x_5=0. One optimal ambient restriction is the system of congruences x_1-x_2=0 modulo two and x_4=0 modulo two. It has index four, retains the coordinate complement, and its intersection with K has the first displayed semistable HNF and last-line multiplier two. Theorem 7.1 gives 16 ambient minimizers, four for each of the four minimizing kernel subgroups. Each intersection domain satisfies the exact map equality.

An independent small-index enumeration was also performed in preparing this draft: enumerate all upper triangular HNFs at indices one through four and eight in ranks four and five, compute the actual restricted Gram on the first four HNF columns and its projected rank-three quotient and last line, and test the strict slope comparison and primal/dual short-vector criterion. The totals and counts were

| Index | All rank-four HNFs | Kernel realizations | All rank-five HNFs | Ambient realizations |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 1 | 0 |
| 2 | 15 | 0 | 31 | 0 |
| 3 | 40 | 0 | 121 | 0 |
| 4 | 155 | 4 | 651 | 16 |
| 8 | 1395 | 8 | 11811 | 80 |

At index eight the ambient convolution has two nonzero contributions: the four index-four kernel realizations each have four lifts with projected complement of index two, and the eight index-eight kernel realizations each have eight lifts with full projected complement. Thus the predicted count is 16 + 64 = 80. The standalone verifier checks each individual lift family against the full HNF enumeration, not only the total. It also checks the actual congruence membership on all 32 parity classes and the restricted maps on generators. These are finite exact controls, not proofs of the general formulas.

### 8.3. A middle-rank obstruction

Let H be the A_2 Gram with diagonal two and off-diagonal one. Consider the orthogonal sum with blocks H and (5/4)H. Its determinant is 225/16, shortest squared length is two, and the shortest squared length of its dual is 8/15. The primal and dual shortest squared lengths to the fourth power are respectively strictly greater than 225/16 and 16/225. Thus neither lines nor hyperplanes destabilize. But the first A_2 plane has determinant three and

```math
3^4\lt(225/16)^2.
```

This is a genuine middle-rank instability, demonstrating why checking only primal and dual shortest vectors does not suffice in general rank.

## 9. Scope and reproducibility

The main mathematical statement is Theorem 5.1, with exact finite counts in Theorem 3.2 and the agreement-domain extension in Theorem 7.1. Its constructive existence proof does not depend on effective Hecke equidistribution or a stability density conjecture. Related results on stability and Hecke points [10,11] provide important prior context, but no unverified asymptotic or complexity theorem is needed here. The full primary-text comparison for Goldstein–Mayer remains a literature-audit task. The precise inverse-design formulation and combined theorem are the focus, not a claim that the underlying ingredients are new.

The research implementation is maintained in [python-lattice-filtration-equations](https://github.com/kummahiih/python-lattice-filtration-equations), with the [general optimizer](../src/lattice_filtration_equations/general_flag_control.py), [stability decision](../src/lattice_filtration_equations/stability_certificates.py), [executable examples](../doc/general-flag-control.md) and [literature audit](arithmetic-flag-control-literature.md). The integrated optimizer passed both Python versions and the existing Lean build at PR #249, exact head f49f9bd00dee7994e463756362be4815a314eae6, CI run 48371241862. That run does not cover subsequent manuscript changes. The implementation and Lean formalizations have separate verification scopes. At the accepted repository snapshot `26c741f51cb68f7a8c47b8dbef584e930edfe3e3`, the Lean development includes global greedy optimality and the equality case for abstract positive index sequences, recursive Hermite classification under a supplied fullness hypothesis, bounded coset transversals, determinant/index equality for the represented chart, and denominator-cleared projected Gram identities under supplied orthogonality and definiteness hypotheses. See the [proof audit](arithmetic-flag-control-proof-audit.md) for precise declarations and remaining bridges. Neither the full Euclidean canonical-filtration theorem, the stable-root existence construction, nor complete exterior decision correctness or Python execution is established by these modules. The separate formalization workstream will be reviewed against immutable revisions before a submission. The [standalone finite verifier](../verify_arithmetic_flag_control.py) requires only Python's standard library and runs independently of the research implementation. It enumerates full HNFs for the displayed examples (not just diagonal blocks), uses direct rational minors and primal/dual line tests, checks exterior decomposability in rank four with the Plucker relation, and checks exact counts, witness matrices, parity membership and individual ambient lift families. It includes 36 planar direction counts, the rank-three cubic complete-flag minimum, A2/A3/A4 stability, an explicit index-189 root-bound witness, and the middle-rank obstruction. Run from the repository root with `python -B verify_arithmetic_flag_control.py`. Both Python CI jobs are configured to run it before dependency installation. The exact script passed a local Python 3.13.5 replay; see the [verification record](arithmetic-flag-control-verification.md) for its Git blob, SHA-256, output and finite scope. Its first exact-head Python 3.10/3.12 CI replay passed in PR #258 (head `b9bdd14888124af0e2df2f14378867d9087984ba`, run 48664795741), merged at `26c741f51cb68f7a8c47b8dbef584e930edfe3e3`. The final archived artifact hashes are pending. No claim of an independently machine-checked proof of this entire manuscript is made.

**AI assistance.** ChatGPT assisted in mathematical exploration, writing, software development and finite checking. The draft and its cited sources require the author's review before external submission.

## References

[1] U. Stuhler, Eine Bemerkung zur Reduktionstheorie quadratischer Formen, Archiv der Mathematik 27 (1976), 604–610.

[2] U. Stuhler, Zur Reduktionstheorie der positiven quadratischen Formen. II, Archiv der Mathematik 28 (1977), 611–619.

[3] D. R. Grayson, Reduction theory using semistability, Commentarii Mathematici Helvetici 59 (1984), 600–634. [DOI](https://doi.org/10.1007/BF02566369). The canonical criterion in Corollary 1.30, p. 613, was inspected in the full-text page image.

[4] B. Casselman, Stability of lattices and the partition of arithmetic quotients, Asian Journal of Mathematics 8 (2004), 607–638. [Author text](https://pazuki.perso.math.cnrs.fr/index_fichiers/stability.pdf), Section 6.

[5] R. Coulangeon and G. Nebe, Slopes of Euclidean lattices, tensor product and group actions, Israel Journal of Mathematics 235 (2020), 39–61. [Preprint](https://arxiv.org/abs/1806.04984v2). Theorem 1.5, Definition 1.6 and Proposition 1.7 refer to the inspected preprint numbering.

[6] M. Baake and P. Zeiner, Geometric enumeration problems for lattices and embedded Z-modules, in M. Baake and U. Grimm (eds.), *Aperiodic Order*, Cambridge University Press (2017), chapter 3, 73–172. [DOI](https://doi.org/10.1017/9781139033862.005); [preprint](https://arxiv.org/abs/1709.07317), Section 3.

[7] M. Baake, R. Scharlau and P. Zeiner, Well-rounded sublattices of planar lattices, Acta Arithmetica 166 (2014), 301–334. [DOI](https://doi.org/10.4064/aa166-4-1).

[8] M. Forst and L. Fukshansky, On lattice extensions, Monatshefte für Mathematik 203 (2024), 613–634. [DOI](https://doi.org/10.1007/s00605-023-01935-x).

[9] D. Dadush and D. Micciancio, Algorithms for the densest sub-lattice problem, Proceedings of the 2013 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), 1103–1122. [DOI](https://doi.org/10.1137/1.9781611973105.79); [author manuscript](https://homepages.cwi.nl/~dadush/papers/min-det.pdf).

[10] U. Shapira and B. Weiss, A volume estimate for the set of stable lattices, Comptes Rendus Mathématique 352 (2014), 875–879. [DOI](https://doi.org/10.1016/j.crma.2014.08.019).

[11] D. Goldstein and A. Mayer, On the equidistribution of Hecke points, Forum Mathematicum 15 (2003), 165–189. [DOI](https://doi.org/10.1515/form.2003.009). Background citation; full theorem not relied on here.
