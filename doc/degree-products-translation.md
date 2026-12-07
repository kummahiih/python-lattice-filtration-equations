# XXXIV. Tensor products, exterior powers, and scaling

Source: [Paper 1, November 2026, printed pp. 55–56](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf), Lemma 10.5. This covers the Tensor products and Scaling clauses. The [proof index](source-proof-index.md) tracks Finiteness separately.

## Worked examples

Take the rank-two Gram matrices $G$ and $H$ with entries $(2,1;1,3)$ and $(2,0;0,3)$. Their determinants are $5$ and $6$. The tensor lattice has rank $4$ and squared covolume $5^2 6^2=900$. In rank three, adjoining a length-squared $4$ axis to $G$ yields Gram determinant $20$. For grade two, the compound Gram on the ordered pairs $01,02,12$ has entries $(5,0,0;0,8,4;0,4,12)$, giving determinant $400$, not $5\cdot8\cdot12=480$. Nonprincipal minors supply the off-diagonal entries that matter.

    >>> from lattice_filtration_equations.degree_products import *
    >>> G, H = ((2, 1), (1, 3)), ((2, 0), (0, 3))
    >>> tensor_certificate(G, H)
    (4, Fraction(900, 1), Fraction(900, 1))
    >>> exterior_certificate(((2, 1, 0), (1, 3, 0), (0, 0, 4)), 2)
    (3, Fraction(400, 1), (2, 2, 2))

For place-wise scaling, use $G$ at a real place and $H$ at a complex place, with respective positive Gram factors $4,64$. The weighted product before taking logs is $4\cdot64^2=2^{14}$. The rank is two, so the weighted determinant ratio is $2^{28}$ and the slope shift, using logs to base two, is $-7/3$. Weighting the places equally would incorrectly give $-2$.

    >>> scaling_certificate((G, H), (4, 64), (1, 2))
    (2, Fraction(16384, 1), Fraction(268435456, 1))
    >>> scaling_certificate((G, H), (4, 64), (1, 1))
    (2, Fraction(256, 1), Fraction(65536, 1))

## Tensor and exterior proofs over the ring of integers

Let $M$ and $N$ be positive-rank Hermitian lattices of ranks $r,s$ over the ring of integers of a number field. Use the induced tensor and exterior metrics of Definition 10.3, the normalized Arakelov degree of Definition 10.4, and the same place weights throughout.

For a tensor pseudo-basis the coefficient ideal at pair $(i,j)$ is $\mathfrak a_i\mathfrak b_j$. Each $\mathfrak a_i$ occurs $s$ times, and each $\mathfrak b_j$ occurs $r$ times. The Gram at a place is the Kronecker product. After unitary diagonalization the eigenvalues are all products of one eigenvalue from each input Gram, with the same multiplicities $s,r$. Thus the Gram determinant is $(\det G)^s(\det H)^r$. Substitution in the pseudo-basis degree formula gives

$$
\deg(M\otimes N)=s\deg M+r\deg N,\qquad
\mu(M\otimes N)=\mu(M)+\mu(N).
$$

For the second identity divide by $rs\gt 0$. This proof does not identify category multiplication with the tensor product of metrics.

For the exterior power, let $1\le g\le r$. Its basis is indexed by the $g$-element subsets $S$ of the $r$ basis indices, and its coefficient ideal at $S$ is the product of the $\mathfrak a_i$ for $i\in S$. Each index belongs to $b=\binom{r-1}{g-1}$ subsets, because removing that index leaves a freely chosen $(g-1)$-element subset of the remaining $r-1$. The Gram is the compound matrix of all minors of size $g$, with rows and columns both indexed by supports. The exterior power of a unitary is unitary for the induced metric, since the determinant of pairings is preserved. After unitary diagonalization the eigenvalues are the products of original eigenvalues over these same supports. Their product is therefore $(\det G)^b$. The same exponent $b$ occurs in both the metric and ideal terms of the degree, hence

$$
\deg(\bigwedge^g M)=b\deg M,\qquad
\mu(\bigwedge^g M)=g\mu(M).
$$

The rank is $\binom{r}{g}$; double-counting incidences gives $rb=g\binom{r}{g}$, which establishes the second identity on division. The exponent in the *determinant* is $b$, not $g$: at rank four and grade two it is three. The runnable check exercises both that case and the top exterior power, where $b=1$. The [upstream tensor and exterior proofs](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Product.lean#L27-L126) use Kronecker and compound determinant laws and explicitly count the ideal factors.

## The category-equation exponent calculation

Let $U$ be the set of labeled basis indices and $\mathcal S$ the distinct support labels. The fully connected frozen rectangle $O*(C(U)*C(\mathcal S))*O$ treats every index as if it occurred in every support. For each index $i$, form its complementary row with columns $S$ not containing $i$. Freeze every row before adding it. Then the following is an actual contextual equality of original terms (with `C(*labels)` denoted by `C(labels)`):

    all = O * (C(U) * C(supports)) * O
    absent = sum_frozen_rows(i, supports_not_containing_i)
    present = sum_frozen_rows(i, supports_containing_i)
    all - absent = present

Here each row is `O*(C(i)*C(columns))*O` and the union starts at ordinary `C()`. Equivalence retains the connector and both interfaces; we do not cancel on open terms. The edges of `present` are exactly the incidence relation. Counting each source row recovers $b$; counting by columns independently gives $g$ incidences per support. This calculation exposes why the *same* multiplicity controls every pseudo-basis ideal factor and every eigenvalue factor. It does not diagonalize a Gram, infer eigenvalues from edge labels, or compute a tensor product via `*`. A square Gram with unchanged incidence and different off-diagonal entries has the same graph but can have different determinants. For the tensor basis the edge rectangle enumerates all pairs, so fixed left and right labels have respectively $s$ and $r$ incident edges; again the metrics are a separate layer.

## Scaling at each place

Let $u_v\gt 0$ scale the Hermitian form at place $v$, not the length itself. The Gram determinant scales by $u_v^r$, since every row of a rank-$r$ Gram is multiplied by $u_v$. The fractional ideal data do not change. With the source's weighted mean and its $-1/2$ factor in (10.2), the degree changes by $-(r/2)\mathrm{mean}_v\ln u_v$. Dividing by $r\gt 0$ gives

$$
\mu(M,uh)=\mu(M,h)-\tfrac12\mathrm{mean}_v\ln u_v.
$$

The checker compares exact determinant ratios at every place and their integer-weighted product without evaluating logarithms. A factor $u_v$ on lengths, in contrast, would scale the form by $u_v^2$. The [upstream scaling proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Scaling.lean#L94-L121) expresses the place family as positive, conjugation-invariant weights on embeddings and then divides the determinant shift by rank.

As a compatibility check, scaling one tensor factor by $u_v$ multiplies the tensor Gram by $u_v$; scaling the primal Gram by $u_v$ multiplies the grade-$g$ compound Gram by $u_v^g$. Their slope shifts therefore match the two slope formulas. This is a metric calculation, not an equality of unlabeled graph terms. The proofs above are already short: the category-equation layer makes the two exponent counts inspectable but does not reduce the determinant or norm work.

The local Lean additions check only cleared integer slope arithmetic and composition of supplied rank-scaled losses. Python covers exact rational Gram determinants and the original frozen graph identities, not operations over actual number fields, Lean/Python correspondence, or full local metric formalization. Run `python -m lattice_filtration_equations.degree_products`.

**Next:** Finiteness in Lemma 10.5. Read the upstream reduction and its Euclidean exterior/discreteness proof; then verify how a degree lower bound becomes a height upper bound. This is the remaining existence input to the printed proof of Theorem 10.7.

**Python example source:** [`degree_products.py`](../src/lattice_filtration_equations/degree_products.py)
