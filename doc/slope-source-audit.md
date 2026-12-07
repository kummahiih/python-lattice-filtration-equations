# XXXI. Auditing the slope translation and proving the parallelogram rule

Sources: November 2026 [Paper 1, §§10.1–10.4, printed pp. 53–59](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf), [source and proof index](source-proof-index.md), and the [pinned original category algebra](https://github.com/kummahiih/python-category-equations/tree/77fe468c8b05159eb74de25540d649afc9f26395). This chapter checks XXX against the actual PDF and translates both parts of Lemma 10.10. The upstream Lean proofs were read, not rebuilt in this increment.

## Worked example before the general argument

In standard $\mathbb Z^2$ take $u=(1,0)$ and $v=(1,2)$. The lines $W=\mathbb Zu$, $V=\mathbb Zv$ are primitive. They meet at zero, their sum has index 2, and its saturation $Y$ is the whole lattice. The quotient map $Y\to Q=Y/V$ in integral coordinates is $(x,y)\mapsto 2x-y$. Its kernel is $V$, and it is surjective since its coefficients are coprime. Its restriction to $W$ has image $2Q$. Orthogonal projection sends $u$ to $(4/5,-2/5)$, with squared norm $4/5$. The quotient generator has squared norm $1/5$.

    >>> from lattice_filtration_equations.slope_source_audit import *
    >>> parallelogram(((1, 0), (0, 1)), (1, 0), (1, 2))
    (2, Fraction(4, 5), Fraction(4, 5), Fraction(5, 1), True, True)

The squared covolume ratio is $5$: the degree surplus is $\frac12\ln 5=\ln 2+\frac12\ln(5/4)$. Neither the index nor projection is an equality here. Orthogonal coordinate lines in a split basis instead give $1$ for both factors.

    >>> parallelogram(((2, 0), (0, 3)), (0, 1), (1, 0))
    (1, Fraction(3, 1), Fraction(1, 1), Fraction(1, 1), True, True)

## Lemma 10.10(a): the quotient diamond and the degree ledger

Let $M$ be a Hermitian lattice over the ring of integers $\mathcal O$ of a number field. Use the normalized Arakelov degree of Definition 10.4. For saturated $W,V\subseteq M$, put $K=W\cap V$, $Y=\mathrm{sat}_M(W+V)$, $P=W/K$, and $Q=Y/V$, with the induced sublattice and quotient metrics. If $W\subseteq V$, then $K=W$ and $Y=V$; the requested inequality is equality. The argument below concerns the nonzero quotient case.

1. The restriction of $Y\to Q$ to $W$ has kernel $K$. Thus it factors uniquely through $P$ as an injective $\mathcal O$-linear map $j:P\to Q$. After extending scalars to the fraction field, $Y_E=W_E+V_E$, so $j_E$ is onto. Its image $J=j(P)$ has finite index in $Q$; rational surjectivity does not make the integral map surjective.
2. At every Archimedean place, represent a class in $P_v$ by the shortest representative $w$ in $W_v$, perpendicular to $K_v$. Then $j_v$ sends it to the orthogonal projection of $w$ perpendicular to $V_v$ in $Y_v$. Its norm is at most that of $w$. Thus $\lVert j\rVert_v\le 1$. This uses the quotient metrics at both ends.
3. Put $s=\mathrm{rk} P=\mathrm{rk} Q\gt 0$. Lemma 10.5 (Images) gives $\deg P\le\deg J+s \mathrm{mean}_v\ln\lVert j\rVert_v\le\deg J$. Lemma 10.5 (Index) gives $\deg J=\deg Q-[E:\mathbb Q]^{-1}\ln[Q:J]\le\deg Q$. Keep the two inequalities separate.
4. Lemma 10.5 (Additivity) gives $\deg W=\deg K+\deg P$ and $\deg Y=\deg V+\deg Q$. Substitute the two inequalities into the additivity ledger:

$$
\deg K+\deg Y-\deg W-\deg V=(\deg Q-\deg J)+(\deg J-\deg P)\ge0.
$$

This follows the printed proof (p. 59). In [upstream Lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Laws.lean#L20-L91), the canonical map uses quotient matrices; the proof establishes injectivity, uses rank modularity and saturation to compare the ranks, specializes the image inequality to norm bound one, then applies the same-rank degree inequality. The final addition is separate from the metric steps.

The contribution of the original category terms is a checked presentation of the factorization graph. Let `B = C(P,Y)` and `D = O*(C(W)*C(Q))*O`. With fixed parentheses, the following equality holds for the frozen terms:

    (O*((C(W)*(B + I))*C(Q))*O) - D
      = O*((C(W)*B) + (B*C(Q)))*O

The product on the left first exposes both intermediate labels as well as $W$, because of `I`. Multiplying by `C(Q)` introduces the four side edges together with $W\to Q$; subtracting the frozen direct edge leaves the diamond. The caps remove the live interfaces before comparison. This identifies the two paths needing comparison without asserting unrestricted associativity. It does not identify their composites: the typed equality is $j\circ q_W=q_Y\circ i$, proved by the quotient universal property and checked independently by matrix multiplication in the example. The example changes one matrix without changing the graph, and rejects the typed equality. Moreover a *commuting* square need not be a metric quotient square:

    >>> expansiveness_control()
    (True, True, Fraction(4, 1), Fraction(1, 4))

In that control the rank-one map is unimodular but expands lengths by 2. Thus the volume inequality reverses, despite the identical graph pattern and verified path equality. Do not equate any typed zero map with the graph literal `O`.

For the Euclidean two-line slice, write $a=\langle u,u\rangle$, $b=\langle u,v\rangle$, $c=\langle v,v\rangle$, and let $G$ be the ambient Gram. With $\delta=\det[u\ v]$, the exact checks are

$$
\|j(u)\|^2=a-b^2/c=\delta^2\det G/c,\qquad
\frac{ac}{\det G}\frac{\|j(u)\|^2}{a}=\delta^2.
$$

These isolate the contraction and index factors without numerical logarithms. The original proof is already short. The graph expression helps isolate and reuse the shape of the commuting square; it adds a separate interface check and does not shorten the exterior-power or degree argument.

## Lemma 10.10(b): saturation of a line

For $0\ne x\in M$, write $\ell=M\cap Ex=\mathfrak a x$. The coefficient ideal $\mathfrak a$ contains $\mathcal O$ since every $\mathcal O$-multiple of $x$ lies in $M$. Consequently $\mathrm{Nm}(\mathfrak a)\le1$; Definition 10.4 then gives $\deg\ell=-\mathrm{mean}_v\ln\|x\|_v-[E:\mathbb Q]^{-1}\ln\mathrm{Nm}(\mathfrak a)\ge-\mathrm{mean}_v\ln\|x\|_v$. Equivalently, apply Index to $\mathcal O x\subseteq\ell$. The edge `C(Ox)*C(line)` records this inclusion, but cannot distinguish strict from equality without the index (and its name `Ox` is an ordinary label). Over $\mathbb Z$, the index is the gcd of the integer coordinates, and the squared primitive norm times its square is the original squared norm:

    >>> line_saturation(((1, 0), (0, 1)), (2, 4))
    (2, Fraction(5, 1), Fraction(20, 1))
    >>> line_saturation(((1, 0), (0, 1)), (1, 2))
    (1, Fraction(5, 1), Fraction(5, 1))

## Audit of Chapter XXX

| Obligation | Result against the printed proof |
| --- | --- |
| Definitions and sign | 10.3–10.4 use all Archimedean places and the normalized fractional-ideal degree; minus log covolume is the Euclidean specialization, not the general definition. Zero has degree zero and the two infinite slope extrema. |
| 10.5 → 10.6 | The vanishing chain is faithful after specifying the mean of log norms, saturation of the kernel and the Index comparison of image with saturation. Strictness of the target bound is essential. |
| 10.7(a,b) | The paper uses Finiteness and Index for existence of a maximum and excludes larger-rank ties above it. For greatestness it uses the vanishing comparison, not supermodular join closure. High $Y$ and score competitors can be unsaturated; the finite graph uses only saturated labels. |
| 10.7(c,d) | The paper proves monotonicity via the identity map and proves both chain bounds via repeated vanishing and quotient factorization. XXX's rank penalty and split score inequality are alternatives using Lemma 10.10(a), not dependencies of the printed proof. |
| 10.8(a,b) | The interval partition is faithful for $M\ne0$ with one open endpoint. The printed role identity also includes the negative maximal slope of the dual stage. |
| 10.8 characterization, 10.9 | Fixed-rank maxima suffice to compute the upper boundary even though the full point set can be infinite. A stage is the right endpoint of an exposed upper face. Conversely a uniquely exposed vertex forces the saturated subobject to be the greatest optimizer by rank and inclusion. The polygon and successive-slope definitions are separate from the finite graph. |
| 10.8(c), 10.1 | Pass to the dual in reverse order using quotient/subobject isometries, or to an interval subquotient using the inherited metrics. The theorem is first derived over $\mathbb Z$; in Definition 9.3's module setting, cyclotomic invariance implies each rational span is a vector space over the fraction field, so every strict rank increment is a positive multiple of its degree. |

Next proof block: **Lemma 10.5 (Additivity, Index and Images)**. It is the common metric dependency of both 10.6 and 10.10; finishing it will replace three currently external inputs with explicit determinant and index certificates. The other parts of 10.5 are indexed separately. Here the exact runnable slice is rank two over $\mathbb Z$; the Lean additions check only the conditional integer degree ledger, not the full metric theorem or Python correspondence.

Run `python -m lattice_filtration_equations.slope_source_audit` and `python -m doctest -v doc/slope-source-audit.md`.

**Python example source:** [`slope_source_audit.py`](../src/lattice_filtration_equations/slope_source_audit.py)
