# CCXXVIII — Canonical lattice filtrations and neural network compression

[Structural recovery](structural-recovery.md) · [Coordinate views](coordinate-excess-entropy.md) · [Forced stages](forced-stages.md) · [Annotated sources](../neighbors.md#neural-network-compression)

[Published paper (v1)](https://certxiv.org/abs/certxiv:2701.00007v1) · [PDF](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf) · [Proofs and sources](../paper/README.md#can-a-lattice-filtration-improve-channel-pruning) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence)

**Theorem candidate.** Fix $K\ge1$. In every finite linear layer with
positive definite input second moment and normalized inverse Gram
condition number at most $K$, delete channels in order of increasing
coordinate polygon slope. Break ties in any fixed order. After refitting,
at **every** deletion budget the squared output error is at most

```math
A(K)=\frac{(K+1)^2}{4}
```

times the best error at that budget. No smaller uniform factor works,
even if we ask only about exposed stages and the two polygons coincide.

**Strategy.** Price each dimension by the slope at which it enters.
Convert log volume to a bound on a one-channel regression error, then
bound the interaction of simultaneous deletions. To test sharpness,
make a single output see the worst direction in each of two competing
blocks while the many other directions set their covolumes.

Both assertions hold. The [gap theorem](#how-much-does-a-slope-gap-buy)
also gives the exact worst factor with a prescribed minimum jump.
There is a cost to respecting the flag. Sorting one-channel errors
has sharp factor $K$. The advantage of the polygon is that its
ordinates alone give a [distortion estimate for every budget](#what-the-polygon-predicts)
and its slopes solve a [precision allocation problem](#spending-precision-on-lattice-directions).

The [testable algorithm](#test-the-pruning-algorithm) uses the flag
to propose a deletion order and compares it with individual scoring.
It obtains a single hierarchy with the better worst-case bound $K$.
An [information separation](#what-individual-sensitivities-cannot-see)
shows why the proposal can help even when all individual scores agree.

## Which question is new here?

[CCXXVI](coordinate-excess-entropy.md) and [CCXXVII](forced-stages.md)
ask which readings determine a canonical stage. Suppose we know the
stage. How much does it cost to discard all its channels? A thin
parallelepiped can contain a long edge, and several errors can reinforce
one another at the output. Both effects matter.

The [primary sources](../neighbors.md#neural-network-compression)
separate several uses of geometry.

- ZipLM gives the block deletion formula. El Halabi, Srinivas and
  Lacoste-Julien bound the explained energy of retained sets. A fixed
  fraction of explained energy can leave an arbitrarily large multiple
  of the optimal residual. Das and Kempe supply the spectral comparison
  behind the individual-score baseline.
- QuIP# uses a lattice codebook. NestQuant nests lattices of the **same**
  rank by finite index. Zhang and colleagues learn group quantizers.
  Kohli and colleagues use lattice projections in training. In the
  GPTQ analyses of Chen and colleagues and of Birnick, activation data
  specify the metric for rounding weights. WaterSIC studies coding
  length and distortion under a weight model.
- A principal partition is a Harder–Narasimhan chain on a Boolean
  lattice. Sandhu uses a stability function on training modes. Neither
  a time order of learned representations nor a sequence of finer
  codebooks by itself supplies the increasing-rank saturated
  sublattices of a Euclidean covolume filtration.

The chain, reconstruction identity, spectral comparison and
nearest-plane cell calculation are established tools. The proposed
contributions here are the sharp comparisons for **deleting the
coordinate stages**, the observation test for joint losses and the
precision result below. See the [Lean proof map](../lean/README.md#neural-compression)
for exactly which steps have been checked. The chapter makes no priority
or practical performance claim. All logarithms are natural.

## The layer and its lattice

Let $y=Wx$ with $W\in\mathbb R^{m\times d}$ and
$H=\mathbb E[xx^\top]\succ0$. Use linear refits without intercept.
Then the expected squared output error is

```math
\mathcal D(W,\widehat W)=
\mathrm{tr}((W-\widehat W)H(W-\widehat W)^\top).
```

Discard zero columns and their inputs **before** defining the problem.
This fixes the pool of possible regressors. An unused but correlated
input could help a refit if it were kept. Assume $d\ge1$ after this
step. Set $D_{ii}=\lVert W_{:i}\rVert_2$, $z=Dx$, $U=WD^{-1}$ and
$I=\lbrace1,\ldots,d\rbrace$. The columns $u_i$ of $U$ are unit vectors.

```math
G=DHD,\qquad M=H^{1/2}D\mathbb Z^d,\qquad
C(S)=\tfrac12\ln\det G_{SS},\qquad C(\varnothing)=0.
```

For a row transposed to a column $w$, a replacement on a grid
$D\mathbb Z^d$ measures squared Euclidean distance from $H^{1/2}w$
to the corresponding point of $M$. For pruning we instead use the
same basis to label channel subsets.

The basis columns indexed by $S$ generate the entire lattice section
in their span, so $C$ is its log covolume. Let $P$ be the lower convex
envelope of rank and log covolume over **all** saturated sublattices.
$P_{\mathrm{coord}}$ uses only these sections. Thus $P\le P_{\mathrm{coord}}$.
The coordinate choice depends on the marked input channels.

By Hadamard–Fischer, $C$ is submodular. Minimize
$C(S)-\lambda |S|$ over all subsets, allowing negative prices. At a tie
take both the intersection and the union of all minimizers. In increasing
price order the distinct extremes give the vertices

```math
\varnothing=S_0\subsetneq S_1\subsetneq\cdots\subsetneq S_k=I.
```

Indeed, at two prices $\lambda\lt\mu$, compete against the intersection
at the first and the union at the second. For winners $A,B$ this gives
$(\mu-\lambda)|A\setminus B|\le0$. At one price both operations
preserve optimality. Supporting lines now give the endpoint assertion,
including a tie at price zero. See the [general proof](structural-recovery.md#1-the-full-filtration).

Write $\mu_j$ for the slope on the edge ending at $S_j$. Give each
$i\in S_j\setminus S_{j-1}$ the label $\ell_i=\mu_j$ and squared
scale $\tau_i=\exp(2\ell_i)$. A refinement orders the labels
nondecreasingly. Its first $r$ indices form $F_r$.

**When is this the Euclidean flag?** Equality of polygons is equivalent
to every full stage being coordinate, or to semistability of each
successive projected block. A block of slope $\mu$ is semistable
if every sublattice of rank $p$ has log covolume at least
$p\mu$. To see sufficiency, intersect a competing sublattice with
the prefix spans. At each step projection off the entire previous
span can only reduce volume compared with projection off the previous
intersection. The successive image ranks sum to the competitor rank.
Filling them in increasing slope order gives the coordinate polygon
as a lower bound. Conversely a cheaper sublattice in a projected
block lifts, together with the preceding stage, to a point below
the edge. This is the [quotient argument of CCXXVI](coordinate-excess-entropy.md#a-test-for-what-the-coordinate-chain-misses)
in a marked basis. The [strict local criterion](slope-polygon-criterion-translation.md)
can also certify one full stage using bounds at neighboring ranks.

## Refitting and individual scores

For deleted $R$ put $T=I\setminus R$ and $P_0=G^{-1}$. Refitting
all retained columns means predicting $U_R z_R$ linearly from $z_T$.
The normal equations give the additional coefficient
$U_R G_{RT}G_{TT}^{-1}$ on $z_T$. The residual second moment of
$z_R$ is the Schur complement

```math
G_{R\mid T}=G_{RR}-G_{RT}G_{TT}^{-1}G_{TR}
=((P_0)_{RR})^{-1}.
```

For empty $T$ drop the correction. Thus

```math
L(R)=\mathrm{tr}(U_R G_{R\mid T}U_R^\top),
\qquad L^\star(r)=\min_{|R|=r}L(R).
```

Take $L(\varnothing)=0$. Every nonempty deletion has positive loss.
In [ZipLM, equations (1)–(3)](https://proceedings.neurips.cc/paper_files/paper/2023/file/ced46a50befedcb884ccf0cbe8c3ad23-Paper-Conference.pdf#page=3)
samples are columns of $X$. Using $XX^\top/N$ instead of $XX^\top$
divides the score by the sample count $N$. Algorithm 1 uses
$2XX^\top+\lambda I$, giving a factor $2N$ at zero damping.
Nonzero damping changes the metric. Conjugation by $D$ gives the
normalized formula above.

Put $`s_i=1/(P_0)_{ii}=L(\lbrace i\rbrace)`$,
$E=\mathrm{diag}(\sqrt{s_i})$, $Q=E P_0 E$ and $V=UE$.
Equivalently, $`Q_{ij}=(P_0)_{ij}/\sqrt{(P_0)_{ii}(P_0)_{jj}}`$.
It has unit diagonal, $G=E Q^{-1}E$ and

```math
L(R)=\mathrm{tr}(V_R Q_{RR}^{-1}V_R^\top).
```

In particular if $a,b$ are the extreme eigenvalues of $Q$,
$a\le1\le b$, and with $s(R)=\sum_{i\in R}s_i$,

```math
\frac{s(R)}{b}\le
\frac{s(R)}{\lambda_{\max}(Q_{RR})}\le L(R)
\le\frac{s(R)}{\lambda_{\min}(Q_{RR})}\le\frac{s(R)}a.
```

This follows by diagonalizing the principal block. Equivalently,
$E P_0 z$ has Gram $Q$ in the second-moment inner product and its
cross moment with $y$ is $V$. Apply the regression comparison of
[Das and Kempe, Lemma 17](https://jmlr.org/papers/volume19/16-534/16-534.pdf#page=17)
row by row. Hence sorting the **smallest** $s_i$ first gives factor
$b/a$ at every budget without any filtration.

## What the polygon predicts

For $i\notin A$ define the linear replacement error
$e_i(A)=G_{ii}-G_{iA}G_{AA}^{-1}G_{Ai}$. Multiplication by $u_i$
preserves the error because it has unit norm. Additional predictors
can only help. The log determinant increment is $\tfrac12\ln e_i(A)$.
If $S$ wins at $\lambda=\tfrac12\ln t$, deleting one insider or
adjoining one outsider gives

```math
e_i(S\setminus\lbrace i\rbrace)\le t\quad(i\in S),
\qquad e_i(S)\ge t\quad(i\notin S).
```

Thus for nonempty $R\subseteq S$ the preceding upper bound is at most
$|R|t/\lambda_{\min}(Q_{RR})$. Using **both** endpoint winners at each
edge price gives more. Since $s_i=e_i(I\setminus\lbrace i\rbrace)$,

```math
s_i\le\tau_i\le G_{ii}=s_i(Q^{-1})_{ii}\le h s_i,
\qquad h=\frac{(K+1)^2}{4K},\qquad b/a\le K.
```

Indeed the chord above $1/x$ on $[a,b]$ gives
$(Q^{-1})_{ii}\le(a+b-1)/(ab)$ by the unit diagonal.
Use $a+b-1\le(a+b)^2/4$ and monotonicity in $b/a$.
This is the Kantorovich inequality. One can retain the individual
diagonal factors throughout.

**Theorem 1 (all budgets).** Let $T_r$ be the sum of the $r$ smallest
$\tau_i$, counting multiplicities. It is read directly from the
unlabeled coordinate polygon by exponentiating twice each unit
increment and summing. For every refinement and every $1\le r\le d$,

```math
\frac{T_r}{b h}\le L^\star(r)\le L(F_r)\le\frac{T_r}a,
\qquad
\frac{L(F_r)}{L^\star(r)}\le K h.
```

**Proof.** Every $r$-set pays at least $T_r/h$ in individual scores.
The prefix pays at most $T_r$. Apply the spectral comparison.
For any $R$, the sharper joint upper bound uses
$\sum_{i\in R}\tau_i$ in place of $|R|t$ when $R\subseteq S$.

For a bound using only $K$, apply the same proof with
$h_0=(a+b-1)/(ab)$ in place of $h$. Then $b h_0\le b/a$
and $1/a\le b/a$. Hence

```math
T_r/K\le L^\star(r)\le L(F_r)\le K T_r.
```

If only $P$ and an upper bound $\delta$ on
$\max(P_{\mathrm{coord}}-P)$ are available, define $T_r^P$ by the
same rule. The difference of two successive discrepancies lies in
$[-\delta,\delta]$. Substitute $e^{-2\delta}T_r^P$ on the left and
$e^{2\delta}T_r^P$ on the right. [CCXXVI](coordinate-excess-entropy.md#a-test-for-what-the-coordinate-chain-misses)
bounds $\delta$ by the sum of quotient defects. The values estimate
the curve. Selecting the channels also requires labels.

**Both separate constants are sharp.** Take $r=d=n$, $s_i=1$,
all $u_i=1$ and $Q$ with eigenvalue $v$ on the constant vector and
$(n-v)/(n-1)$ on its orthogonal complement. Choose their ratio to be
$K$ or $1/K$, so $v$ tends to $K$ or $1/K$. Then $L(I)=n/v$
and $T_n/n=(\det Q)^{-1/n}\to1$ by the symmetry lemma below.
For each fixed $K$ this also has $P=P_{\mathrm{coord}}$.

## How much does a slope gap buy?

For a proper nonempty stage $S=S_j$ set
$g_j=\exp(2(\mu_{j+1}-\mu_j))$. For $g\ge1$ let $A(K,g)$ be the
supremum of $L(S_j)/L^\star(|S_j|)$ over such stages with $g_j\ge g$
and all dimensions, input laws and weights satisfying Theorem 1.
The final stage always has ratio one.

**Theorem 2 (sharp gap bound).** Put $w=h/g$. Then

```math
A(K,g)=
\begin{cases}
K w & w\ge1, \cr
\left(\dfrac{\sqrt h(1+w)+\sqrt{h(1+w)^2-4w}}{2}\right)^2
 & 0\lt w\le1 .
\end{cases}
```

Both branches remain sharp with $P=P_{\mathrm{coord}}$ and one output.
In particular $A(K)=A(K,1)=Kh$. As $g$ tends to infinity the factor
decreases to $h$, which exceeds one for $K\gt1$. Forcing the score
order across a large gap still allows interactions with common channels.

### Comparing two deletions

Write $S=X\cup A$ and a rival $R=X\cup B$ of the same size, with
$X,A,B$ disjoint. The case $S=R$ is immediate. The slope bounds give

```math
\lVert V_A\rVert_F^2=s(A)\le w s(B)=w\lVert V_B\rVert_F^2.
```

If $w\ge1$, this implies $s(S)\le w s(R)$, proving the first
upper bound. For $w\le1$ it gives factor $K$. We improve that factor
by keeping track of the overlap.

Regard matrices as vectors with the Frobenius inner product. Write
$\lVert p\rVert_Q^2=\mathrm{tr}(pQp^\top)$. Completing the square,
or using Cauchy–Schwarz in this metric, gives

```math
L(S)=\max_{p\ne0,\ \mathrm{supp}(p)\subseteq S}
\frac{\langle V,p\rangle^2}{\lVert p\rVert_Q^2}.
```

Here support refers to columns. Take a maximizer of Frobenius norm
one. Set $c=\lVert p_X\rVert_F^2$. Make $q$ supported on $R$ with
$q_X=p_X$ and $q_B$ parallel or antiparallel to $V_B$, of norm
$\sqrt{w(1-c)}$. Choose the sign to reinforce the common term.
Then $|\langle V,q\rangle|\ge|\langle V,p\rangle|$,
$\langle p,q\rangle=c$ and $u=\lVert q\rVert_F^2=w+(1-w)c$.
It suffices to bound $\lambda=\lVert q\rVert_Q^2/\lVert p\rVert_Q^2$.

On vectorizing, the metric has condition number at most $K$.
The two possibly nonzero eigenvalues of $qq^\top-\lambda pp^\top$
are

```math
\nu_\pm=\tfrac12\left(u-\lambda\pm
\sqrt{(u+\lambda)^2-4\lambda c^2}\right).
```

They straddle zero. The trace against the metric is zero, so
$K\nu_++\nu_-\ge0$ by bounding each Rayleigh quotient. For
$\lambda\gt u$ squaring this inequality gives the following bound,
which also holds trivially for $\lambda\le u$,

```math
\lambda\le u+\omega\sqrt{\lambda}\sqrt{u-c^2},
\qquad \omega=(K-1)/\sqrt K.
```

Write $t=c-(1-w)/2$. Then $u-c^2=(1+w)^2/4-t^2$.
Maximizing the right side by Cauchy–Schwarz gives

```math
\lambda\le(1+w^2)/2+
\tfrac12(1+w)\sqrt{(1-w)^2+\omega^2\lambda}.
```

For $\lambda\ge1$ and $w\le1$, squaring yields
$(\lambda+w)^2\le h(1+w)^2\lambda$. Solving for $\sqrt\lambda$
gives the second bound. Its right side is at least one, so
$\lambda\lt1$ is harmless. At the upper root and $K\gt1$ equality in
the maximization is realized by

```math
c=\frac{1-w}{2}+
\frac{(1+w)(1-w)}{2\sqrt{(1-w)^2+\omega^2\lambda}}.
```

This lies in $[0,1)$, including $c=0$ at $w=1$.

### Realizing the bound in a Euclidean flag

First a useful **symmetry lemma**. A block of size $n\ge2$ invariant
under all coordinate permutations, with eigenvalue $l$ on constants
and $v$ on their orthogonal complement, is semistable if
$n\ge\max(l/v,v/l)$. Indeed a proper first canonical span must be
permutation invariant by uniqueness. A nonconstant vector and a
transposition yield a nonzero multiple of a coordinate difference,
whose orbit spans the sum-zero hyperplane. The only possible proper
nonzero spans are therefore that hyperplane and the constant line.
Their saturated squared covolumes are $n v^{n-1}$ and $n l$,
respectively, by taking differences from the last basis vector and
the primitive all-ones vector. Both are at least the corresponding
powers of $(l v^{n-1})^{1/n}$. Neither can start a strict jump.

For $K=1$, $Q$ is the identity and the result follows by sorting.
Suppose $K\gt1$. Put

```math
a=\frac2{K+1},\qquad b=\frac{2K}{K+1},
\qquad a+b=2,\qquad ab=1/h.
```

We construct the worst two directions first. For $w\ge1$ take
$c=0$ and $\lambda=Kw$. Otherwise take the upper root and maximizing
$c$ above. In the space of block means indexed by $X,A,B$ put

```math
p=(\sqrt c,\sqrt{1-c},0),\qquad
q=(\sqrt c,0,\sqrt{w(1-c)}).
```

Omit $X$ whenever $c=0$. Let $J$ be the orthogonal projection onto
the positive eigenline of $qq^\top-\lambda pp^\top$ and
$F=aI+(b-a)J$. By equality in the trace bound,
$q^\top Fq=\lambda p^\top Fp$. For $c=0$ this simply puts $a$ on
$A$ and $b$ on $B$. Set $f=Fq$. Then $f_B\gt0$ and, when present,
$f_X\gt0$. Indeed the positive eigenvector is proportional to
$q-\lambda c p/(\nu_++\lambda)$, whose scalar product with $q$ and
whose indicated coordinates are positive.

We need individual unit diagonals as well as this prescribed action
on means. Use blocks $X,A,B,C'$ in that order. Take $A,B,C'$ of size
$n$ and, when present, $X$ of size $m_n$ with

```math
m_n/n\longrightarrow (f_X/f_B)^2/w.
```

Call the orthogonal complement of the constants in a block its contrast space.
On the normalized constant vectors use $F\oplus[1]$ for $Q$.
On the contrast space of each block $i$ of size $n_i$ use the scalar
$d_i=1+(1-F_{ii})/(n_i-1)$, reading $F_{C'C'}=1$.
This makes every diagonal entry one. Couple just the sum-zero spaces
of $B,C'$ by $(b-1-n^{-1/2})$ times the identity under the natural
identification. For large $n$ the spectrum lies in $[a,b]$.
Indeed those two diagonal scalars differ from one by $O(1/n)$
and the coupling leaves a margin $n^{-1/2}$ at each endpoint.

For $0\lt\epsilon\lt1/3$ give all coordinates in each block the
same score, respectively

```math
1-2\epsilon,\quad 1-\epsilon,\quad
(1+\epsilon)g/h,\quad 2g .
```

Use $G=E Q^{-1}E$, $H=G$ and $W$ a row of ones. This realizes the
announced scores and $D=I$. A centered Gaussian realizes the input
moment.

**Check the full polygon.** After projecting off preceding blocks,
the remaining Gram is $E_T Q_{TT}^{-1} E_T$ for the remaining suffix
$T$. Its first diagonal block is the quotient Gram. Each such block
is scalar on constants and on their orthogonal complement. Its
constant eigenvalue stays between fixed positive bounds. The other
eigenvalue, hence also the squared covolume to the power $1/n_i$,
tends in order to

```math
1-2\epsilon,\quad 1-\epsilon,\quad (1+\epsilon)g,\quad 2g.
```

For $B$ the inverse on paired contrasts has limiting diagonal
$1/(1-(b-1)^2)=h$. For $C'$ the coupling has already been removed.
The symmetry lemma applies for all sufficiently large $n$. The limits
are strictly ordered, so the two polygons agree and $S=X\cup A$
is exposed with gap ratio at least $g$.

**Check the loss.** On the means divide $V$ by $\sqrt{n s_B}$,
where $s_B$ denotes the common score in $B$. First send $n$ to infinity,
then $\epsilon$ to zero. On $X,A,B$ the normalized vector tends to
$(f_X/f_B,\sqrt w,1)$. There are no contrast components. Hence
its inner products with $p$ and $q$ agree in the limit. On $X,B$
it equals $(Fq)_{X,B}/f_B$ in the limit, making $q$ a maximizing
test for $R=X\cup B$. Testing $S$ with $p$ thus gives a limiting
ratio at least $q^\top Fq/(p^\top Fp)=\lambda$. This proves sharpness
since the optimum can only beat $R$.

At $g=1$ the construction needs just three blocks. The first block
amplifies its individual costs by $1/a$. The rival scores approach
$1/h$ while their joint cost per score is $1/b$. This accounts for
both factors in $A(K)$.

## What changes with the output directions?

**Fixed polygons alone give no factor.** Fix any $0\lt x\lt y\lt z$.
Use three basis vectors of squared lengths $x,y,z$ in orthogonal
directions, then add $N$ times the second to the third, for integer
$N$. Take their Gram as $H$ and $W=I$. The lattice and prefix
sublattices are unchanged, with rank-one quotient squared lengths
$x,y,z$. Both polygons and all gaps are fixed. Yet $s_1=x$ and
$s_2=yz/(z+N^2y)\to0$. The first stage can be arbitrarily bad.
Even the output directions here are orthogonal.

**Orthogonal outputs.** If $U^\top U=I$ the exact counterpart of
$A(K)$ is $h^2$. Indeed

```math
s(R)\le L(R)=\sum_{i\in R}s_i(Q_{RR}^{-1})_{ii}\le h s(R)
```

by the unit diagonal and the same chord bound. Theorem 1's score
comparison gives $h^2$. For sharpness take two independent pairs
$(X,A),(B,C')$ of single coordinates, each with normalized precision
diagonal one and off-diagonal $\rho=(K-1)/(K+1)$. Put
$s=(\eta/h,1,g/h,2g)$ with $0\lt\eta\lt1\lt g$.
The successive squared projected lengths are $\eta,1,g,2g$,
so there is full polygon agreement. With $W=I$ and $H=E Q^{-1} E$,
deleting $X,A$ costs $\eta+h$ and deleting $X,B$ costs
$(\eta+g)/h$. Take $\eta$ to zero and $g$ down to one.

The following exact check uses $K=3$, $\eta=1/4$ and $g=9/8$.
It computes the losses from the principal precision blocks and
the projected lengths separately.

```pycon
>>> from sympy import Matrix, Rational as F, diag
>>> pair = Matrix([[1, F(1, 2)], [F(1, 2), 1]])
>>> Q = diag(pair, pair)
>>> s = [F(3, 16), 1, F(27, 32), F(9, 4)]
>>> def loss(R):
...     return (diag(*(s[i] for i in R)) * Q.extract(R, R).inv()).trace()
>>> loss([0, 1]), loss([0, 2])
(19/12, 33/32)
>>> from math import prod
>>> volumes2 = [prod(s[:j]) * Q.inv()[:j, :j].det() for j in range(5)]
>>> [v/u for u, v in zip(volumes2, volumes2[1:])]
[1/4, 1, 9/8, 9/4]

```

**When a gap forces optimality.** For orthogonal outputs a sufficient
condition for a stage to be exactly optimal is

```math
g_j\ge g_\star(K)=\frac{4(K^2+K+1)^3}{27K^2(K+1)^2}.
```

This threshold is sharp. Normalize the last squared scale in $S$ to
one by common rescaling. Use the actual extremes $a,b$ and
$h_0=(a+b-1)/(ab)$. In the preceding overlap notation,
$L(R)-L(X)\ge |B|g_j/h_0$ since adjoining coordinates only increases
the common diagonal entries of the inverse principal block. For
$N=Q_{SS}^{-1}$, eliminating $A$ in $N$ gives $Q_{XX}^{-1}$. Thus

```math
L(S)-L(X)=
\mathrm{tr}\left(N_{AA}^{-1}(N E_S^2 N)_{AA}\right)
\le |A|\left(\frac{a+b}{ab}-\frac1{ab h_0}\right).
```

Here $E_S$ is the restricted diagonal. Use $E_S^2\preceq I$,
$abN^2\preceq(a+b)N-I$ by diagonalization, and
$\mathrm{tr}(N_{AA}^{-1})\ge |A|/h_0$ by the arithmetic-harmonic
mean inequality. It suffices that $g_j$ dominate
$((a+b)h_0-1)/(ab)$. Writing $k=b/a$ and $u=1/b$, this is

```math
(k^2+k+1)u^2-k(k+1)u^3.
```

Its maximum over $1/k\le u\le1$ occurs at
$2(k^2+k+1)/(3k(k+1))$ and equals $g_\star(k)$. This increases with
$k\ge1$ since it is $4(t+1)^3/(27(t+2))$ for $t=k+1/k$.

For necessity take $k=K\gt1$ and these maximizing $a,b$.
Use two independent groups, each a singleton and a block of size $n$.
On the singleton and the normalized block mean put the following
precision matrix, with eigenvalues $a,b$,

```math
\begin{pmatrix}
1 & \sqrt{(1-a)(b-1)} \cr
\sqrt{(1-a)(b-1)} & a+b-1
\end{pmatrix}.
```

Use $1+(2-a-b)/(n-1)$ on each contrast space to give $Q$ unit
diagonal. Call the pairs $(A,X)$ and $(B,C')$ with singletons $A,B$.
For $0\lt\epsilon\lt1$ and $1\lt g\lt g_\star(K)$ assign scores in order $X,A,B,C'$
equal to $1-\epsilon,1,g/h_0,2g$, and use orthogonal outputs as above.
The squared scales in this order tend to $1-\epsilon,1,g,2g$,
the middle two being exact. The symmetry lemma gives full agreement
for large $n$. Deleting $B$ together with $X$ adds exactly $g/h_0$.
Deleting $A$ with $X$ attains the upper increment bound as
$\epsilon\downarrow0$, since $N_{AA}=h_0$ and the two-dimensional
part has only endpoint eigenvalues. The error from $E_X^2$ is at
most $\epsilon/a^2$ since $h_0\ge1$. Thus sufficiently small
$\epsilon$ and large $n$ give a strict failure at gap $g$.

More generally if $\alpha I\preceq U_R^\top U_R\preceq\beta I$
on all sets under comparison, with $\alpha\gt0$, comparison with
the orthogonal trace gives factor $(\beta/\alpha)h^2$ as well as
Theorem 1. This extra assumption can fail for wide layers.

## Which observations suffice?

The **entire labeled table** $C(S)$ contains much more than the
polygon. For example $s_i=\exp(2(C(I)-C(I\setminus\lbrace i\rbrace)))$.
Thus $d+1$ readings suffice for the score order. Even the full table
does not generally specify joint loss with known $U$.

**Theorem 3 (exact information test).** Given all labeled values
and the output Gram $U^\top U$, every $L(R)$ is determined if and
only if distinct output columns within each connected component
of the nonzero off-diagonal graph of $P_0$ are orthogonal.
The table always determines the full polygon and $\kappa(Q)$.

**Proof.** By the [symmetric principal-minor theorem](../neighbors.md#pruning-and-matrix-comparisons)
the possible Grams are exactly $\Sigma G\Sigma$ for diagonal signs
$\Sigma$. For completeness, sizes one and two give diagonals and
absolute values. In the determinant of a chordless cycle only the
two oriented full cycles contain undetermined signs, and their terms
are identical. Thus the product of signs around each such cycle
is known. Splitting along chords gives every cycle product. Fixing
edge signs along a spanning forest now fixes all others. Each sign
choice is feasible by varying $H$ with $D,U$ fixed. These changes
are integral basis sign flips, preserving the Euclidean lattice up
to isometry. They conjugate $P_0$ and $Q$ by the same signs.

For a fixed $R$, put $B=((P_0)_{RR})^{-1}$. The undetermined
part of the loss is

```math
2\sum_{i\lt j,\ i,j\in R}\sigma_i\sigma_j
B_{ij}\langle u_i,u_j\rangle .
```

Distinct sign monomials are orthogonal under independent uniform
signs. Hence the loss is constant exactly when every displayed
coefficient vanishes. Across components $B_{ij}=0$. Within a component
take $R$ to be a shortest path between the two indices in the
precision graph. Its principal precision is tridiagonal with nonzero
successive off-diagonals. The inverse endpoint entry is nonzero
by the cofactor formula, whose numerator up to sign is the product
along the path. This proves both directions.

The ambiguity is operational. Even knowing **all** costs, the full
polygon and $U$ can leave the best two deletions undecidable within
any universal factor. Take three scalar unit output columns all
positive. Let $Q$ have diagonal one and all off-diagonals
$\rho\in(0,1)$, up to arbitrary diagonal signs, and take $s_i=1$.
Use $W$ a row of ones and $H=Q^{-1}$.
A same-sign pair costs $2/(1+\rho)$, an opposite-sign pair
$2/(1-\rho)$. Any selected pair can be made opposite while some
other pair is equal. The ratio diverges. For any proposed randomized
choice, one pair has probability at least $1/3$, giving the same
obstruction in expectation.

**Cost of resolving the ambiguity.** With pairwise nonorthogonal
outputs one additional signed Gram entry on each forest edge recovers
every loss. For $c$ components, $d-c$ binary answers are necessary
in the worst case even with adaptive yes/no questions. There are
$2^{d-c}$ distinct signings modulo component flips. Any two differ
on a precision edge and therefore on its two-channel loss.
The Gram and precision graphs have the same components by block
inversion. More generally the sign formula tests a single requested
stage without demanding identification of every loss.

This differs from the [finite-index observation model](forced-stages.md).
Here the sections are generated by subsets of a **basis**. Their
labeled determinants force the whole intrinsic flag up to the sign
isometry. The extra readings align that isometry with the output.
The finite-group compatibility test of CCXXVII assumes a different
observation map and supplies no missing signs here.

## A single hierarchy for every budget

A supporting price optimizes $C(S)-\lambda |S|$. It selects a
fixed-size determinant minimizer at its attained size. At other
sizes the polygon can interpolate strictly below every observation.
The loss $L$ is a different objective. For example Jacobi's identity
gives $\det G_{RR}=\det G\det (P_0)_{TT}$, whereas loss uses a
weighted inverse trace on the **deleted** block. Compare the
[design criteria](../neighbors.md#pruning-and-matrix-comparisons).
Now allow any replacement of rank at most $p$.
Right multiplication by $H^{1/2}$ preserves rank, so Eckart–Young
gives the sum of squared singular values of $WH^{1/2}$ beyond $p$.
This is a lower bound for keeping $p$ channels.

**A price per retained channel.** Charge $\gamma\ge0$ per retained
channel. Minimize $T_r/a+\gamma(d-r)$ over ranks. This deletes all
$\tau_i\lt a\gamma$ and can take either endpoint at equality, hence
a stage. At every rank the proxy distortion is between $L(F_r)$
and $Kh L^\star(r)$ by Theorem 1. Adding the nonnegative storage term
and minimizing gives factor $Kh$ against the best penalized loss.
For positive price the corresponding volume price is
$\tfrac12\ln(a\gamma)$. This does not assert that a volume price
solves the penalized regression exactly.

**Can the filtration beat individual sorting?** Yes on some layers,
by a factor approaching $K$. Fix $K\gt1$. In two independent
blocks $S,B$ of size $n$ take normalized precisions with eigenvalues
$b,a=b/K$ respectively on constants, and $(n-v)/(n-1)$ on contrasts
for constant eigenvalue $v$. Choose $b\gt1$ sufficiently close to one
that $a\lt1$ and $\ln b-b\gt\ln a-a$. For large $n$ the extreme
eigenvalues are $a,b$. Write $D_S,D_B$ for the two determinants.
Since $\ln D\to\ln v+1-v$, we have $D_S\gt D_B$ eventually.

Give $S$ unit scores and $B$ common score
$\sigma=(D_B/D_S)^{1/(2n)}\lt1$. Use $W$ a row of ones and $H=E Q^{-1} E$.
The squared scales are $D_S^{-1/n}$ and $\sigma D_B^{-1/n}$ in
strictly increasing order, with full agreement by symmetry.
Deleting $S$ costs $n/b$. Any replacement of $l$ of its channels
by outsiders costs at least $(n-l)/b+l\sigma/((n-a)/(n-1))$,
which for large $n$ cannot improve on $S$. Sorting deletes $B$,
at ratio $K\sigma\to K$. This proves sharpness of the baseline.
In the opposite direction Theorem 2 at $g=1$ approaches $Kh\gt K$,
so there is no uniform dominance.

### What individual sensitivities cannot see

**A separation with all individual readings fixed.** For every $K\gt1$
there is a family of sixteen-channel layers with the same $W$, the
same input diagonal and the same individual refitted scores. The first
coordinate stage uniquely minimizes loss at budget eight on **every**
member. Any deterministic eight-channel selector given only those
readings and $K$ has ratio $K$ on some member. This includes any
tie-breaking convention based on the input labels. A method that
uses signed cross moments already has more information.

**Construction.** Use two independent blocks of eight, $W$ a row of
ones, $H=Q^{-1}$. Diagonalize both precision blocks in the orthonormal
Walsh basis on the three-dimensional binary cube, constant first.
Write

```math
p=\frac{2}{K+1},\quad q=Kp,\quad u=\frac{1+q}{2},\quad
v=\frac{4-u}{3},\quad z=\frac{u+2}{2u+1},\quad x=uz.
```

Use these spectra, in order, for blocks $B$ and $A$,

```math
B:\ (p,q,u,1,1,v,v,v),\qquad A:\ (q,p,x,x,z,v,v,v).
```

We have $p\lt v\lt z\lt1\lt x\lt u\lt q$. The two lists have sum
eight and equal reciprocal sums since
$2x+z=u+2$ and $2/x+1/z=2+1/u$. Every squared basis entry is $1/8$.
Thus $Q$ has unit diagonal, $H$ has constant diagonal and $s_i=1$
throughout. In particular both the weight magnitudes and the errors
without refitting a single deletion are constant too.

Translations preserve each block and act transitively because each
Walsh character acquires only a sign. At every price the greatest
minimizer in a block is invariant, hence empty or full. Each block
therefore contributes a single edge. Since

```math
(x^2z-u)(2u+1)^3=u(u-1)^3(u+1)\gt0,
```

$A$ has larger precision determinant and smaller log covolume.
It enters first. The spectral lower bound for any eight deletions
is $8/q$, attained on $A$ because its constant vector has eigenvalue
$q$. To see strictness, write $t$ for the indicator of an eight-set
$Y$, $r=|Y\cap B|$ and $E_Y=t^\top Q t$. The squared projection on
the constant $B$ character is $r^2/8$. Bound the other eigenvalues
by $q$, then test the inverse quadratic on $Y$ with $t_Y/q$ to get

```math
8E_Y+(q-p)r^2\le64q,\qquad q^2 L(Y)+E_Y\ge16q.
```

If $r\gt0$ then $L(Y)\gt8/q$. Thus $A$ is the unique optimum. Deleting
$B$ costs $8/p$. Permute the inputs so the selector's fixed answer
is $B$. The observed data stay fixed and the ratio is $q/p=K$.
The stage follows the permutation. This argument concerns the
coordinate polygon and needs no claim about the full polygon.

### Limits of nesting

**Even a fully informed hierarchy must sometimes lose.** In dimension
three take positive equicorrelation $Q$ with off-diagonal
$\rho=1-\delta$, $0\lt\delta\lt1$, scores $(\delta,1,1)$ and one
output of all ones. All these specifications are realized as before
by $H=E Q^{-1}E$. Any order starting outside the first coordinate
loses $1/\delta$ at rank one. Starting there forces rank-two loss
at least the following multiple of the cost of the last pair,

```math
\frac{1+\delta-2\rho\sqrt\delta}{2(1-\rho)}
\ge\frac{(1-\sqrt\delta)^2}{2\delta}.
```

Since $\kappa(Q)=(3-2\delta)/\delta$, the best worst-case order of
growth for an unrestricted single hierarchy is linear in $K$ by
the sorting upper bound. Without conditioning no dimension-free
constant works even here. Reversing any deletion chain gives nested
retained sets of progressively finer approximations. We refit at
each step, so previously stored coefficients may change.

## Test the pruning algorithm

Run the [reference implementation](../src/lattice_filtration_equations/neural_pruning.py)
from an installed checkout. The default [two-block input](../src/lattice_filtration_equations/neural_fixture.py)
uses $K=3$. Omit `--budget` for the entire curve.

```bash
python -m lattice_filtration_equations.neural_pruning --budget 8
```

| Rule | Deleted labels, zero-based | Refitted loss |
| --- | --- | --- |
| Coordinate flag | 8 through 15 | $16/3$ |
| Individual scores, ties by index | 0 through 7 | $16$ |
| Guarded hierarchy | 8 through 15 | $16/3$ |
| Exact optimum | 8 through 15 | $16/3$ |

**Algorithm.** The first two steps use only the marked Gram matrix.
The third uses the actual output directions. The last is an optional
benchmark. Neither the order nor the guard consults the optimum.

1. For each connected component of the nonzero off-diagonal graph of
   $H$, enumerate subsets $A$. Record the minimum of
   $\det H_{AA}\prod_{i\in A}D_{ii}^2$ and a witness at each size.
   Extending $A$ multiplies the determinant by the next Schur pivot
   times the squared column norm. The full determinant divided by the
   one omitting $i$ gives $s_i$.
2. Take the lower hull in half-log coordinates, dropping collinear
   interiors. A vertex at an interior price of its normal cone has
   a unique winning set by the intersection and union argument above,
   so arbitrary ties in recording witnesses cause no ambiguity. Compare
   determinant ratios $v,w$ across lengths $p,q$ by comparing $v^q$
   and $w^p$. Merge the component edges by slope and combine equal
   slopes. This is exact because a fixed price minimizes independently
   in each component. Use increasing input index within a simultaneous
   entry and within each tie in the score order.
3. Compute the two loss curves by eliminating channels from the **end**
   of each order. After eliminating the retained suffix, the remaining
   Schur complement is precisely the residual second moment of the
   deleted prefix. At every rank where the two prefix **sets** agree,
   end a segment. On a segment use the entire flag order if it costs
   at most the score order at every rank there, otherwise use the
   entire score order. Refit on the surviving inputs at the chosen rank.
4. To check optimality independently of the choice rule, record also
   the loss of deleting the **complement** of each enumerated $A$.
   Minimize by deletion count. Combine local tables by minimizing the
   sum over splits of a budget. Cross terms vanish between components,
   even when the outputs are shared.

**Guarantee for the guarded hierarchy.** The endpoints of each segment
agree as sets. Splicing leaves each interior prefix identical to the
chosen path there, hence yields a single nested order. Its loss never
exceeds the individual baseline at any rank, so its simultaneous factor
is at most $K$. It keeps a uniformly better proposal. This decision
rule works for *any* candidate order. The extra information supplied
by the flag is the candidate itself, as the separation above shows.
For a single budget `compare` also offers `best_of_two`. Taking that
minimum separately at each rank need not preserve nesting.

```pycon
>>> from lattice_filtration_equations.neural_fixture import walsh_layer
>>> from lattice_filtration_equations.neural_pruning import compare, hierarchy, refit
>>> W, H = walsh_layer()
>>> path = hierarchy(W, H)
>>> path.order[:8]
(8, 9, 10, 11, 12, 13, 14, 15)
>>> row = compare(W, H)[8]
>>> row.flag.loss, row.scores.loss, path.loss[8], row.oracle.loss
(16/3, 16, 16/3, 16/3)
>>> all(x <= y for x, y in zip(path.loss, path.score_loss))
True
>>> from sympy import eye
>>> shear = hierarchy(eye(3), [[1, 0, 0], [0, 2, 4], [0, 4, 11]])
>>> shear.flag_loss[1], shear.score_loss[1], shear.loss[1]
(1, 6/11, 6/11)

```

**How much can the nesting constraint cost this rule?** The factor
$K$ for the guarded hierarchy is sharp. In the Walsh construction
multiply the input second moment on $B$ by $\sigma\lt1$, leaving the
normalized precision unchanged. Let $D_A,D_B$ be the original
precision determinants. For $(D_B/D_A)^{1/8}\lt\sigma\lt1$ the flag
still starts with $A$, since $\sigma^8 D_A\gt D_B$.
Every score in $B$ is now strictly below every score in $A$.
The two orders have no common nontrivial prefix set. At rank one
the score order wins strictly, so the guard uses it throughout.
At rank eight it pays $8\sigma/p$ against the flag's $8/q$.
The optimum is at most the latter. Sending $\sigma$ up to one gives
the lower bound $K$. At $K=1$ all orders respecting the scores are
optimal. This sharpness is for the specified guard. It leaves open
the best possible hierarchy with complete data.

If a single budget is fixed, `--budget` also returns `best_of_two`
using only the calibration losses. The following perturbation forces
the two criteria to disagree even without a tie across the groups.

```pycon
>>> from sympy import Rational
>>> H[:8, :8] *= Rational(99999, 100000)
>>> row = compare(W, H)[8]
>>> row.flag == row.oracle == row.best_of_two
True
>>> hierarchy(W, H).loss[8] / row.oracle.loss
299997/100000

```

**Use your own layer.** Save this as `layer.json`. Each row of `X`
is an input. Use `H` instead of `X` to supply a second moment directly.

```json
{"W": [[1, 1]], "X": [[1, 0], [1, 1]], "X_test": [[0, 1], [1, 0]]}
```

```bash
python -m lattice_filtration_equations.neural_pruning layer.json --budget 1 --no-oracle
```

The program forms $H=X^\top X/N$ without centering. It checks positive
definiteness on active channels. Use JSON numbers, read as exact
rationals. The rows of `X` must span the active input space.
The returned `keep` lists the input columns in the order expected by
`weights`. Losses and weights are rational strings. In this example
the guarded fit keeps input zero with weight $3/2$. Calibration loss
is $1/4$. The optional `X_test` is used only to evaluate the already
fitted weights and gives $5/8$. The guarantee concerns the supplied
metric. A distribution shift can change the ranking.

**Cost and limits.** For a component of size $n$, after forming the
weight Gram matrix, enumeration takes $O(n^2 2^n)$ arithmetic operations
before hull comparisons. The default component limit is 12. Skipping
the oracle saves the subset loss tables. For a wider dense layer try
`--group-size 6`. This explicitly proposes the flag of the block
diagonal approximation on consecutive groups of six active inputs
and skips the oracle. Global scores, the guard and refitting still use
the original moment. With fixed group size the two full loss paths
need $O(d^3+md^2)$ arithmetic operations. Exact rational bit sizes
can grow. This is a small-layer test, with no speed or downstream
accuracy claim. The following section quantifies the effect of using
a measured metric.

## Calibration and persistence

Assume a simultaneous comparison of second moments

```math
l G\preceq\widehat G\preceq u G,\qquad 0\lt l\le u.
```

Keep the output directions and $D$ fixed. Every replacement error,
and every $L(R)$ and $L^\star(r)$, changes by factors in $[l,u]$ by
minimizing the same quadratic comparisons. A refit computed with
the measured metric has true loss at most $u/l$ times the true
minimum for that set.

**Theorem 4 (sharp persistence).** Each squared scale satisfies
$l\tau_i\le\widehat\tau_i\le u\tau_i$. A proper coordinate stage
survives as a vertex for **every** admissible measurement exactly
when $g_j\gt u/l$. Even if stages split or disappear, any measured
refinement with population refitting has simultaneous factor
$(u/l)Kh$ for true losses. If using the measured refit as well,
one can instead certify $(u/l)A(\kappa(\widehat Q))$ from the
measured condition number.

**Proof.** For $A\subseteq B$ the change in $C(B)-C(A)$ lies
between $|B\setminus A|$ times $\tfrac12\ln l$ and the same count
times $\tfrac12\ln u$. Add the one-channel Schur increments.
Thus the greatest measured minimizer at price $\lambda$ contains
the greatest true minimizer at $\lambda-\tfrac12\ln u$ and is
contained in the one at $\lambda-\tfrac12\ln l$. For the first
inclusion, adding the missing part of the true winner to the measured
one costs at most its true increment from the intersection plus
the upper allowance, by submodularity. Optimality at the lower
price makes this addition free or better, so maximality forces
inclusion. Interchange metrics for the second inclusion. Comparing
entry prices gives the scale bounds.

Hence a stage persists when the indicated intervals separate.
Conversely multiply the squared metric by $u$ on the span of $S_j$
and by $l$ on its orthogonal complement. Pull this back to the marked
basis. Section increments within $S_j$ shift by $\tfrac12\ln u$
per dimension and increments above it by $\tfrac12\ln l$ by
orthogonal projection. Comparing with the previous and next stages
leaves no strictly exposing price if $g_j\le u/l$. The same argument
works for a full stage using its own adjacent slopes and the
corresponding rational span. For the inclusion proof on the full
lattice, a nested quotient of rank $p$ has projected metric between
the same multiples by least squares, so its log covolume changes
between $p$ times the two allowances.

A measured prefix minimizes the sum of measured scales at its size,
so its true sum is at most $(u/l)T_r$. Apply Theorem 1's proof.
For measured refits compare true loss to measured loss by $1/l$,
use the measured theorem and bound the measured optimum by $uL^\star(r)$.

**Finite samples.** For independent identically distributed calibration
inputs put $v=H^{-1/2}x$ and assume $M_4=\mathbb E\lVert v\rVert^4$
finite. For the empirical second moment of $N$ samples,

```math
\mathbb E\lVert H^{-1/2}\widehat H H^{-1/2}-I\rVert_F^2
=(M_4-d)/N.
```

Expand the square using independence and $\mathbb E[vv^\top]=I$.
Markov's inequality and the operator norm bound by the Frobenius
norm give $l=1-\epsilon$, $u=1+\epsilon$ with probability at least
$1-\eta$ if $0\lt\epsilon,\eta\lt1$ and
$N\ge(M_4-d)/(\eta\epsilon^2)$. Congruence transfers this estimate
to $G$. For centered Gaussian inputs $M_4=d(d+2)$ by the second and
fourth moments. This elementary sample bound is conservative.

When only individual costs are noisy, use the
[restriction and stability theorem](structural-recovery.md#2-restriction-and-stability)
instead. With uniform absolute cost error $\xi$ and polygon
discrepancy bounded by $\delta$, a measured jump exceeding
$2\delta+4\xi$ certifies a full stage. The relative metric argument
above exploits correlated errors in nested increments and avoids
multiplying the tolerance by ambient rank.

## Spending precision on lattice directions

For centered Gaussian activations the differential entropy of one
reading $z_S$ is $C(S)+|S|\ln(2\pi e)/2$. Its increments are
$\tfrac12\ln(2\pi e)+\tfrac12\ln e_i(A)$ because each Gaussian
linear prediction residual is independent of its predictors.
For noncentered inputs the raw second moment used by a linear
layer can differ from the covariance in this entropy formula.
Independent readings have zero
excess entropy across time. The persistent coset in
[CCXXVI](coordinate-excess-entropy.md#which-randomness-lasts)
creates memory by reusing a random class. Its entropy identity
cannot turn this single-reading determinant into mean squared error.

For quantization take any fixed positive diagonal $D$ of initial
grid steps. It can differ from the column norms used for pruning.
Recompute $G,Q,\ell_i$ for this choice. Give direction $i$ additional
log precision $b_i\ge0$, replacing its grid step by
$D_{ii}\exp(-b_i)$. A budget $\sum_i b_i=B$ per row fixes the
log reduction in cell volume. No clipping or finite alphabet is
assumed. The budget measures geometric precision. It does not specify a codelength.

**Theorem 5 (optimal polygon).** Choose $\theta$ with
$\sum_i(\ell_i-\theta)_+=B$ and put

```math
b_i^\star=(\ell_i-\theta)_+,\qquad c_i=\min(\ell_i,\theta).
```

For $B=0$ take $\theta=\max_i\ell_i$. This allocation maximizes
the **entire lower coordinate polygon** pointwise among all such
allocations. Its slopes with multiplicity are the $c_i$. If initially
$P=P_{\mathrm{coord}}$, the same allocation simultaneously maximizes
the full Euclidean polygon, preserving agreement.

**Proof.** The slope labels satisfy $\sum_{i\in A}\ell_i\le C(A)$
with equality at the stages. Indeed, add the parts of $A$ in block
order. Their costs can only decrease if all earlier blocks have
already been added. Each remaining increment is bounded below by
the edge price times the added size by support at $S_{j-1}$.
This is the principal partition's base inequality.

Under scaling the new cost is $C(A)-\sum_{i\in A} b_i$. Thus for
$b^\star$ the sorted partial sums of $c_i$ give a convex lower bound,
attained at the old vertices. Any other polygon is bounded above
by the original and has endpoint $C(I)-B$. Up to the last unchanged
block this gives the asserted upper bound directly. From there
convexity puts it below the chord to that endpoint, exactly the
clipped polygon. If all blocks change, start the chord at zero.

For $b^\star$ the prefix spans are unchanged and each projected block
is uniformly rescaled. Semistability persists, with adjacent equal
slopes merged by the intersection argument. Since the full polygon
of any competitor lies below its coordinate polygon, the full
assertion follows.

### What squared error does this buy?

For any ordering of basis columns let $p_i=e_i(A_i)$ with $A_i$
the preceding indices. These are squared Gram–Schmidt lengths.
Rounding in reverse order by nearest plane gives per-row squared
output error at most $J/4$, where

```math
J=\sum_i p_i\exp(-2b_i).
```

Indeed the residual component along each orthogonalized direction
lies within half the corresponding scaled length. Later corrections
are perpendicular to this component. Conversely all residuals strictly
inside this orthogonal box round to zero, so the supremum over row
targets is exactly $J/4$. For a target uniform on the box the mean
is $J/12$ by integration. This is a statement about the specified
rounding rule and target model. A particular trained row can even
be a grid point. See the [two GPTQ proofs](../neighbors.md#quantization-and-training)
and the distinction between [volume and cell moments](quantization.md).

**Corollary (all precision budgets).** Let $J_{\min}(B)$ minimize
$J$ over permutations and allocations at this budget. Put
$J_0=\sum_i\exp(2c_i)$. Every fixed refinement used with the slope
allocation satisfies

```math
J_0\le J_{\min}(B)\le J(b^\star)\le
\frac{h+h^{-1}}2 J_0 .
```

For singleton blocks the allocation is exact. The factor for
arbitrary refinements is sharp.

**Proof.** For any order, $x_i=\tfrac12\ln p_i$ satisfies
$\sum_{i\in A} x_i\le C(A)$ by removing predecessors outside $A$
and using diminishing returns. Equality holds for the whole set.
Consequently the increasing partial sums of $x_i-b_i$ lie below
the allocated polygon. They are convex in rank and no larger than
the cost at any subset of the corresponding size. By Theorem 5
they lie below the partial sums of $c_i$, with equal total.
Thus $x-b$ majorizes $c$. Applying the convex exponential gives
the lower bound. Equivalently, sum its supporting-line inequalities
at the sorted $c_i$ and use summation by parts.

In a refinement the product of $p_i/\tau_i$ in each block is one
by telescoping. Every ratio lies in $[1/h,h]$ by
$s_i\le p_i\le G_{ii}$ and the slope bounds. Their logarithms
average to zero. The chord of the exponential on
$[-\ln h,\ln h]$ bounds the mean ratio by $(h+h^{-1})/2$.
Multiply by the common $\exp(2c_i)$ in each block. For $h=1$
or singleton blocks all ratios equal one.

For sharpness take the two-dimensional Gram

```math
\begin{pmatrix}h&\sqrt{h-1}\cr \sqrt{h-1}&1\end{pmatrix}.
```

It has determinant one, normalized precision condition number $K$
and one coordinate block of slope zero. The two orders have pivots
$(h,1/h)$ and $(1,1)$, respectively. Equal spending proves the claim.
The second order also proves full polygon agreement by its equal
rank-one quotient lengths.

**Precision versus bits.** Each $b_i^\star$ is nondecreasing with $B$.
For integer extra bits, divide by $\ln 2$ and round down. At most
the budget is spent, and each summand in $J$ grows by less than a
factor four. The resulting dyadic grids are nested. To use every
integer budget, order the unit increments by the continuous budget
at which each integer level is reached, breaking simultaneous ties
consistently. At budget $k$ bits the first $k$ increments include
all the floors at $B=k\ln 2$, so the bound still holds. Representing
unbounded indices, overload on bounded grids, and transmitting an
embedded stream require further analysis.

For a fixed order, minimizing $J$ gives
$b_i=\max(0,x_i-\theta')$ by equalizing active terms. At high enough
precision all are active and every order can attain $J_0$ this way.
WaterSIC uses inverse Cholesky diagonal spacings in its coding
analysis. HAWQ-V2 uses layer Hessian traces. For a memoryless Gaussian
source with covariance eigenvalues $v_i$ and squared error, reverse
water filling gives distortion $\sum_i\min(v_i,t)$ at rate
$\tfrac12\sum_i\max(0,\ln(v_i/t))$ nats per vector. It works in
eigendirections. This follows by diagonalizing the covariance and
minimizing the sum of the scalar Gaussian distortions $v_i\exp(-2r_i)$
at nonnegative rates $r_i$ with fixed sum. The coordinate slopes come
from determinants in a marked basis. In the last example the eigenvalues differ for
$h\gt1$ despite equal slopes. The [successive refinement theorem](../neighbors.md#quantization-and-training)
concerns joint source descriptions attaining rate-distortion limits.
Nested retained sets, grids and monotone allocations alone give no
such conclusion.

## Open questions

1. What is the exact minimax factor for the best single deletion
   order chosen with complete data? The linear order of growth leaves
   a gap in its leading constant.
2. With orthogonal outputs the zero-gap supremum and the threshold
   for exact optimality are known here. Determine the full sharp
   interpolation between them.
3. How many noisy signed observations suffice to certify a particular
   stage's loss to relative error when only some output directions
   interact? Can observations be chosen adaptively using the slope gaps?
4. Which fixed-alphabet models admit a comparable allocation theorem
   after charging for overload, scales and indices? Can one encoded
   stream attain the guarantee at every truncation?

## Held-out pruning on a pretrained network

certXiv awarded **TCB-0** for the [Lean replay](https://certxiv.org/objects/verifications/job-f9d866b177b5/RHQDIYPEEDHOICEASQ73BXN75O/report.json).
The [standalone verification project](https://github.com/kummahiih/guarded-lattice-pruning-lean) contains the
[publication files](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58/publication),
[Lean proofs](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58/proof) and
[43 claim mappings](https://raw.githubusercontent.com/kummahiih/guarded-lattice-pruning-lean/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1-claims.json).
Section 3 gives pseudocode for both orders, the guard, reverse
elimination and refitting. Section 8 traces a rejected segment using
the measured eight-map example. The exact proofs cover the calibration
comparison and conditional transfer. The inference results are separate
measurements.

The [published study](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf#page=11) tests the
hierarchy on a frozen MNIST classifier. The [reproduction guide](../paper/neural-pruning/README.md)
reports all 17 budgets, five disjoint calibration blocks and 10,000
held-out images. The grouping here restricts the allowed sections to
unions of entire feature maps. Every method refits the same classifier.
At eight of 16 maps deleted, the flag gave mean squared logit error
29.946 versus 20.935 for the two guards and one-shot refitted scores.
That rank was exposed in all five runs. Of 40 interior exposed stage
occurrences the flag lost on logit error 36 times and tied four times.

The guard rejected all nine segments on calibration. Even a useful
fixed-budget proposal can be vetoed at another rank in the same segment.
The [eight-map experiment](../paper/neural-pruning/scalar.py) shows
this with the exact scalar implementation and a local objective.
The [grouped proofs](../lean/README.md#grouped-pruning) explain when
any pointwise guarantee forces an entire path to agree with its baseline.

### Which improvements can coexist?

The paper's Proposition 4 gives a four-channel layer with **all ranks
exposed and full polygon agreement**. The four singleton scores are
distinct. Reversing the sign of one output column leaves all of these
observations unchanged. The flag's loss at two deletions changes from
$2$ to $6$, while the score mask costs $50/21$ in both layers.
A canonical stage can supply a better joint deletion. Determining
whether to take it requires more information.

Let $F_i,S_i$ be the two deleted sets at rank $i$, and write $g_i$ for
the comparison $L(F_i)\le L(S_i)$. A safe path is nested, chooses one of
these masks at each rank and never exceeds the score loss. Put
$u_0=v_n=\mathrm{true}$ and scan forward then backward.

```math
u_i = g_i \land (u_{i-1}\lor S_{i-1}\subseteq F_i), \qquad 1\le i\le n.
```

```math
v_i = g_i \land (v_{i+1}\lor F_i\subseteq S_{i+1}), \qquad 0\le i\lt n.
```

**Theorem 5 of the paper.** Take $F_i$ whenever $u_i\land v_i$ holds
and $S_i$ otherwise. This single safe path minimizes loss at every
rank among safe paths.

**Proof.** Any safe path through $F_i$ must pass both tests by induction
from the two ends. For sufficiency consider a switch from the flag at
$i$ to the score order at $i+1$. If $v_{i+1}$ held, then $g_{i+1}$
and $u_i$ would also give $u_{i+1}$. Thus $v_i$ forces the required
inclusion into $S_{i+1}$. The reverse switch follows by exchanging the
directions. Every selected flag mask passes the comparison. A safe
competitor at any rank therefore has the same mask or pays at least
as much on the score mask.

[Algorithm 5](../paper/neural-pruning/reachability.py) computes the
inclusions using running maxima of positions in the other order.
Given the curves, selection takes linear time and space. A strict
three-channel improvement over the segment guard is checked in
[Lean](../lean/LatticeFiltration/NeuralReach.lean). On the saved
MNIST-8 calibration comparisons, no distinct flag mask is reachable,
even though there are isolated wins. This conclusion is restricted
to those two proposed masks per rank.

For positive dimensions with $N$ calibration rows, $m$ outputs,
$n$ groups of $b$ columns and $d=nb$, define

```math
B=(N+m)d^2+d^3 2^n+md\sum_{r\in\mathcal B} b(n-r).
```

[Theorem 8](../lean/LatticeFiltration/NeuralScan.lean) bounds the
specified arithmetic and comparison cost between $B/24$ and $12B$ for
either guard, including the export of each requested budget in
$\mathcal B$ once. The exhaustive determinant scan causes the exponential
term. The bounds exclude memory traffic, indexing, Boolean control,
bit complexity and timings.

## Verification

Run the chapter and the independent checks from an installed checkout.

```bash
python -m doctest doc/neural-compression.md
python -I -S -B paper/neural-pruning/reachability.py
python -m unittest discover -s tests -p 'test_neural*.py' -v
python -m unittest discover -s tests -p 'test_pretrained_pruning.py' -v
```

The [algorithm tests](../tests/test_neural_pruning.py) reconstruct the
hull by checking every chord and compute losses by direct inversion on
small layers. The [command tests](../tests/test_neural_cli.py) include
a chain that switches paths and a held-out check. The
[Lean modules](../lean/README.md#neural-compression) verify the
comparison arguments, hull and splicing rules under explicit hypotheses.
Geometric realizations, analytic identities and the translation between
models and Python have separate written arguments and tests.
