# CLXIII — Choosing one lattice for several paths

Two routes can agree on **every input** and still resist a common choice of coordinates that makes their step bounds sharp. The obstruction comes from composing an entrance from one route with an exit from another. A closed walk through those crossed compositions gives a lower bound. We will also build the largest sublattice meeting any feasible bound.

## 1. Two copies of the identity

Take the prime 3. Use a line, a plane and a line with unit point masses. The entrances send a scalar along the two axes. The exits are the rows below.

```math
F_1=\begin{pmatrix}1\cr 0\end{pmatrix},
\quad F_2=\begin{pmatrix}0\cr 1\end{pmatrix},
\qquad G_1=\begin{pmatrix}1&1/27\end{pmatrix},
\quad G_2=\begin{pmatrix}1&1\end{pmatrix}.
```

Both $G_1 F_1$ and $G_2 F_2$ are the identity. Give them coefficients $+1,-1$ so their weighted sum tests equality. The first exit sees the second axis at cost 3 in the signed exponent convention of [CLXII](chain-gauge.md). The second exit sees the first axis at cost 0. Together these force the worst step sum to be at least $\lceil(3+0)/2\rceil=2$.

Indeed, put $a_i$ for the entrance exponent and $b_i$ for the exit exponent at any common middle lattice. The crossed products give $b_1+a_2\ge3$ and $b_2+a_1\ge0$. Add and rearrange to bound the sum of the two actual path estimates from below by 3. Both estimates are integers.

| Columns of the middle basis | First step sum | Second step sum | Worst |
| --- | --- | --- | --- |
| $e_1,e_2$ | $0+3$ | $0+0$ | 3 |
| $e_1,3e_2$ | $0+2$ | $1+0$ | 2 |
| $e_1,27e_2$ | $0+0$ | $3+0$ | 3 |

The last row makes the first route sharp. The first row makes the second route sharp. The middle row achieves the best common bound. Geometrically it keeps the first coordinate and requires the second to be a multiple of three. Its integer representative has index three. Under the original Euclidean metric the Gram matrix is $\mathrm{diag}(1,9)$ and the first nonzero canonical stage is the first axis.

```pycon
>>> from lattice_filtration_equations.path_lattices import (
...     example, balance_path, shared_middle, rebase_path)
>>> from lattice_filtration_equations.chain_gauge import chain_gauge
>>> from lattice_filtration_equations import canonical_filtration
>>> pair = example()
>>> [balance_path(3, x).bound for x in pair]
[0, 0]
>>> result = shared_middle(3, *pair)
>>> result.weights, result.walk, result.mean
(((0, 3), (0, 0)), (0, 1, 0), Fraction(3, 2))
>>> result.infimum, result.bound, result.lattice.columns
(2, 2, ((1, 0), (0, 3)))
>>> canonical_filtration(((1, 0), (0, 9)))[1].basis
((1, 0),)
>>> gauge = chain_gauge(3, *result.paths)
>>> gauge.step_bounds, gauge.path_exponents, gauge.exponent
((2, 1), (0, 0), None)

```

`None` means minus infinity, the exponent of the zero operator. There are three different quantities here. The optimum for the worst step sum is 2. Each completed term has exponent 0. The whole difference vanishes.

## 2. What changes under a change of basis?

Let $p$ be prime and $R=\mathbb Z_{(p)}$. All maps have rational matrices on positive-dimensional spaces. A full local lattice is $B R^d$ with $B$ rational and invertible. Use column vectors. For a nonzero matrix put $e(A)=\max_{A_{uv}\ne0} -v_p(A_{uv})$ with $v_p(p)=1$. Set $e(0)=-\infty$ and make it absorbing in sums of exponents. Thus $e(A)\le t$ means $p^t A$ maps the standard source lattice into the standard target lattice.

For a typed path of length $m$ and internal bases $B_1,\ldots,B_{m-1}$, fix $B_0=B_m=I$ in the appropriate dimensions. The new operators and partial products are

```math
A'_j=B_j^{-1} A_j B_{j-1},
\qquad A'_j\cdots A'_1=B_j^{-1} A_j\cdots A_1.
```

Successive inverse pairs cancel. The final map, exact equalizer and endpoint integrality domains are unchanged. Replacing a basis $B_j$ by $B_j U$ for $U\in\mathrm{GL}_d(R)$ preserves every step exponent and prefix test because $U$ and $U^{-1}$ are integral at $p$. More precisely the leading matrix in [CLXII](chain-gauge.md) at the same finite bound transforms by left and right multiplication by the corresponding inverse target and source reductions. Its rank is preserved. Its entries can change.

Changing the lattice can change the step estimate as in Section 1. Even a homothety of a shared middle lattice can change prefix integrality while leaving all step sums fixed. Scaling by $p^s$ adds $s$ to the entrance exponents and subtracts $s$ from the exit exponents. For example, enlarge the optimal lattice by a factor $1/3$. It then contains the original ambient lattice. The second entrance now passes for every integer input.

```pycon
>>> from fractions import Fraction
>>> larger = ((Fraction(1, 3), 0), (0, 1))
>>> changed = chain_gauge(3, *(rebase_path(x, (larger,)) for x in pair))
>>> changed.step_bounds, gauge.prefixes.index, changed.prefixes.index
((2, 1), 3, 1)
>>> changed.combined == gauge.combined
True

```

`rebase_path` changes the **operator**, including all point masses. It divides the resulting columns by source masses when encoding kernel entries. Measured labels record coordinate slots. Mixing bases need not arise from any map of the original finite sets. Keep the chosen bases with the path. Bare labels alone cannot detect an inconsistent choice between paths. The graph operations of category equations retain their original meaning.

## 3. A path with freely chosen internal lattices

Take a scalar coefficient $c$ and the path in Section 2. With a separate lattice per internal occurrence, even at repeated nodes, the infimum of the signed step sum including $e(c)$ is $e(c A_m\cdots A_1)$. Submultiplicativity gives the lower bound. A zero coefficient or zero factor makes every choice attain minus infinity. Otherwise all step sums are finite.

For a nonzero composite choose $t$ equal to its exponent. For a zero composite with nonzero factors choose **any** integer $t$. Write $S_j=c A_m\cdots A_{j+1}$ for the suffix after step $j$. Starting with the standard source lattice $L_0$, take the following full lattices for $1\le j\lt m$.

```math
L_j=A_j L_{j-1}+p^{s_j}R^{d_j},
\qquad s_j=e(S_j)-t\ \text{if } S_j\ne0,
\qquad s_j=0\ \text{otherwise}.
```

Here $d_j$ is the dimension after step $j$. The second summand supplies missing directions when an image has deficient rank. Each internal step maps the preceding lattice into the next. Inductively $p^t S_j L_j$ lies in the standard final lattice. This holds on the first summand by the preceding suffix bound and on the second by the choice of $s_j$. The last step including the coefficient therefore has exponent at most $t$. For one step the claim follows directly. This proves attainment for a finite optimum. In the remaining zero-product case there is no minimizing lattice. For instance, projection onto the second axis after inclusion of the first gives zero, while both individual maps are nonzero.

`balance_path` uses an integer column Hermite basis after clearing denominators of the generators and divides it back by that same denominator. Localization gives the claimed span. When no minimum exists, `fallback` specifies an arbitrary finite target.

## 4. A common middle lattice and its largest feasible sublattice

Consider finitely many two-step paths with common measured source, middle and target. Write $F_i$ for the entrance and $H_i=c_i G_i$ for the exit with coefficient. Ignore an index in the optimization if either factor is zero, since its step sum is always minus infinity. A path with zero product and two nonzero factors **stays active**. The optimization concerns bounds. Earlier prefix conditions of such paths must still be checked separately.

For a middle lattice $L=B R^d$, set

```math
a_i(L)=e(B^{-1}F_i),\qquad b_i(L)=e(H_i B),\qquad
T(L)=\max_i (a_i(L)+b_i(L)).
```

Form a directed graph on the active indices. The arc $i\to j$ has weight $w_{ij}=e(H_i F_j)$ and is absent for a zero matrix. Loops count. These arcs record compatibility constraints. A crossed product need not be a path requested in the original diagram.

**Threshold and largest lattice.** For any integer $t$, a full lattice with $T(L)\le t$ exists exactly when every directed cycle has average weight at most $t$. Whenever feasible, there is a unique largest such lattice **inside the standard middle lattice**. Consequently it uniquely minimizes the local index there.

*Necessity.* For any feasible lattice, submultiplicativity on each arc gives

```math
w_{ij}\le b_i(L)+a_j(L)
\quad\Longrightarrow\quad
a_j(L)\ge a_i(L)+w_{ij}-t.
```

The $a_i(L)$ cancel on a closed walk. Its total weight cannot exceed its length times $t$.

*Least possible entrance exponents.* Now impose $L\subseteq R^d$. This also forces $a_j(L)\ge f_j=e(F_j)$ since $B$ has integral entries at $p$. Give each arc the adjusted weight $w_{ij}-t$. For each vertex $j$ let $u_j$ be the maximum, over walks ending there, of the value $f_i$ at the initial vertex plus the sum of the adjusted weights. Allow length zero. Under the cycle condition, removing a cycle cannot decrease this value. With $r$ active vertices lengths at most $r-1$ suffice. Appending an arc gives $u_j\ge u_i+w_{ij}-t$. Conversely every solution of these inequalities with floors $f_j$ dominates every walk value by induction. Thus $u$ is the least solution and $a_j(L)\ge u_j$ for every feasible sublattice.

*Construction and maximality.* Put

```math
L_t=\lbrace y\in R^d:\ p^{t-u_i}H_i y\in R^{d_{\mathrm{out}}}\ \text{for every active }i\rbrace .
```

Here $d_{\mathrm{out}}$ is the target dimension. This lattice has full rank since a common power of $p$ clears the finitely many denominators locally. Any feasible sublattice lies inside $L_t$, since $b_i(L)\le t-a_i(L)\le t-u_i$. Conversely each scaled image $p^{u_j}F_j R^{d_{\mathrm{in}}}$ lies in $R^d$ by its floor, where $d_{\mathrm{in}}$ is the input dimension. It passes every exit test by

```math
e(H_i F_j)\le t-u_i+u_j.
```

This also holds for a missing arc. Hence $a_j(L_t)\le u_j$, and by construction $b_j(L_t)\le t-u_j$. This proves feasibility and the claimed inclusion, and now the floor argument forces $a_j(L_t)=u_j$. Strict inclusion of full sublattices multiplies the index by a factor greater than one. This proves the index assertion.

With a cycle, the common optimum even over unrestricted lattices is the ceiling of the maximum cycle mean. With active vertices and no cycles, any finite limit works and no minimum exists. With no active vertices all step sums are minus infinity and the full standard lattice wins. Without an ambient inclusion constraint no largest full lattice exists at a feasible limit, by homothety.

The integer lattice returned is $L_t\cap\mathbb Z^d$, computed by the [local Smith calculation](chain-gauge.md#4-finding-the-largest-local-input-lattices) on the stacked exits. Its index is a power of $p$. Increasing the limit enlarges the feasible family, so these greatest sublattices form a nested sequence. For Section 1 with $27$ replaced by $p^k$, $k\ge1$, the shifts are $0,\max(0,k-t)$ for $t\ge\lceil k/2\rceil$. Thus $L_t=R e_1\oplus p^{\max(0,k-t)}R e_2$.

```pycon
>>> deep = example(3, 6)
>>> [shared_middle(3, *deep, limit=t).lattice.index for t in range(3, 8)]
[27, 9, 3, 1, 1]
>>> shared_middle(3, *deep, limit=2)
Traceback (most recent call last):
...
ValueError: Limit below the minimum shared step bound 3

```

These are full-rank compatibility lattices. Their successive inclusions can have torsion quotients. The canonical metric filtration of any one stage is a separate calculation with the ambient Gram restricted to its columns. This optimizer prescribes a step limit. A prescribed canonical flag is a different constraint.

## 5. A second description by invariant sublattices

For every column $f$ of $F_i$ and row $h$ of $H_i$, take the endomorphism $p^t f h$ of the rational middle space. These maps have rank at most one. A full lattice $L=B R^d$ passes the step bound exactly when every such endomorphism preserves it. Indeed the matrix in lattice coordinates is $p^t (B^{-1} f)(h B)$. The largest entry exponent over the column and row choices for a fixed active $i$ is $a_i(L)+b_i(L)-t$, by independent maximization of the two factors.

The greatest invariant submodule inside $R^d$ consists of vectors whose images under **every finite word** of these maps stay in $R^d$, including the empty word. This is an intersection of preimages of submodules. It is invariant by prepending an operation and contains any other invariant submodule by induction. At a feasible limit it contains the full lattice from Section 4, so it equals $L_t$.

There is a finite test at a feasible limit. In a product indexed from left to right by $i_1,\ldots,i_s$, the intervening factors are the scalars $h_{i_j} f_{i_{j+1}}$. For a fixed input $y$, maximize the vector exponent over all choices of columns and rows. This gives

```math
e(F_{i_1})+\sum_{j=1}^{s-1}(w_{i_j i_{j+1}}-t)+e(H_{i_s} y)-t.
```

Indeed the first column, each intervening row-column pair and the last row use disjoint choices. Zero products contribute minus infinity. Maximizing over the initial walk gives exactly $u_{i_s}+e(H_{i_s} y)-t$. Lengths $s\le r$ suffice by the cycle deletion argument. Together with the empty word these are exactly the tests defining $L_t$.

The maximum-cycle method and its connections with rank-one products have substantial [prior art](theta-source-index.md#shared-lattices-and-rank-one-products). The argument here is an independent derivation for rational local lattices. Novelty has not been assessed.

## 6. Reproduction and limits

Run `python -m lattice_filtration_equations.path_lattices`. The [module](../src/lattice_filtration_equations/path_lattices.py) computes maximum weights of closed walks of lengths one through $r$ by extending walks from each vertex. A closed walk decomposes into simple cycles, so the largest mean is attained in that range whenever a cycle exists. For a finite mean the code checks a witnessing walk and the potential inequalities at the exact rational mean before rounding. It checks the resulting entry and exit exponents again after building the lattice. This direct algorithm uses up to order $r^4$ scalar candidate comparisons plus witness copying, matrix operations and integer normal forms. It targets small exact examples.

The [tests](../tests/test_path_lattices.py) enumerate simple cycles independently in 256 two-vertex and 50 seeded larger graphs. A three-cycle can dominate every loop and pair. Other checks include 64 rectangular paths, a sheared plane with all 26 sublattices of indices 1, 2, 4 and 8, and a rank-three example tested by all short rank-one words on 162 inputs. The first two coordinates run over residues modulo nine and the third over two representatives because both exits ignore it.

[Lean](../lean/PathLattices.lean) checks cancellation, the conditional closed-walk bound, a two-route inequality, a span closure lemma and the greatest invariant subset characterization. The valuation, cycle search, rank, Smith and filtration arguments are written mathematics. The [level-prime comparison](theta-source-index.md#the-prescribed-shift-at-the-level-prime) explains why optimizing rational bases does not license replacing a prescribed adelic shift in a theta chain.
