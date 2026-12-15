# CLX — Which inputs survive a chain of Gauss normalizations?

[CLIX](matrix-gauss.md) computed a finite Fourier multiplier $w$. Applying its inverse divides a coefficient by $w$. Which integral coefficients can we divide at **every** step? Does the answer change if we only ask two final outputs to agree modulo the coefficient lattice?

## 1. Two routes through five

Use $\mathcal O=\mathbb Z[\zeta_{20}]$ in increasing power coordinates. At 5 take the positive additive character of frequency one. Let $a$ be the Gauss sum for the quartic character $\chi(2)=i$ and $b$ the sum for its inverse. Each has squared absolute value 5. Conjugating the sum and negating the variable gives $b=-\bar a$, hence $ab=-5$.

Consider the two compositions of divisions. They start together and have different second steps.

| First division | Second division | Integral source | Smith factors of inclusion | Index | Least scalar denominator |
| --- | --- | --- | --- | ---: | ---: |
| $a$ | $a$ | $a^2\mathcal O$ | 1 twice, 5 four times, 25 twice | $5^8$ | 25 |
| $a$ | $b$ | $5\mathcal O$ | 5 eight times | $5^8$ | 5 |
| both paths | both paths | intersection | 5 six times, 25 twice | $5^{10}$ | 25 |

The least denominator is the smallest positive integer $m$ such that **every** input in $m\mathcal O$ passes. The largest passing lattice can be much larger than this uniform restriction. In the first row $25\mathcal O$ has index $5^{16}$ in the ambient lattice.

```pycon
>>> from lattice_filtration_equations.matrix_gauss import PrimePlace, GaussScale
>>> from lattice_filtration_equations.gauss_domains import (
...     GaussStep, normalization_domain, certified_domain, agreement_domain)
>>> def divide(p, k):
...     return GaussStep(GaussScale((PrimePlace(p, k),), 1))
>>> a, b = divide(5, 1), divide(5, 3)
>>> first, second = (a, a), (a, b)
>>> for paths in ((first,), (second,), (first, second)):
...     result = certified_domain(*paths)
...     print(result.profile.smith, result.profile.index, result.profile.denominator)
(1, 1, 5, 5, 5, 5, 25, 25) 390625 25
(5, 5, 5, 5, 5, 5, 5, 5) 390625 5
(5, 5, 5, 5, 5, 5, 25, 25) 9765625 25

```

Read an arrow below as inclusion. Each middle lattice contains exactly 25 cosets of the intersection.

```mermaid
flowchart BT
  I["Joint input lattice"] -->|"25"| P["Divisible by a squared"]
  I -->|"25"| Q["Divisible by 5"]
  P -->|"390625"| O["Coefficient lattice"]
  Q -->|"390625"| O
```

The square of inclusions is a pullback of abelian groups. A map into the top lattice landing in both middle lattices factors uniquely through the intersection, by the same elementwise assignment. The exact equalizer of the two rational operators is zero because the multipliers differ in a field. We will see why the middle lattices nevertheless have the same metric geometry.

## 2. A local rule for composition

Fix $K=\mathbb Q(\zeta_L)$ and its integer ring $\mathcal O$. All steps share the [CLIX coefficient order](matrix-gauss.md#5-coefficient-lattices-and-implementation-limits). The step multipliers $A_i$ are nonzero field elements. They act by **multiplication**, so a division step has $A_i=1/w_i$. Write $C_j=A_j\cdots A_1$ and $C_0=1$. The simultaneous integral source of a path is

```math
I=\bigcap_{j=0}^s C_j^{-1}\mathcal O.
```

For the endpoint version keep only $j=0,s$. For parallel paths intersect the answers. Each intersection is a nonzero integral ideal since a common positive integer clears all finitely many denominators.

At a prime ideal take its discrete valuation $v$. Define $d_i=-v(A_i)$, so a division consumes valuation and a multiplication supplies it. The exact threshold for an input $x$ is

```math
v(x)\ge H,\qquad
H=\max_{0\le j\le s}\sum_{i=1}^j d_i .
```

Indeed $v(C_jx)=v(x)-\sum_{i=1}^j d_i$. The zero input always passes. Maximize the thresholds over parallel paths at **the same prime ideal**. For concatenation $P$ followed by $Q$, let $S(P)$ be the total signed sum along $P$. Splitting prefixes at the join gives

```math
H(PQ)=\max\bigl(H(P),S(P)+H(Q)\bigr),
\qquad S(PQ)=S(P)+S(Q).
```

A division followed by the corresponding multiplication is the identity. Its integral intermediate condition persists. Reversing the path removes that condition.

```pycon
>>> from dataclasses import replace
>>> c = divide(3, 1)
>>> multiply = replace(c, inverse=False)
>>> normalization_domain((c, multiply)).index
3
>>> normalization_domain((c, multiply), prefixes=False).index
1
>>> normalization_domain((multiply, c)).index
1

```

This is a numerical evaluation of specified paths. The term operations of category equations retain their graph meanings. The typed kernel program composes in application order. The integral inclusion has the trace metric induced from its target.

## 3. Computing the thresholds without matrices

The following proof reconstructs the prime-field case of the [Stickelberger valuation](theta-source-index.md#valuations-and-cyclotomic-symmetry). This chapter uses only odd prime fields. [CLXI](nine-fourier.md) extends the implementation to the field with nine elements. A place over $p$ has exponent $k$ relative to the least primitive root $g_p$, with $1\le k\le p-2$. Its multiplicative character has order $(p-1)/\gcd(p-1,k)$.

**Choose the embeddings together.** Fix a rational prime $p$ occurring in the paths. Let $d$ be the least common multiple of the multiplicative orders at $p$ across all steps. Then $d$ divides $e=p-1$. The smaller ring $\mathbb Z[\zeta_{pd}]$ embeds in $\mathcal O$ even if CLIX removed a redundant factor two, since adjoining a primitive root of twice an odd order gives the same ring.

Over $\mathbb Z_p$, the polynomial $\Phi_d$ splits into distinct linear factors by lifting the simple roots modulo $p$. Label the factors by the units $u$ modulo $d$ using the reduction

```math
\zeta_d\longmapsto g_p^{ue/d}.
```

In each factor we are left with $R=\mathbb Z_p[\zeta_p]$. The polynomial $\Phi_p(1+X)$ is Eisenstein at $p$, so $\pi=\zeta_p-1$ is a uniformizer, $v_\pi(p)=e$ and the residue field is $\mathbb F_p$. The factorization follows also by tensoring the two power bases, whose product generates the smaller ring and has the required rank $e\varphi(d)$.

**One scalar sum.** In component $u$ the character reduces on units to $x^{uk}$. Put $r=(-uk\bmod e)$ in the range from 1 through $e-1$. It is independent of the representative of $u$ because $dk$ is divisible by $e$. A change of nonzero additive frequency multiplies the sum by a root of unity. Use frequency one and expand

```math
g=\sum_{x=1}^{p-1}\chi(x)(1+\pi)^x
  =\sum_{j=0}^{p-1} c_j\pi^j,\qquad
c_j=\sum_{x=1}^{p-1}\chi(x)\binom{x}{j}\in\mathbb Z_p .
```

For $j\lt r$ the reduction of $c_j$ vanishes. Indeed every monomial has exponent $uk+i$ with $0\le i\le j$, and none is divisible by $e$. Summing powers over the cyclic unit group kills each one. At $j=r$ only the leading term survives, with reduction $-1/r!$. Earlier coefficients are divisible by $p$ and so have valuation at least $e\gt r$. Later terms have higher valuation by their explicit powers of $\pi$. Consequently $v_\pi(g)=r$.

**One step.** For a CLIX raw multiplier of corner size $t$ and free block height $n$, sum over its places above $p$.

```math
V_{p,u}(w)=\sum_{v\mid p}
 \left[e\left(nt+\binom{t}{2}\right)
              +t(-u k_v\bmod e)\right].
```

Other places are units here because each scalar Gauss sum multiplied by its complex conjugate equals the corresponding rational prime. Use $+V$ for division and $-V$ for multiplication in the threshold rule. A zero-size corner contributes zero. Different copies of a field share the same $u$. Sorting each step separately would lose this dependence.

**Extension to the working order.** Write $h=\varphi(L)$. The large ring is free of rank $h/(e\varphi(d))$ over the smaller ring. To see this, adjoin $\zeta_L$ to the smaller ring and use consecutive powers below the degree of its relative minimal polynomial. The latter is monic with integral coefficients in the smaller field, hence in its integer ring. These powers span by division and are independent over the smaller field. After completion the same free decomposition holds. Multiplication by a local unit leaves the lattice unchanged. Thus in each component the input constraint is divisibility by $\pi^H$ on each copy of $R$. This argument also applies if a character order at a different prime introduces further ramification above $p$. We count in the smaller ring throughout.

## 4. From thresholds to Smith factors

Write $H=be+r$ with $0\le r\lt e$. The quotient $R/\pi^r R$ has order $p^r$ by the successive residue layers and is killed by $p$ because $r\le e$. Thus the inclusion $\pi^rR\subset R$ has $r$ factors $p$ and $e-r$ factors 1 over $\mathbb Z_p$. Multiplying by $p^b$ gives the local exponents

```math
\underbrace{b,\ldots,b}_{e-r},
\quad
\underbrace{b+1,\ldots,b+1}_{r}.
```

Repeat each block by the extension degree above. Sort all $h$ exponents for each prime separately. Multiplying the resulting prime powers coordinate by coordinate gives the integer Smith factors $s_1\mid\cdots\mid s_h$ by the primary decomposition of finite abelian groups. Their product is the index. The last factor is the exponent of the quotient, hence the least scalar denominator.

For a **single division** put $N=w\bar w=q^{t(t+2n)}$. The conjugation matrix is integral unimodular and the multiplication matrix $M_{\bar w}$ equals $N M_w^{-1}$. Thus its Smith factors are simultaneously those of $M_w$ and the list $N/s_h,\ldots,N/s_1$. This proves $s_i s_{h+1-i}=N$. The reflection need not hold for intersections. The two middle factors of the joint example multiply to 25 while the extremes multiply to 125.

**Back to five.** For $u=1,3$ the valuations of $a$ are respectively 3 and 1. Those of $b$ are 1 and 3. Both individual steps have the same Smith factors. Adding before sorting gives $(6,2)$ for the repeated character and $(4,4)$ for its pairing with the inverse. The maximum is $(6,4)$, proving the table.

Repeat each two-step route $k\ge1$ times. The valuations become $(6k,2k)$ and $(4k,4k)$. Both indices equal $5^{8k}$, their intersection has index $5^{10k}$, and their least denominators are $5^{\lceil 3k/2\rceil}$ and $5^k$. Their ratio $5^{\lceil k/2\rceil}$ is unbounded, despite identical individual Smith data at every step.

## 5. Integral outputs versus an integral difference

Let $A,B$ denote the **final** scalar maps, without intermediate conditions. For a positive integer $m$ set

```math
E_m=\lbrace x\in\mathcal O:(A-B)x\in m\mathcal O\rbrace,
\qquad
J=\lbrace x\in\mathcal O:Ax,Bx\in\mathcal O\rbrace .
```

Here $E_m$ is the equalizer after projection to the additive group $K/m\mathcal O$. This is a torsion group. If one first restricts to $J$, comparison in $\mathcal O/m\mathcal O$ gives $J\cap E_m$. Exact comparison in $K$ gives zero when $A\ne B$. These are three distinct questions. In particular $E_1$ always contains $J$, and intersecting $E_1$ with the integrality domain of either single map recovers $J$ by subtraction.

**Local criterion.** At any prime ideal use $v(0)=+\infty$. The thresholds defining $J$ and $E_1$ are

```math
H_J=\max(0,-v(A),-v(B)),
\qquad H_E=\max(0,-v(A-B)).
```

Unequal valuations give $v(A-B)=\min(v(A),v(B))$, so the thresholds coincide. If both maps are integral here they also coincide. At equal poles $v(A)=v(B)=-a\lt0$, the drop is

```math
H_J-H_E=\min\bigl(a,v(1-B/A)\bigr).
```

This follows by factoring out $A$. Equality $J=E_1$ therefore holds exactly when no common pole has $B/A$ reducing to one. In the repeated quartic example both valuations at five are unequal between routes in every component and there are no other poles. Consequently $E_1=J$ for every positive $k$.

**A genuine drop.** Use the product of the fields of sizes 3 and 7. Let $\omega=\zeta_{21}^7$, $g_3=\omega-\omega^2$, and $g_7$ the cubic sum with $\chi_7(3)=\omega$ and additive frequency one. These are explicit local frequencies. Changing the frequency at seven to 3 multiplies the raw sum by $\omega^{-1}$. Thus $A=1/(g_3g_7)$ and $B=\omega A$. Since $g_3=\omega(1-\omega)$,

```math
J=g_3g_7\mathcal O,\qquad
A-B=\omega^{-1}/g_7,\qquad
E_1=g_7\mathcal O.
```

In particular $x=g_7$ works for the difference and fails for both values. Their constant coefficients are $-1/3$ and $2/3$.

```pycon
>>> def path(frequency):
...     places = (PrimePlace(3, 1), PrimePlace(7, 2, frequency))
...     return (GaussStep(GaussScale(places, 1)),)
>>> left, right = path(1), path(3)
>>> A, B = left[0].operator(), right[0].operator()
>>> A.agreement(B).rank
0
>>> normalization_domain(left, right).index == 21**6
True
>>> agreement_domain(left, right).profile.index == 7**6
True
>>> z = divide(7, 2).scale.raw()
>>> A.apply(z)[0], B.apply(z)[0]
(Fraction(-1, 3), Fraction(2, 3))
>>> all((u-v).denominator == 1 for u, v in zip(A.apply(z), B.apply(z)))
True

```

## 6. The metric changes the answer

Use the positive trace pairing on the entire field,

```math
\langle x,y\rangle=\mathrm{Tr}_{K/\mathbb Q}(\bar x y),
\qquad
H_{ij}=\sum_{d\mid\gcd(L,j-i)} d\mu(L/d).
```

Positivity follows by summing absolute squares over the embeddings. In the power basis, sum $\zeta_L^{u(j-i)}$ over the units $u$ modulo $L$. Inserting $\sum_{c\mid\gcd(u,L)}\mu(c)$ as the unit indicator and summing the resulting geometric series gives the displayed Gram formula, including $i=j$.

Every nonzero integral ideal here is semistable. Multiplication by $\zeta_L$ preserves the ideal in both directions and is an isometry. By [Grayson's symmetry argument](theta-source-index.md#valuations-and-cyclotomic-symmetry), each canonical stage must be invariant. Its rational span is invariant under $\mathbb Q[\zeta_L]=K$, so a nonzero span contains every field multiple of a nonzero vector and equals $K$. There cannot be a proper positive-rank stage. This proves semistability, with no assertion of strict stability.

Moreover if $w\bar w=N$ is rational then $M_w^T H M_w=NH$. Thus both middle lattices in Section 1 have Gram $25H$ in their respective multiplication bases. They are isometric via $a^2x\mapsto abx$. Their **entire** theta series agree by this bijection, for instance with exponent $\langle x,x\rangle$ as in a squared-length convention. The theta series with this metric cannot determine the least denominator of the embedding in the fixed ambient lattice. The same obstruction persists for any number of repetitions.

**Counterexample to changing the metric silently.** At three the raw multiplier is $1+2\omega$ in the basis $1,\omega$ for a primitive cube root. The inclusion and the two induced Grams are

```math
M=\begin{pmatrix}1&-2\cr 2&-1\end{pmatrix},
\quad H=\begin{pmatrix}2&-1\cr -1&2\end{pmatrix},
\quad M^THM=3H,
\quad M^TM=\begin{pmatrix}5&-4\cr-4&5\end{pmatrix}.
```

For the power-coordinate dot product the line generated by $(1,1)$ has squared length 2, less than the covolume 3. It destabilizes. For the trace metric the canonical filtration has one nonzero stage.

```pycon
>>> from lattice_filtration_equations import canonical_filtration
>>> canonical_filtration(((5, -4), (-4, 5)))[1].basis
((1, 1),)
>>> tuple(s.rank for s in certified_domain((c,)).filtration)
(0, 2)
>>> tuple(s.rank for s in certified_domain(first, second).filtration)
(0, 8)

```

## 7. How to check the lattice independently

Run `python -m lattice_filtration_equations.gauss_domains`. The [module](../src/lattice_filtration_equations/gauss_domains.py) exposes three calculations.

* `normalization_domain` uses the local exponents. It returns Smith factors and the thresholds indexed by the shared embeddings for the specified family. Across families with different values of $d$, first pass to a common set of components. Do not compare separately sorted lists to recover intersections.
* `certified_domain` independently forms the cumulative rational operators $C_j$. With all selected rows stacked into a matrix $F$ and common positive denominator $D$, take the column Hermite basis $U$ of the lattice generated by $D I$ and $D F^T$. The desired domain is the dual of the row lattice generated by $I$ and $F$ in the coordinate pairing, so its columns are a basis change of $D U^{-T}$. The code takes column Hermite form, checks every guard on the resulting basis and compares its Smith factors to the local answer. Containment and equal index also prove maximality.
* `agreement_domain` computes the congruence using $F=(A-B)/m$. If $D F$ has Smith entries $s_i$, the required input coordinates are divisible by $D/\gcd(D,s_i)$ in a Smith basis, including $s_i=0$. Reverse that list for increasing divisibility and verify against the Hermite construction. This accounts for cancellation between units that valuations of the two operators alone cannot see. The returned local table is `None`.

The two basis routines also check the cyclic action in the computed lattice and its ambient isometry. They return a typed inclusion and the trace filtration expressed in its source coordinates. They default to rank at most 16. The profile alone materializes a list of length $\varphi(L)$ subject to the CLIX order budget. Cost also depends on integer bit lengths and number of steps. The [tests](../tests/test_gauss_domains.py) check direct multiplication matrices, a residue box modulo the full cleared modulus, a rank-108 profile, invalid bases and the existing bounded congruence solver where applicable.

[Lean](../lean/GaussDomains.lean) proves the scalar threshold and concatenation rules, joint admissibility, arithmetic of complementary blocks, difference divisibility and the rank-two similarity identity. The local-field, Smith and filtration arguments are written mathematics. These examples use finite factors of the [Fourier square](theta-source-index.md#matrix-gauss-sums-and-the-residue-ring). The upstream exchange constant, actual residue characters and a height comparison for an automorphic chain are separate obligations. No new theorem about GRH or novelty of these consequences is asserted.
