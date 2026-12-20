# CXCII — The walker’s hidden origin and the Riemann zeta function

[Ordered pruning](sieve-family.md) · [Proofs about zeta zeros](sieve-zero-proofs.md) · [Numerical replay](../verify_sieve_amplitudes.py) · [Rational certificate](../src/lattice_filtration_equations/sieve_zero_certificate.py)

*Probability amplitudes in the ordered prime sieve*

The detector says **6**. On the divisibility graph with twelve labels the walker could have arrived from 1, 2, 3 or 12. If two independent walkers are both at 6, there are sixteen possible ordered pairs of origins. How much does that one reading conceal?

Here *origin* means the label immediately before the observation. We will count the hidden possibilities, take probability roots and follow the counts as the sieve deletes edges. The sum of squared mean visit counts will give $\zeta(2)$ directly.

**Can the sieve itself determine a cancellation?** The [origin experiment](sieve-origin-spectrum.md) starts with the first prime's actual keep/delete decisions. It derives the critical line from comparisons of positive probability roots across graph sizes. It also shows why the ordinary arrival histogram alone cannot cancel. Sections 11–13 below explore a different measurement with an explicitly chosen test vector.

## 1. What an arrival leaves unknown

For $N\ge2$, join distinct labels in $1,\ldots,N$ if one divides the other. The walker chooses a neighbor uniformly at each step. Write $\Gamma(n)$ for the neighbors of $n$, $d_n$ for their number and $D=\sum_n d_n$. At equilibrium $\pi_n=d_n/D$ because every oriented edge carries probability $1/D$. Thus for the origin $Y$ and arrival $X$,

```math
\Pr(Y=i,X=n)=\frac{\mathbf 1_{i\in\Gamma(n)}}{D},
\qquad \Pr(Y=i\mid X=n)=\frac{\mathbf 1_{i\in\Gamma(n)}}{d_n}.
```

At 6 the four conditional probabilities are $1/4$ apiece. Their positive square roots are $1/2$ apiece. Even with the transition rule, the best guess of the origin succeeds only one time in four. If origin instead means the starting label $t$ steps ago, reversibility gives $\Pr(X_0=i\mid X_t=n)=(K^t)_{ni}$ at equilibrium, where $K$ is the transition matrix.

### Two walkers and one reading

Observe two independent equilibrium walkers at a fixed time, keeping only agreements $C_2$. Each possible triple $(n,i,j)$ of common arrival and ordered origins had probability $1/D^2$ before conditioning. There are $d_n^2$ such triples at $n$. Therefore

```math
S_N=\sum_m d_m^2,\qquad
\Pr(X=n\mid C_2)=\frac{d_n^2}{S_N},\qquad
a_N(n)=\sqrt{\Pr(X=n\mid C_2)}=\frac{d_n}{\sqrt{S_N}}.
```

This is the experiment in [Chapter CLXXXVI](sieve-family.md). At $N=12$, $S_N=258$, so the sixteen histories contribute $16/258$ to the probability of reading 6.

A probability amplitude is a complex coefficient whose squared modulus gives the probability of a specified basis outcome. The hidden origin explains why we must combine alternatives. It leaves their relative phases undetermined. The positive root $a_N$ is one choice for the arrival probabilities. Section 4 keeps the origins explicitly and shows what a measurement of arrival alone misses.

## 2. One walk from the hub and back

The same root can be read from a single walker. Start at the hub 1, which has $d_1=N-1$ neighbors. Let $\tau$ be the first positive return time to 1. Count the starting visit and omit the final one. Define the visit count $V_n$ and its mean $v_N(n)$ by

```math
V_n=\sum_{0\le t\lt\tau}\mathbf 1_{\lbrace X_t=n\rbrace},
\qquad v_N(n)=\mathbb E_1 V_n=\frac{d_n}{d_1}.
```

**Why the ratio is exact.** For $n\ne1$, reverse each path of length $t$ from 1 to $n$ with no intervening 1. All interior degrees cancel in the ratio of the two path probabilities. Thus, writing $T_1$ for the hitting time of 1,

```math
\Pr_1(X_t=n,\tau\gt t)=\frac{d_n}{d_1}\Pr_n(T_1=t).
```

Summing over $t$ gives the ratio, since the finite connected walk hits 1 almost surely. For the hub, $V_1=1$.

For example, solve the visit equations at twelve labels, or check the degree calculation directly.

```pycon
>>> from fractions import Fraction
>>> degrees = [sum(i != j and (i % j == 0 or j % i == 0)
...                for j in range(1, 13)) for i in range(1, 13)]
>>> visits = [Fraction(d, degrees[0]) for d in degrees]
>>> visits[5], sum(x*x for x in visits)
(Fraction(4, 11), Fraction(258, 121))

```

### What two trips count

Successive trips are independent by the strong Markov property at the return. If $V'_n$ counts the second trip, the number of matching pairs is $\sum_n V_nV'_n$. At $N=12$, the expected visit vector and the expected pair count are

```math
v_{12}=\frac{1}{11}(11,6,4,4,2,4,1,3,2,3,1,5),
\qquad \mathbb E\sum_n V_nV'_n=\sum_n v_{12}(n)^2=\frac{258}{121}.
```

A label visited twice on one trip and three times on the next contributes six pairs. Squaring counts from the same trip would also count fluctuations around their means. Independence is what produces the square of the mean.

### Why the root equals a normalized visit count

At any cutoff the stationarity calculation in Section 1 gives the exact identities

```math
a_N(n)=\frac{v_N(n)}{\lVert v_N\rVert_2},\qquad
\frac{a_N(n)}{a_N(1)}=v_N(n),\qquad
\frac1{\Pr(X=1\mid C_2)}=\mathbb E\sum_n V_n V'_n.
```

Root ratios recover mean visit counts from the exact agreement probabilities. The readings for 6 and 1 give $\sqrt{(16/258)/(121/258)}=4/11$, the mean number of visits to 6 per trip.

## 3. Why the reciprocal integers appear

Before any pruning, $n$ has $\lfloor N/n\rfloor-1$ larger multiples and $\tau_0(n)-1$ smaller divisors, where $\tau_0$ counts positive divisors. Hence

```math
v_N(n)=\frac{\lfloor N/n\rfloor+\tau_0(n)-2}{N-1}
\longrightarrow\frac1n\qquad(n\text{ fixed}).
```

For $k$ successive trips, count all matching $k$-tuples of visits. Independence makes the expected count $\sum_n v_N(n)^k$. Write $V_n^{(j)}$ for the visits on trip $j$.

### Passing from one label to the sum

Extend the vectors by zero beyond $N$. After division by $N$, the larger-multiple counts are bounded by $1/n$ and converge to $1/n$. They converge in $\ell^u$ for real $u\gt1$ by domination. For the smaller-divisor counts $B_n$, pairing divisors gives $B_n\le2\sqrt N$ and counting multiples gives $\sum B_n\le N(1+\log N)$. Thus

```math
\sum_n (B_n/N)^u\le(2/\sqrt N)^{u-1}(1+\log N)\longrightarrow0.
```

The factor $N/(N-1)$ tends to one. Therefore $v_N\to(1/n)_{n\ge1}$ in $\ell^u$. Taking powers gives the zeta series directly for every integer $k\ge2$,

```math
\lim_{N\to\infty}\mathbb E\sum_{n=1}^N\prod_{j=1}^k V_n^{(j)}
=\lim_{N\to\infty}\sum_{n=1}^N v_N(n)^k
=\sum_{n=1}^\infty n^{-k}=\zeta(k).
```

Consequently $k$ independent stationary walkers conditioned on agreement have limiting location law $n^{-k}/\zeta(k)$. A lone stationary walker gives the divergent harmonic series in relative weights. For two, the root tends to $1/(n\sqrt{\zeta(2)})$ and the hub receives $6/\pi^2$ of all agreements.

| Labels $N$ | Mean visits to 6 | Expected pairs | Expected triples |
|--:|--:|--:|--:|
| 12 | 0.363636 | 2.132231 | 1.454545 |
| 100 | 0.181818 | 1.902663 | 1.233655 |
| 1,000 | 0.168168 | 1.723920 | 1.204533 |
| 10,000 | 0.166817 | 1.662396 | 1.202249 |
| 100,000 | 0.166682 | 1.648107 | 1.202073 |
| 1,000,000 | 0.166668 | 1.645451 | 1.202059 |
| Limit | $1/6$ | $\zeta(2)\approx1.644934$ | $\zeta(3)\approx1.202057$ |

### A single trip for a complex exponent

Give each visit to $n$ the reward $(d_n/d_1)^{s-1}$. Its expected total during one trip is $\sum_{n\le N}v_N(n)^s$. This tends to $\zeta(s)$ for $\sigma=\Re s\gt1$. Indeed the absolute tail is bounded by the tail of $\sum v_N(n)^\sigma$, uniformly small for large $N$ by the norm convergence just proved. Complex rewards use the real logarithm of each positive ratio.

## 4. Keeping the origin in the amplitude

At label 6 the sixteen possible origin pairs are distinct. Their probabilities add. Adding sixteen identical amplitudes and then squaring would give a different answer. To represent the distinction, attach a separate orthogonal basis vector $e_{ij}$ to every ordered origin pair and write

```math
b_{N,n}=\frac1{\sqrt{S_N}}\sum_{i,j\in\Gamma(n)} e_{ij},
\qquad \Psi_N=\sum_{n=1}^N e_n\otimes b_{N,n}.
```

The probability of arrival $n$ is $\lVert b_{N,n}\rVert^2=a_N(n)^2$ and $\lVert\Psi_N\rVert=1$. At 6 each of the sixteen components has amplitude $1/\sqrt{258}$, so the length is $4/\sqrt{258}$. This is a joint amplitude model with all phases set to zero. The random walk specifies the probabilities and permits other phase choices.

### Two ways of forgetting

Classically we sum over $i,j$ and retain only the arrival probabilities. In the joint amplitude model one can instead form the reduced matrix on arrivals by summing products over matching origin records. For this positive choice its entries are

```math
\rho_N(m,n)=\langle b_{N,m},b_{N,n}\rangle
=\frac{\lvert\Gamma(m)\cap\Gamma(n)\rvert^2}{S_N}.
```

The same formula is the overlap of the two vectors of positive roots of the joint probabilities. Its diagonal gives the measured distribution. For example, 2 and 3 share exactly the origins 1, 6 and 12 on the twelve-label graph. Thus $\rho_{12}(2,3)=9/258$, whereas the pure arrival vector alone gives $a_{12}(2)a_{12}(3)=24/258$.

**A phase the detector misses.** Change the sign of just the history $(3,1,1)$. Every origin and arrival probability stays fixed, but $\rho_{12}(2,3)$ falls from $9/258$ to $7/258$. In a coherent model a measurement in the directions $(e_2\pm e_3)/\sqrt2$ would have probability difference $2\Re\rho_{12}(2,3)$. A detector that only reads the label cannot make this comparison.

### Why the least common multiple enters

For fixed $m,n$ the common neighbors above both labels are the common multiples. The remaining possibilities are bounded in number independently of $N$. With $\ell=\mathrm{lcm}(m,n)$ we get $\lvert\Gamma(m)\cap\Gamma(n)\rvert=N/\ell+O_{m,n}(1)$. By Section 3, $S_N/N^2\to\zeta(2)$. Therefore

```math
\rho(m,n)=\frac{1}{\zeta(2)\mathrm{lcm}(m,n)^2},
\qquad
\frac{\rho(m,n)}{\sqrt{\rho(m,m)\rho(n,n)}}=\frac{\gcd(m,n)^2}{mn}.
```

The diagonal is the zeta distribution. The off-diagonal entries describe how much the *possible origins* overlap in this model. An arrival histogram cannot establish which joint phases were used or whether any coherence was present.

## 5. What if the detector reports the origins?

Suppose the two walkers agree and we learn their previous labels $I,J$ but lose the common arrival $X$. How far can we reverse the experiment? A useful statistic is $G=\gcd(I,J)$.

**Origin law.** On the full graph, the limiting joint law is

```math
\Pr(X=n,G=g\mid C_2)=
\frac{\mathbf 1_{n\mid g}}{\zeta(2)^2 g^2}.
```

Thus given $G=g$, the lost arrival is uniform on the divisors of $g$. If $G=6$, the four possibilities $1,2,3,6$ have equal probability. Conversely, given $X=n$, the ratio $G/n$ has the zeta distribution with exponent 2.

**Proof.** For fixed $n$, almost all its neighbors are larger multiples. Conditional on $X=n$ and agreement, the two origins are independent and uniform among the neighbors. Up to an error tending to zero, they are $nA,nB$ with $A,B$ independent and uniform through $\lfloor N/n\rfloor$. For a fixed finite set of primes, the probability of avoiding every common prime divisor in that set tends to the product of $1-p^{-2}$ by counting residues. Primes above $y$ contribute at most $\sum_{j\gt y}j^{-2}$ by the union bound. Hence the coprime probability tends to $1/\zeta(2)$.

Requiring $h$ to divide both integers and the quotients to be coprime gives limiting probability $h^{-2}/\zeta(2)$ for their gcd to be $h$. Multiply by the limiting probability $n^{-2}/\zeta(2)$ of $X=n$ and put $g=nh$. The joint masses sum to one since $n$ and $h$ each run through the positive integers.

This also explains the matrix in Section 4. Both $m$ and $n$ are candidate arrivals exactly when they divide $g$ in the limiting divisor model. Summing the joint mass per divisor over the common possibilities gives

```math
\rho(m,n)=\frac{1}{\zeta(2)^2}
\sum_{\mathrm{lcm}(m,n)\mid g}g^{-2}
=\frac{1}{\zeta(2)\mathrm{lcm}(m,n)^2}.
```

### A second zeta identity from the same origins

The purity $\mathrm{tr}(\rho^2)=\sum_{m,n}\lvert\rho(m,n)\rvert^2$ measures how far the positive model of Section 4 is from a pure state, whose purity is one. Counting pairs by their least common multiple gives

```math
\mathrm{tr}(\rho^2)=\frac{1}{\zeta(2)^2}
\prod_p\sum_{j\ge0}(2j+1)p^{-4j}
=\frac{\zeta(4)^3}{\zeta(8)\zeta(2)^2}=\frac7{15}.
```

Indeed the maximum of two prime exponents is $j$ in $(j+1)^2-j^2$ ways. The local sum is $(1+x)/(1-x)^2$ at $x=p^{-4}$. The finite purities converge too, since $\lvert\rho_N(m,n)\rvert^2\le\rho_N(m,m)\rho_N(n,n)$ and Section 3 controls the diagonal tails.

Keeping only a diagonal matrix would give purity $\zeta(4)/\zeta(2)^2=2/5$. The pure root vector gives 1. All three choices predict the same label frequencies.

## 6. What the prime sieve changes

The coordinate lattice records the agreement count. For each tail $n$, sum the basis vectors for all ordered pairs of outgoing arcs from $n$. There are $d_n^2$ orthogonal terms. Different tails have disjoint support, so the Gram matrix is $\mathrm{diag}(d_n^2)$. Its coordinate lengths, normalized together, are the two-walker amplitudes. Reversing the ordered arcs identifies their heads with possible origins. The full arc records keep the tail, whereas Section 4 compares records after omitting the tail.

To build the ordered sieve, direct each edge from strict divisor to multiple. Keep all hub arrows. Process primes $p_1=2,p_2=3,\ldots$ in order. When a prime first claims a composite, keep only the incoming arrows from 1 and that prime. If $P_m$ projects onto multiples of $m$ and $E_m$ onto label $m$, the remaining targets of row $m\gt1$ after $r$ steps are selected by

```math
(I-E_m)P_m\prod_{i\le r,\ p_i\lt m}(I-P_{p_i}).
```

Every composite retains its least prime divisor. A prime has only its hub arrow coming in. Symmetrize again for the walk. At $N=12$, processing 2 deletes $3\to6$ and keeps $2\to6$. The hub probability conditional on agreement rises from $121/258$ to $121/188$. Processing 3 makes no further change at this cutoff.

The origin set at 6 shrinks from $\lbrace1,2,3,12\rbrace$ to $\lbrace1,2\rbrace$. The new conditional probability there is $4/188$. The lost possibility of arriving from 12 illustrates why we must distinguish the symmetric walk from the directed divisibility test.

### A fixed number of processed primes

Keep $r$ finite as $N$ grows. Put $Q_r=\prod_{i\le r}p_i$ and $U_r=\lbrace n\ge1:\gcd(n,Q_r)=1\rbrace$. The set $U_r$ includes 1. Counting residues over a full period gives the surviving fraction $W_r$ and the fraction $b_i$ first claimed by prime $p_i$,

```math
W_0=Q_0=1,\qquad W_r=\prod_{i\le r}(1-p_i^{-1}),
\qquad b_i=W_{i-1}/p_i=W_{i-1}-W_i.
```

The limiting degree ratio $w_r(n)=\lim_{N\to\infty}d_n/N$ has four cases.

| Coordinate | Weight | Reason |
|:--|:--|:--|
| Hub $1$ | $1$ | All other labels are neighbors. |
| Processed $p_i$ | $b_i$ | Its multiples avoid earlier primes. |
| $n\in U_r$, $n\gt1$ | $W_r/n$ | The multiplier must also survive. |
| All other labels | $0$ | An earlier prime removed the row. |

## 7. A family of walker normalizers

Pruning retains the hub. Hence the expected number of visits to $n$ per trip still equals $d_n/(N-1)$, now using the new degree. The larger-multiple counts divided by $N$ are still bounded by $1/n$, and the incoming counts only decrease. Section 3 gives convergence of the visit vector to $w_r$ in $\ell^u$ for every $u\gt1$.

Taking $u=2$ proves norm convergence of the probability roots to $a_r=w_r/\sqrt{F_r(2)}$. For $s=\sigma+it$ with $\sigma\gt1$, use real logarithms of positive weights and define

```math
Z_r(s)=\sum_{n\in U_r}n^{-s}
=\zeta(s)\prod_{i\le r}(1-p_i^{-s}),\qquad
F_r(s)=\sum_{w_r(n)\gt0}w_r(n)^s.
```

Separating the four rows of the table gives the normalizer of [Rikula’s sieve family](../paper/sieve-family/sieve-family.tex),

```math
F_r(s)=1+\sum_{i\le r}b_i^s+W_r^s\bigl(Z_r(s)-1\bigr).
```

For example, $F_0(2)=\zeta(2)$, whereas $F_2(2)=7/6+2\zeta(2)/27$. The changing hub mass $1/F_r(2)$ is the first reason to distinguish the measured graph law from the zeta law.

In particular the mean number of matching visits of two trips after $r$ steps tends to $F_r(2)$. The limiting conditional probability at label $n$ for $k$ walkers is $w_r(n)^k/F_r(k)$. Stage zero gives the zeta law directly. After pruning, we need to account for the deleted edges.

### How the possible origins split

Write $K_r(m,n)$ for the limiting fraction of labels that are neighbors of both $m$ and $n$. Fix the labels first. Smaller divisors have zero density. The remaining origin sets are the hub’s full row, the disjoint sets first claimed by the processed primes and the surviving multiples of each $n\in U_r$ above 1. Hence

```math
K_r(1,n)=w_r(n),\qquad K_r(p_i,p_j)=\mathbf 1_{i=j} b_i
\quad(i,j\le r).
```

For $m,n\in U_r$ above 1 we have $K_r(m,n)=W_r/\mathrm{lcm}(m,n)$. The other cases are zero up to symmetry. The reduced matrix with positive joint amplitudes is therefore $\rho_r(m,n)=K_r(m,n)^2/F_r(2)$, where the subscript now denotes the stage.

Its purity follows by separating the processed rows from the surviving rows in Section 5,

```math
\mathrm{tr}(\rho_r^2)=
\frac{1+3\sum_{i\le r}b_i^4+
 W_r^4\bigl(Z_r(4)^3/Z_r(8)-1\bigr)}{F_r(2)^2}.
```

Each processed prime contributes its diagonal and two entries with the hub. For the surviving block use the same local sum as before over unprocessed primes and remove the hub pair, already counted as 1. The agreement probabilities alone give the diagonal. The shared-origin counts supply the remaining entries.

## 8. Recovering a prime from a length

Suppose only the ranked limiting probabilities $u_0\gt u_1\gt\cdots$ remain. The hub is largest. Its weight is one, so $x_i=\sqrt{u_i/u_0}$ recovers each positive non-hub weight. With $k$ walkers the inverse power is $1/k$. Only for two walkers is it also the probability amplitude relative to the hub.

This is a statement about one graph family. The root gives a length. To interpret it as a particular prime or surviving integer we use the increasing order of pruning.

### The stopping rule

The [reconstruction theorem](../paper/sieve-family/sieve-family.tex#L49-L166) orders the weights as $b_1,\ldots,b_r$ followed by $W_r/n$ for increasing $n\in U_r$ above 1. Indeed $b_{i+1}/b_i=(p_i-1)/p_{i+1}\lt1$, and the first survivor has weight $b_{r+1}$. Start at $R=1$. At step $i$ examine $R/x_i$ and $T=(R-x_i)/x_{i+1}$.

| $R$ | $x_i$ | $x_{i+1}$ | $R/x_i$ | $T$ | Decision |
|:--|:--|:--|:--|:--|:--|
| $1$ | $1/2$ | $1/6$ | $2$ | $3$ | Record 2 |
| $1/2$ | $1/6$ | $1/15$ | $3$ | $5$ | Record 3 |
| $1/3$ | $1/15$ | $1/21$ | $5$ | $28/5$ | Stop before 5 |

At a processed step $R=W_{i-1}$, so $T=p_{i+1}$ and we replace $R$ by $R-x_i$. At the first unprocessed prime $p$, the next survivor is the following prime $q$, since Bertrand’s postulate gives $q\lt2p\le p^2$. Thus $T=q(p-1)/p$ fails the integer test. The first $r+1$ non-hub ratios agree with every later stage. The next one distinguishes the stop.

Here the observed probability ratios are $1/4,1/36,1/225,1/441$. The first two roots are the contributions from 2 and 3. The next two are $W_2/5$ and $W_2/7$. The table distinguishes them without using any label. No finite prefix certifies that every prime has acted.

### Correcting the hub

Now $R=W_r$, and $R/x_i$ labels every remaining row. The hub needs special care. Simply deleting the processed prime coordinates leaves a 1 where the survivor formula requires $W_r$. Let $D_r$ multiply coordinate 1 by $W_r$, keep $U_r$ above 1 and set all other coordinates to zero. Then

```math
(D_r a_r)_n=\frac{W_r}{\sqrt{F_r(2)}}\frac{\mathbf 1_{U_r}(n)}{n},
\qquad \frac{(D_r a_r)_n}{\lVert D_r a_r\rVert_2}
=\frac{\mathbf 1_{U_r}(n)}{n\sqrt{Z_r(2)}}.
```

For example, row 25 has weight $1/75$ after 2 and 3. Its ratio to the corrected hub is $1/25$. This exact reconstruction presumes the ordered rule and limiting data. At $N=12$ the cutoffs 2 and 3 in Section 6 even have identical graphs.

## 9. Reading an Euler factor from a projection

For real $u\gt1$ and real $t$, form the unit vector on the surviving coordinates

```math
\phi_r(u,t)_n=\frac{\mathbf 1_{U_r}(n)n^{-u/2-it}}{\sqrt{Z_r(u)}}.
```

The corrected two-walker vector is $\phi_r(2,0)$. Raising its positive coordinates to $u/2$ and renormalizing gives $\phi_r(u,0)$. The phases $e^{-it\log n}$ are an additional choice. They leave every coordinate probability unchanged. We always take the limit of finite graphs first.

### Splitting off the next prime

**Proposition 1.** Put $q=p_{r+1}$. Write each $n\in U_r$ uniquely as $q^jm$ with $j\ge0$ and $m\in U_{r+1}$. Under this reindexing the amplitude factors exactly,

```math
\phi_r(u,t)_{q^jm}
=\underbrace{\sqrt{1-q^{-u}}\ q^{-j(u/2+it)}}_{g_q(u,t)_j}
\ \phi_{r+1}(u,t)_m.
```

**Proof.** The geometric series gives

```math
\sum_j\lvert g_q(u,t)_j\rvert^2=1,\qquad
Z_{r+1}(u)=(1-q^{-u})Z_r(u).
```

Substitution gives the identity. Reindexing preserves the inner product, so the two factors form a tensor product.

The projection $I-P_q$ keeps precisely $j=0$. Consequently

```math
\lVert(I-P_q)\phi_r\rVert_2^2=1-q^{-u},
\qquad \frac{(I-P_q)\phi_r}{\lVert(I-P_q)\phi_r\rVert_2}=\phi_{r+1}.
```

The reciprocal of this squared length is the Euler factor. At $u=2$ the first two surviving probabilities are $3/4$ and $8/9$, giving $2/3$ together. They differ from the uniform sieve density $W_2=1/3$. In the graph, pruning also changes row weights. The projection identity applies **after** the hub correction.

### Restoring every coordinate

Reverse the split for the processed primes. In the example $300=2^2\cdot3\cdot25$, the three ratios to the respective first coordinates are $1/4$, $1/3$ and $1/25$. Their product is $1/300$. Thus every finite stage recovers the same vector $\phi_0(2,0)$, including its normalization.

At full pruning only 1 survives all filters and prime rows have weights $b_i$. Their relative sizes still give $b_i/(1-\sum_{j\lt i}b_j)=1/p_i$. There is no positive $W_\infty$ to divide by. Instead, truncate the restored product to the first $r$ primes. Under the full zeta law the omitted mass is $1-\prod_{p\gt p_r}(1-p^{-u})$, which tends to zero by absolute convergence. The normalized truncations therefore converge in norm.

## 10. What can an overlap measure?

Use $\langle x,y\rangle=\sum_n\overline{x_n}y_n$. For $u,v\gt1$, the product of two root amplitudes averages their real exponents and subtracts their phases,

```math
\langle\phi_r(u,t),\phi_r(v,t')\rangle
=\frac{Z_r((u+v)/2+i(t'-t))}{\sqrt{Z_r(u)Z_r(v)}}.
```

At $t=t'=0$ this is the affinity of the two probability laws. Cauchy–Schwarz gives $Z_r((u+v)/2)^2\le Z_r(u)Z_r(v)$, with strict inequality for $u\ne v$ at every finite stage. Thus $\log Z_r$ is strictly convex. More precisely, differentiating the absolutely convergent series twice gives

```math
-\frac{Z'_r(u)}{Z_r(u)}=\mathbb E[\log n],
\qquad (\log Z_r)''(u)=\mathrm{Var}(\log n)
=\sum_{p\gt p_r}\frac{p^{-u}(\log p)^2}{(1-p^{-u})^2}.
```

Here $n$ has law $\lvert\phi_r(u,0)_n\rvert^2$, and the sum runs over all primes when $r=0$. Each variance term comes from one geometric exponent in Proposition 1.

### Does the hidden origin change this answer?

Write $L_t e_n=n^{-it}e_n$. The expectation $\mathrm{tr}(\rho L_t)$ uses only the diagonal. It therefore agrees with $\langle\phi_0(2,0),L_t\phi_0(2,0)\rangle$ for the pure root vector. Thus the same zeta ratio survives all three descriptions in Section 5 despite their different purities.

### A vertical line and a pole

At equal $u=v$ and stage zero the overlap is $\zeta(u+it)/\zeta(u)$ when the first phase is zero and the second is $t$. This classical characteristic function is the expectation of $e^{-it\log n}$. The Euler product precludes a zero here. For two walkers a quantitative bound follows from $\lvert1-p^{-2-it}\rvert\le1+p^{-2}$,

```math
\frac{\lvert\zeta(2+it)\rvert}{\zeta(2)}
\ge\prod_p\frac{1-p^{-2}}{1+p^{-2}}
=\frac{\zeta(4)}{\zeta(2)^2}=\frac25.
```

The uncorrected graph gives a different overlap. Set $A_r(u,t)_n=w_r(n)^{u/2+it}/\sqrt{F_r(u)}$ on positive rows and zero elsewhere. Its overlap at times $0,t$ is $F_r(u+it)/F_r(u)$. From Section 7, the residue of $F_r$ at 1 is $W_r^2$. For fixed finite $r$ and real $c$, the Laurent expansion gives

```math
\lim_{\epsilon\downarrow0}\langle A_r(1+\epsilon,0),A_r(1+\epsilon,c\epsilon)\rangle
=\lim_{\epsilon\downarrow0}\frac{F_r(1+(1+ic)\epsilon)}{F_r(1+\epsilon)}
=\frac{1}{1+ic}.
```

The residue cancels. All finite stages have this same rescaled limit. Full pruning changes the result because $F_\infty(1)=1+\sum_i b_i=2$. Dominated convergence gives 1 for that overlap.

## 11. A probability amplitude in the critical strip

A direct substitution of $u=1/2$ into Section 10 would require normalizing $\sum_n n^{-1/2}$. Even the vector with entries $n^{-1/2-it}$ has divergent squared norm $\sum_n1/n$. To reach the strip, we need a different operation.

### The first prime and its square

Apply the signed combination $I-3P_2+2P_4$ to the coordinate weights $n^{-s}$. Its diagonal repeats $1,-2,1,0$. With $f(x)=x^{-s}$ the contribution of block $j$ is a second difference centered at $m=4j+2$,

```math
B_j(s)=f(m-1)-2f(m)+f(m+1).
```

For $\sigma=\Re s\gt1$, collecting the multiples of 2 and 4 gives

```math
H_0(s)=\sum_{j\ge0}B_j(s)
=(1-2^{1-s})(1-2^{-s})\zeta(s).
```

Each block cancels the constant and linear terms of $f$. Integrating $f''$ twice shows why this suffices. Let $T(x)$ equal $1-\lvert x-m\rvert$ for $\lvert x-m\rvert\le1$ at each center $m=4j+2$, and zero elsewhere. Then

```math
M(s)=\int_1^\infty T(x)x^{-s-2}\;dx,\qquad
H_0(s)=s(s+1)M(s).
```

The integral converges absolutely and locally uniformly for $\sigma\gt-1$. Indeed the integral of $T f''$ over each triangle equals $B_j$. This continues the identity, with the pole at 1 canceled.

### A positive density and a complex phase

For real $\sigma\gt-1$, set $\psi_{\sigma,t}(x)=\sqrt{T(x)x^{-\sigma-2}/M(\sigma)}\ x^{-it}$ in $L^2([1,\infty),dx)$. These are unit vectors and, for $s=\sigma+it$ in the open critical strip,

```math
\langle\psi_{\sigma,0},\psi_{\sigma,t}\rangle
=\frac{M(s)}{M(\sigma)}
=\frac{(1-2^{1-s})(1-2^{-s})\zeta(s)}{s(s+1)M(\sigma)}.
```

Both elementary factors are nonzero for $0\lt\sigma\lt1$. The vectors are orthogonal exactly at zeta zeros in the strip. This probability density comes from the signed sieve calculation. The walkers alone supply neither its interpolation between integers nor its phase.

## 12. A test on the two-walker vector at every finite stage

Can we keep the actual probability roots in the inner product? We can, by putting the cancellation into a second vector. The construction uses only the processed primes and the next prime. It requires no evaluation of $\zeta$ to define either vector from exact agreement data.

### Building the test

Set $Q=Q_r$, $q=p_{r+1}$ and $L=Qq^2$. To find a signed filter, assign coefficients $1,A,B$ to the identity and the two projections onto multiples of $q$ and $q^2$. Vanishing on multiples of $q^2$ requires $1+A+B=0$. Zero average over the surviving labels requires $q^2+qA+B=0$. Solving gives the following diagonal on $1\le a\le L$,

```math
c_a=\mathbf 1_{U_r}(a)\left(1-(q+1)\mathbf 1_{q\mid a}
+q\mathbf 1_{q^2\mid a}\right).
```

The three weights on surviving labels are $1$ when $q\nmid a$, $-q$ when $q$ divides $a$ exactly once, and zero when $q^2\mid a$. The pattern is the diagonal of

```math
\prod_{i\le r}(I-P_{p_i})\ (I-(q+1)P_q+qP_{q^2}).
```

For $r=1$, the odd positions $1,3,\ldots,17$ carry $1,-3,1,1,0,1,1,-3,1$. All even positions vanish. In general $c_L=0$, $c_{L-a}=c_a$ for $1\le a\lt L$, and $\sum_a c_a=0$. Indeed the counts in $U_r$ at divisibility levels $1,q,q^2$ are in the ratio $q^2:q:1$ by coprimality. Reflection then gives $\sum_a a c_a=0$.

For $n=jL+a$ with $j\ge0$ and $1\le a\lt L$, let $n^*=jL+L-a$ and $m=jL+L/2$. Define $h_{r,s}(n)=0$ at multiples of $L$, and elsewhere put

```math
h_{r,s}(n)=\frac{n c_a}{2}
\left(n^{-s}+(n^*)^{-s}-2m^{-s}\right).
```

**Theorem 2.** For $\Re s\gt-1/2$ this test is a holomorphic $\ell^2$ vector. With the removable value at $s=1$ understood, its pairing is

```math
\sqrt{Z_r(2)}\ \langle\phi_r(2,0),h_{r,s}\rangle
=(1-q^{1-s}) Z_{r+1}(s)=H_r(s).
```

Equivalently, on the original agreement vector itself,

```math
\langle a_r,D_r h_{r,s}\rangle
=\frac{W_r}{\sqrt{F_r(2)}}(1-q^{1-s})Z_{r+1}(s).
```

Thus in $0\lt\Re s\lt1$, at every finite stage, the overlap has the same zeros with the same multiplicities as $\zeta$. It is a scalar product with an explicitly constructed test. A zero of the raw normalizer $F_r$ would be a different condition.

## 13. Proof and control of the error

**Proof of Theorem 2.** In the scalar product with $\phi_r(2,0)$ the factor $n$ cancels. Reflection gives equal sums for $n$ and $n^*$ and the center term vanishes by $\sum c_a=0$. Thus after removing the normalization each block contributes exactly

```math
B_{r,j}(s)=\sum_{a=1}^L c_a(jL+a)^{-s}.
```

For $\sigma\gt1$, the contribution from survivors divisible by $q$ is $q^{-s}Z_r(s)$, and that from multiples of $q^2$ is $q^{-2s}Z_r(s)$. Collecting them gives

```math
H_r(s)=\left(1-(q+1)q^{-s}+q^{1-2s}\right)Z_r(s)
=(1-q^{1-s})Z_{r+1}(s).
```

For the continuation, put $d=\lvert a-L/2\rvert$ and $x_j=jL+1$. The second difference in Section 12 is the integral of $f''(m+y)$ against $d-\lvert y\rvert$ for $-d\le y\le d$. When $\sigma\gt-1$, its modulus is at most

```math
\lvert s(s+1)\rvert\ d^2 x_j^{-\sigma-2}.
```

Consequently $h_{r,s}(n)=O_{r,s}(n^{-\sigma-1})$. The square sum converges locally uniformly for $\sigma\gt-1/2$, so the finite vector truncations converge locally in norm to a holomorphic vector. The scalar block sum converges locally absolutely even for $\sigma\gt-1$. Uniqueness of analytic continuation proves the first pairing. The second follows from $D_r=D_r^*$ and Section 8.

For $a=1$ the leading term of $h_{r,s}(jL+1)$ is $s(s+1)(L/2-1)^2m^{-s-1}/2$ by Taylor expansion as $j\to\infty$. It is nonzero throughout the strip, so orthogonality never comes from a zero test vector. The factors $1-p_i^{-s}$ and $1-q^{1-s}$ can vanish only on $\Re s=0$ and $\Re s=1$, respectively. This proves the multiplicity statement.

### A bound for complete periods

Let $H_{r,J}=\sum_{0\le j\lt J} B_{r,j}$ and $C_r=\tfrac12\sum_{a=1}^L\lvert c_a\rvert(a-L/2)^2$. The same estimate, followed by the integral comparison for the decreasing powers of $x_j$, gives for $J\ge1$ and $\sigma\gt-1$

```math
\lvert H_r(s)-H_{r,J}(s)\rvert
\le \frac{C_r\lvert s(s+1)\rvert}{L(1+\sigma)}
\bigl((J-1)L+1\bigr)^{-1-\sigma}.
```

**Back to one walker.** Set $g=D_r h_{r,s}$. The visit vectors converge in $\ell^2$ to $w_r$. Since $g\in\ell^2$, Cauchy–Schwarz and Theorem 2 give a one-trip formula even in the strip,

```math
\lim_{N\to\infty}\mathbb E_1\sum_{0\le t\lt\tau}g(X_t)
=\langle w_r,g\rangle=W_r H_r(s).
```

The cancellation is in the complex reward. The transition probabilities remain unchanged.

## 14. Numerical checks and interpretation

At $s=2$ the first signed series gives $H_0(2)=\pi^2/16$. For a test inside the strip, use $s=1/2+3i$. The table compares complete blocks against the product in Theorem 2 with zeta evaluated separately from the Euler transformation of the alternating eta series.

| Stage $r$ | Period $L$ | $C_r$ | Blocks $J$ | Absolute error | Tail bound |
|--:|--:|--:|--:|--:|--:|
| 0 | 4 | 1 | 25,000 | $2.40\times10^{-8}$ | $5.38\times10^{-8}$ |
| 1 | 18 | 192 | 5,555 | $1.28\times10^{-7}$ | $2.30\times10^{-6}$ |
| 2 | 150 | 72,400 | 666 | $1.54\times10^{-6}$ | $1.05\times10^{-4}$ |

Each row uses about 100,000 labels. Later stages have longer periods and a larger bound at the same budget. These examples give no computational advantage to deeper pruning.

### Near the first zero

Take $t_{0}=14.134725141734694$, a rounded ordinate of the first nontrivial zeta zero of positive height. At $s=1/2+it_{0}$ the complete four-term blocks give the following magnitudes. Bounds in both tables are rounded upward.

| Blocks $J$ | Largest label | $\lvert H_{0,J}(s)\rvert$ | Tail bound |
|--:|--:|--:|--:|
| 10 | 40 | $1.50\times10^{-2}$ | $1.49\times10^{-1}$ |
| 100 | 400 | $4.42\times10^{-4}$ | $4.24\times10^{-3}$ |
| 1,000 | 4,000 | $1.40\times10^{-5}$ | $1.33\times10^{-4}$ |
| 10,000 | 40,000 | $4.42\times10^{-7}$ | $4.19\times10^{-6}$ |

At the same height, the unmodified two-walker overlap has magnitude about $0.419970$. Its lower bound is $0.4$ at every height. The small value in the second table comes from the signed filter and the change of real exponent. A small computed residual cannot certify an exact zero. The [companion proof](sieve-zero-proofs.md) replaces this experiment with an exact rational certificate for a disk containing a single simple zero.

## 15. Scope, replay and sources

A reading fixes the arrival and leaves its origin uncertain. The positive root of its two-walker probability measures the mean visits per return trip, up to scale. This is the direct route from the walk to zeta. The additional choice of joint amplitudes describes shared origins. The signed test extends the pairing into the strip.

**What remains open.** The functional equation implies a reflected zero at $1-\overline{s}$ whenever the overlap in Theorem 2 vanishes in the strip. This symmetry is inherited from zeta. Reflection alone gives no reason for the two points to coincide. Uniqueness inside a reflection-invariant disk does force coincidence locally. It does not prove the Riemann hypothesis. A concrete question for the sieve model is whether one can reduce the growth of $C_r$ by using shorter cancellations on the surviving coordinates while keeping an explicit, zero-free multiplier in the strip.

### Reproduce the calculations

From the repository root run

```bash
python -I -S -B verify_sieve_amplitudes.py
```

The script uses Python 3.10 or later and the standard library. It solves the twelve-label visit equations with fractions, enumerates origin pairs, checks the limiting purity sum and counts graph edges through a million labels. It checks the decoder and four masks, then compares direct and reflected sums against a separate eta calculation. The absolute allowance $2\times10^{-11}$ covers numerical comparisons empirically. These tests are finite evidence. The analytic proofs are the written arguments above.

### Reading guide

1. **Pauli Rikula.** [Research index](../paper/README.md), [divisibility walk](divisibility-walk.md), [walker observations, §6](walker-zeta.md), [sieve recognition](sieve-walk.md) and [ordered pruning](sieve-family.md). These supply the lattice construction and distinguish degree data from graph recognition.
2. **Pauli Rikula.** [The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning](../paper/sieve-family/sieve-family.tex), §§1–4, 7, 10 and 18. The stage decoder, normalizer, residue and continued zero relation for $F_r-(1+\sum_{i\le r}b_i^s-W_r^s)$ are prior results. The [later reconstruction paper](https://github.com/kummahiih/prime-sieve-functions/blob/99f171f802abaf054b9f870d349d0d259cf5821d/paper/sieve-family.tex#L904-L918), Appendix E.5, uses square roots to quantify statistical separation.
3. **R. Mack et al.** [Riemann zeta function from wave-packet dynamics](https://doi.org/10.1103/PhysRevA.82.032119), *Physical Review A* **82**, 032119 (2010), §II. Logarithmic phases and zeta autocorrelations. See also T. Aoyama and T. Nakamura, [Zeros of zeta functions and zeta distributions on ℝᵈ](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B34/pdf/B34_003.pdf), *RIMS Kôkyûroku Bessatsu* **B34** (2012), 39–48.
4. **NIST Digital Library of Mathematical Functions.** [§25.2](https://dlmf.nist.gov/25.2), [§25.4](https://dlmf.nist.gov/25.4), [§25.6](https://dlmf.nist.gov/25.6) and [§25.10](https://dlmf.nist.gov/25.10) cover the Euler product, continuation, reflection, integer values and zeros. [LMFDB](https://www.lmfdb.org/zeros/zeta/) provides tabulated zero ordinates.
5. **D. Aldous and J. Fill.** [Reversible Markov Chains and Random Walks on Graphs](https://www.stat.berkeley.edu/users/aldous/RWG/book.pdf#page=30), Lemma 2.6, gives the excursion identity. **IBM Quantum Learning**, [Multiple systems and reduced states](https://quantum.cloud.ibm.com/learning/en/courses/general-formulation-of-quantum-information/density-matrices/multiple-systems), describes the partial trace used in Section 4.

The chapter derives the origin and signed-test formulas without claiming priority. The [Lean scope](../lean/README.md#cxcii--walker-amplitudes) lists the separate integer checks. The analytic proofs are on paper.
