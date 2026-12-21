# CXCV — Which sieve probability roots enter the lattice first?

[Previous chapter](probability-root.md) · [Paper draft](../paper/root-tower/root-tower.pdf) · [Proof guide](../paper/root-tower/README.md) · [Example module](../src/lattice_filtration_equations/root_tower.py) · [Tests](../tests/test_root_tower.py)

At graph size 24, start recording changes in the sieve. Stop just before
48. Read each arrival at the current size, half that size and a quarter
of that size. The quarter-size signal enters the canonical filtration
first. The half-size signal follows. The original signal and the
fractional-part jump then enter together.

That order can change. If only one recorded event reaches the last
class, a multiple of that class alone can enter first. To see which
outcome occurs we need both the event counts and the integer combinations
that the measurements allow.

```bash
python -m lattice_filtration_equations.root_tower
```

## 1. Read the same row at three sizes

Take an odd arrival $n\ge3$. At size $N\ge n$ keep the hub origin 1
and the larger multiples of $n$. In the first prime-sieve step the hub
and odd multiples survive. The even multiples are deleted. Other proper
divisors are excluded. Write $R,D$ for the two counts and $L_N$ for
the degree sum of the original undirected divisibility graph.

Two independent stationary walkers each take one step. Every oriented
edge has probability $1/L_N$. The unconditional probabilities that both
arrive at this row on eligible retained or deleted edges are
$q_{RR}=(R/L_N)^2$ and $q_{DD}=(D/L_N)^2$. The difference of their
square roots in edge units is

```math
b(N/n)=L_N(\sqrt{q_{RR}}-\sqrt{q_{DD}})
=R-D=\lfloor N/n\rfloor\bmod 2.
```

Read zero before the row exists. [CXCIV](probability-root.md) recovers
this bit from the entry stages of two marked axes. Here we use the same
reader at sizes $\lfloor N/2^j\rfloor$. For a concrete change take
arrival 3 as the graph grows from 35 to 36.

```pycon
>>> from lattice_filtration_equations.probability_root import root_filter, ranks
>>> def readings(N):
...     return tuple(root_filter(N >> j, [3]).bit(3) for j in range(3))
>>> readings(35), readings(36)
((1, 1, 0), (0, 0, 1))

```

The three jumps are $(-1,-1,1)$. The cofactor $36/3=12$ is divisible
by four but not by eight. Its two trailing zero bits tell us which
lower bits were reset when 11 became 12.

## 2. Count events before taking inner products

Use every pair $(n,k)$ with $n$ odd, $n\ge3$, $nT\ge X$ and
$X\lt kn\lt2X$. The endpoints are excluded. Changes at the same
size in two rows have separate coordinates. Write $J_j$ for the jump
of $b(x/(2^j n))$ and $F$ for the jump of the fractional part of $x/n$.
The latter is measured from the left limit, so it always equals $-1$.
We omit the drift between events.

Group the events by $i=\min(v_2(k),d)$, where $v_2(k)$ counts the
factors of two in $k$. With $X=24$, $T=8$ and depth $d=3$ we get

| Class | Example cofactor | Events | $J_0$ | $J_1$ | $J_2$ | $F$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Odd | 1 | 25 | 1 | 0 | 0 | −1 |
| Twice odd | 2 | 10 | −1 | 1 | 0 | −1 |
| Four times odd | 4 | 4 | −1 | −1 | 1 | −1 |
| Multiple of eight | 8 | 1 | −1 | −1 | −1 | −1 |

```pycon
>>> from fractions import Fraction
>>> from lattice_filtration_equations.root_tower import root_tower
>>> t = root_tower(24, 8, 3)
>>> t.weights
(25, 10, 4, 1)
>>> t.inclusion.is_isometric_embedding, t.inclusion.is_isometric_isomorphism
(True, False)
>>> t.inclusion.source.det_squared / t.inclusion.target.det_squared
Fraction(64, 1)

```

The class indicators generate the saturation. A class-value vector $z$
has squared norm $25z_0^2+10z_1^2+4z_2^2+z_3^2$. The four measured
columns generate exactly those integer vectors satisfying

```math
4z_0+2z_1+z_2+z_3\equiv0\pmod 8.
```

For instance the final indicator costs only 1 in the saturation.
In the measured lattice a pure final indicator must be multiplied
by eight, so its least nonzero squared length is 64. The contrast
$J_2=(0,0,1,-1)$ costs just 5.

**Why a single congruence?** The last two values $a,b$ have even sum.
Replace them by $z=(a+b)/2$ and divide the congruence by two. This
gives the preceding depth. To undo the step, duplicate $z$ and add
$(a-z)(1,-1)$ on the final two coordinates. Starting with an arbitrary
integer constant proves sufficiency as well as necessity. At depth $d$
the quotient is cyclic of order $2^d$ whenever every class occurs.

## 3. What remains after the first direction?

The canonical filtration orders semistable quotient lattices by
increasing covolume per dimension, using the geometric mean. A quotient
uses orthogonal projection. It is tempting to replace the last
weights 4 and 1 by their sum. That would give the norm of the
unchanged lift, before projection.

Instead hold $(a+b)/2=z$ fixed and minimize $4a^2+b^2$ over real
lifts. At $z=1$ the minimum occurs at $(2/5,8/5)$ and equals $16/5$.
The coordinate $z$ is still an integer on the quotient. Only the
orthogonal representative is allowed to be real.

```math
r_d=w_d,\qquad
r_j=\frac{4w_jr_{j+1}}{w_j+r_{j+1}}\quad(1\le j\lt d).
```

Here $w_j$ counts events in class $j$. For our data, $J_1$ now
costs $10+16/5=66/5$. After it enters, the last two weights
are 25 and $320/33$. Allowed pairs have the same parity.

```pycon
>>> t.effective
(Fraction(320, 33), Fraction(16, 5), Fraction(1, 1))
>>> t.ratio, ranks(t.stages), ranks(t.saturated_stages)
(Fraction(165, 64), (0, 1, 2, 4), (0, 1, 2, 3, 4))
>>> [s.quotient_det_squared for s in t.stages[1:]]
[Fraction(5, 1), Fraction(66, 5), Fraction(32000, 33)]

```

The last number is a squared **area**. Taking its square root puts it
on the same scale as the preceding squared lengths. Multiplying the
three numbers gives $64000=8^2\cdot25\cdot10\cdot4\cdot1$.

## 4. A rule for every depth

The following rule assumes that every class occurs. The module rejects
an empty final class. In that case the surviving jump columns already
span the saturated class lattice, as the paper explains.

Start at $p=d$. Put $u=w_{p-1}$, $v=r_p$, $H=4^p v$ and $D=u+v$.
The last two coordinates with zero prefix satisfy
$a+b\equiv0\pmod{2^p}$. Their least nonzero squared length is
$\min(D,H)$ and their squared area is $uH$.

1. If $D^2\lt uH$, take $J_{p-1}$, project as above and repeat at $p-1$.
2. If $H\lt u$, take the pure tail, then the remaining coordinate lines from right to left.
3. Otherwise take the whole pair, then the earlier coordinate lines from right to left.

Merge equal slopes. Why do the other coordinates wait? In every window,
$w_i$ is at least the sum of all later weights. At scale $y=X/2^i$,
any eligible odd row $n\lt y$ can have at most one excess even
cofactor. Match it to $n+2\lfloor y/2\rfloor$, an eligible odd row
strictly between $y$ and $2y$ with just one odd cofactor. This injection
is the counting step behind the [full proof](../paper/root-tower/root-tower.pdf).

**When does the original pair survive?** Exactly when $w_0/r_1\le4$.
The paper proves this for all full-rank windows with $T\ge2^d$.
Smaller cutoffs can give a different answer even when no class is empty.

```pycon
>>> for X, m in ((23, 11), (63, 31), (71, 35)):
...     t = root_tower(X, Fraction(X, m), 2)
...     print(t.weights, t.stop, t.exit_kind, ranks(t.stages))
(14, 5, 1) 1 axis (0, 1, 2, 3)
(37, 15, 1) 2 pair (0, 2, 3)
(42, 17, 1) 2 axis (0, 1, 2, 3)

```

The first and last rank sequences coincide. The first direction in
the first example is $J_1$. In the last example it is
$-F-J_0-2J_1=(0,0,4)$ in class coordinates. Its squared length is 16,
below the contrast cost of 18. Ranks alone hide this change.

## 5. How close to the last class can we go?

Put $M=2^{d-1}$. A cofactor divisible by $2^d$ can occur only
when $T\gt M$. Let $d$ increase with $T=M+c\log M$ for fixed $c\gt0$,
and suppose $X\log M/M^2$ tends to infinity. The original pair
survives eventually for $c\gt1/6$ and fails eventually for $c\lt1/6$.
At equality the integer endpoints can decide the outcome. The
[paper](../paper/root-tower/root-tower.pdf) derives the constant and
exhibits both possibilities at equality.

The jump columns are classical normalized Ramanujan sums. The question
here is how their **integer span**, with multiplicities from the sieve,
changes with the window. No inference about zeta zeros is needed.

[Lean](../lean/LatticeFiltration/Sieve/RootTower.lean) checks the
recursive congruence, the local pair test and the metric identity.
The global filtration and limiting arguments are written proofs.
Run the finite part of the window estimate separately with
`python -I -S -B verify_root_tower.py`. See the [verification record](../paper/root-tower/README.md).
