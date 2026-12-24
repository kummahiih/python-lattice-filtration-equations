# DSP I — When does a digital filter produce a lattice?

[Parallel research direction](examples/sampled-systems.md) · [Python](../src/lattice_filtration_equations/sampled_filter.py) · [Independent tests](../tests/test_sampled_filter.py) · [Lean scope](../lean/README.md#dsp-i--sampled-filters) · [Sources](../neighbors.md#sampled-systems-and-digital-filters)

A capacitor starts discharged. Hold the input at 2 for one sampling
interval, then at 0 for another. Choose the interval so that the voltage
moves halfway to its target each time. The readings are 1 and 1/2.
Changing just the second input to −1 gives 1 and 0.

```pycon
>>> from lattice_filtration_equations.sampled_filter import OnePole, record_indices
>>> half = OnePole(1, 2)
>>> half.outputs((2, 0)), half.outputs((2, -1))
((Fraction(1, 1), Fraction(1, 2)), (Fraction(1, 1), Fraction(0, 1)))

```

**Can the last reading alone tell us whether every reading was an
integer?** Yes for a fixed rational pole in this model. A change of
sampling interval can make the answer no. We will also see why the
canonical filtration depends on which lattice we measure.

## 1. From the time grid to an actual filter

The two-sided sampling times form the lattice $h\mathbb Z$ for $h\gt0$.
A time offset gives a translate. A finite record uses a window of that
grid. Taking every $m$-th sample restricts the clock to the sublattice
$mh\mathbb Z$ of index $m$ for a positive integer $m$. Timing alone says
nothing about which amplitudes are possible.

For an RC low-pass circuit, write $\tau=RC$ and let $y_j=y(jh)$.
Hold $x(t)=x_j$ on the interval from $(j-1)h$ to $jh$. Integrating
the differential equation over one interval gives

```math
\tau y'(t)+y(t)=x(t),\qquad
y_j=a y_{j-1}+(1-a)x_j,\qquad a=e^{-h/\tau}.
```

Indeed $y(t)-x_j$ decays exponentially on that interval. This is
[exact zero-order hold](https://www-vlsi.stanford.edu/people/alum/pdf/2106_Herbst_FPGAEmulationOfAnalogCircuits.pdf#page=24)
for the stated input. With arbitrary intersample variation the drive is
an exponentially weighted integral. The sample values alone cannot
supply it. For example, backward Euler gives the different pole
$\tau/(\tau+h)$. At $h=\tau\log 2$ the exact pole is $1/2$.

**A one-stage IIR lattice realization.** In the
[Arm synthesis convention](https://arm-software.github.io/CMSIS-DSP/main/group__IIR__Lattice.html),
take reflection coefficient $k=-a$, drive $u=(1-a)x_j$ and delayed
state $y=y_{j-1}$. The forward output $v$ also becomes the state
stored for the next step. The other output is $g$.

```math
v=u-ky=u+ay,\qquad g=y+kv=y-av.
```

Select $v$ with ladder weights $v_0=1$, $v_1=0$. With zero initial
state, the transfer function from each input to its **end-of-interval**
reading is $(1-a)/(1-az^{-1})$. Reporting the reading at the start
adds one delay. A direct recurrence implements the same input-output
law. The word *lattice* in the DSP realization describes the signal
paths. To get a Euclidean lattice we now specify integer inputs and
a metric.

## 2. The lattice of complete records

Use $N\ge1$ consecutive intervals, $y_0=0$ and all integer words
$x\in\mathbb Z^N$ in fixed amplitude units. Keep the state exact.
Let $S$ insert a zero at the front and drop the last entry. Stacking
the recurrence gives

```math
y=T x,\qquad T=(1-a)(I-aS)^{-1}
=(1-a)\sum_{j=0}^{N-1}a^j S^j.
```

Since $S^N=0$, the finite sum is exact even though the filter has
an infinite impulse response. The columns of $T$ are independent
shifted impulse responses. All output histories form the lattice
$T\mathbb Z^N$ of covolume $(1-a)^N$ in the ordinary sample metric.
This holds for every real $0\lt a\lt1$. A bounded input alphabet
gives only a finite subset. Rounding the state at each step can
destroy additivity.

**Projection can lose discreteness.** With two samples, the last
reading alone ranges over $(1-a)(a\mathbb Z+\mathbb Z)$. For irrational
$a$, two of the fractional parts of $0,a,\ldots,ma$ fall in the same
one of $m$ equal bins. Their difference gives a nonzero group element
of arbitrarily small magnitude. Integer multiples then approximate
any real number. A full record can form a lattice while one scalar
reading ranges densely.

## 3. Which integer words give integer readings?

Choose $a=p/q$ in lowest terms with $0\lt p\lt q$. Such a pole comes
from $h=\tau\log(q/p)$. Put $c=q-p$ and $H=qI-pS$, so $T=cH^{-1}$.
Let $K_N$ be the words giving an integral **last** reading.

**Endpoint criterion.** The following conditions are equivalent.

1. The last reading is integral.
2. Every reading is integral.
3. There is an integer word $w$ with $x=Hw$. In that case $y=cw$.

To prove this, define $F_0=0$ and clear the denominators at each step.

```math
F_j=pF_{j-1}+q^{j-1}x_j,\qquad
y_j=\frac{cF_j}{q^j},\qquad
F_N=\sum_{i=1}^{N}p^{N-i}q^{i-1}x_i.
```

Since $c$ is coprime to $q$, an integral endpoint means $q^N\mid F_N$.
Working backwards, $q^j\mid F_j$ implies $q^{j-1}\mid pF_{j-1}$.
Cancel $p$ and repeat. Thus $w_j=F_j/q^j$ is integral throughout and
$x_j=qw_j-pw_{j-1}$ with $w_0=0$. Conversely substitution gives $y=cw$.
In particular $T\mathbb Z^N\cap\mathbb Z^N=c\mathbb Z^N$.

**Index and quotient.** The map $x\mapsto F_N\bmod q^N$ is additive
and onto because the first coefficient $p^{N-1}$ is a unit modulo
$q^N$. Its kernel is $K_N$. Therefore

```math
K_N=H\mathbb Z^N,\qquad
\mathbb Z^N/K_N\simeq\mathbb Z/q^N\mathbb Z,\qquad
\det(H^{\mathsf T}H)=q^{2N}.
```

A single reading can distinguish $q^N$ cosets by its fractional part.
This is one cyclic group, even for composite $q$. A constructive
check uses all words of length $N$ with digits from 0 to $q-1$. Two words
in the same class must agree at the first digit by reduction modulo
$q$. Subtract that term, divide by $q$ and repeat.

```pycon
>>> half.input_basis(2)  # Each returned row is a column of H.
((2, -1), (0, 2))
>>> half.output_basis(2)
((Fraction(1, 2), Fraction(1, 4)), (Fraction(0, 1), Fraction(1, 2)))
>>> [(xs, half.residue(xs), half.coordinates(xs)) for xs in ((2, 0), (2, -1))]
[((2, 0), 2, None), ((2, -1), 0, (1, 0))]
>>> half.residue((0,)), half.residue((2,)), half.residue((0, 0)), half.residue((2, 0))
(0, 0, 0, 2)
>>> OnePole(2, 5).outputs((5, -2))
(Fraction(3, 1), Fraction(0, 1))

```

Compare $(0,0)$ and $(2,0)$. Both first residues are zero. The same
next input gives different residues because retaining only
$F_j\bmod q^j$ discards a carry. Keep the full numerator until the
last reduction.

**Duality by time reversal.** Let $J$ reverse a record. Since
$JHJ=H^{\mathsf T}$ and $K_N^{\ast}=H^{-\mathsf T}\mathbb Z^N$, we obtain
$T\mathbb Z^N=cJ K_N^{\ast}$. Reversing time here is an identity of
finite lattices, with no assertion about reversing a physical circuit.

## 4. Why these records have no intermediate canonical stage

Imposing integrality on the first $j$ readings gives a descending
chain inside $\mathbb Z^N$ with index $q$ at each step. For each admissible
prefix, exactly one residue of the next input modulo $q$ works.
Every subgroup in this chain has rank $N$. The proper ones are
unsaturated. The [canonical filtration](introduction.md) uses saturated
stages of increasing rank.

There is a stronger statement in the ordinary Euclidean metric.
**Both $K_N$ and the output lattice have just one canonical jump.**
The following proof works for any lower triangular real basis matrix
$B$ with positive constant diagonal $d$.

Take a basis of a subgroup of $B\mathbb Z^N$ of rank $r$. Use integer
unimodular column operations on its coefficient vectors to obtain
increasing first nonzero positions. This is ordinary integer echelon
reduction by the Euclidean algorithm. Multiplication by $B$ keeps
each leading position and multiplies its leading entry by $d$.
The minor on those rows has magnitude at least $d^r$.
Cauchy–Binet bounds the subgroup covolume below by that minor.
The last $r$ columns attain $d^r$. Thus every minimum has the same
slope $\log d$. Apply this with $B=H$ and $B=T$.

In both cases the minimizing subgroup at each rank is even **unique**.
Equality forces unit coefficient pivots and all other minors zero.
Every nonpivot row is zero, since replacing one pivot row at a time
tests all its coordinates in the pivot row basis. If a pivot before
the last row lacked a pivot successor, the next entry in that column
would be $d$ times an integer plus or minus $da$, which cannot vanish.
The pivots therefore form a tail and unit pivots generate its entire
lattice. These unique minimizers still give no strict slope gap.

## 5. A different lattice where a canonical line appears

Measure the incoming port pair $(u,y)$ from Section 1. Here we put
the **scaled drive** $u$ on the integer grid, independently of $y$.
This differs from putting the physical inputs $x_j$ on that grid.
Order the reflected pair as $(g,v)$. Substitution gives an involution
$R$ and an energy identity.

```math
R=\begin{pmatrix}-a&1-a^2\cr 1&a\end{pmatrix},\qquad
R^2=I,\qquad g^2+(1-a^2)v^2=u^2+(1-a^2)y^2.
```

Use the positive metric $\mathrm{diag}(1,1-a^2)$. In this metric
$R$ is a reflection. For $a=1/2$, the integer pair $(0,1)$ goes
to $(3/4,1/2)$, so the whole integer grid is not preserved.

Which integer pairs have integer reflections? Since $v=u+py/q$
and $g=y-pv/q$, integrality requires $q\mid y$ and $q\mid v$.
Writing $v=qr$, $y=qs$ gives $(u,y)=rU+sV$ with

```math
U=(q,0),\qquad V=(-p,q),\qquad
R(U)=V,\qquad R(V)=U.
```

This also proves sufficiency. It is the largest invariant sublattice
of the integer port grid. Its index is $q^2$. The weighted Gram is

```math
G=\begin{pmatrix}q^2&-pq\cr -pq&q^2\end{pmatrix},\qquad
\det G=q^2(q^2-p^2).
```

The squared norm of $rU+sV$ is
$q(q-p)(r^2+s^2)+pq(r-s)^2$. When $r\ne s$, this is at least $q^2$,
attained by $U$. On the diagonal, the nonzero minimum is $2q(q-p)$
at $\pm(U+V)$. Only the diagonal can beat the rank-two slope bound.
Indeed the determinant gap factors as

```math
\det G-\big(2q(q-p)\big)^2=q^2(q-p)(5p-3q).
```

**The reflection's fixed line is an intermediate canonical stage
exactly when $a\gt3/5$**, equivalently $h\lt\tau\log(5/3)$ for the
rational poles under consideration. At equality the two slopes merge.
The fixed line is already the unique shortest direction for
$a\gt1/2$. At $1/2$ it ties the lines of $U$ and $V$. The shortest
direction and the canonical line have different thresholds.

```pycon
>>> from lattice_filtration_equations import canonical_filtration, filtration_equations
>>> for pole in (half, OnePole(3, 5), OnePole(2, 3)):
...     stages = canonical_filtration(pole.port_gram())
...     print(pole.pole, [s.rank for s in stages], filtration_equations(stages).chain)
1/2 [0, 2] C(L0) * C(L1)
3/5 [0, 2] C(L0) * C(L1)
2/3 [0, 1, 2] C(L0) * C(L1) * C(L2)
>>> stages[1].basis  # Coefficients in (U,V)
((1, 1),)
>>> pole.reflect(*pole.port_basis()[0])
(Fraction(-2, 1), Fraction(3, 1))

```

The equations encode stage inclusions. The metric calculation above
establishes the isometry. The causal delay has a separate role.

## 6. Changing the clock can hide a fractional reading

Switch from pole $1/2$ to $2/3$ by changing the holding interval.
From state zero, inputs $(1,-1)$ produce $(1/2,0)$. The final
reading no longer certifies the earlier one.

```pycon
>>> two_thirds = OnePole(2, 3)
>>> y = half.outputs((1,))[0]
>>> y, two_thirds.ports(-1, y)[0]
(Fraction(1, 2), Fraction(0, 1))
>>> record_indices((half, two_thirds)), record_indices((two_thirds, half))
((3, 6), (6, 6))

```

The pairs give the endpoint and whole-record indices. Here is a
general rule. Start both indices at one. If the current endpoint
index is $D$ and the trace index is $E$, a new reduced pole $p/q$ gives

```math
D'=\frac{qD}{\gcd(p,D)},\qquad E'=qE.
```

The reachable endpoints form a rational subgroup $(b/D)\mathbb Z$
with $\gcd(b,D)=1$, initially $b=0$, $D=1$. The order of its image
modulo one is $D$, hence the index of the integral-endpoint kernel.
The next group is generated by $pb/(qD)$ and $(q-p)/q$. Its reduced
denominator is $qD$ divided by $\gcd(qD,pb,(q-p)D)=\gcd(p,D)$.
For the trace, after each integral history exactly one of the $q$
next input residues preserves integrality. This proves both formulas.

Consequently the endpoint detects the entire trace exactly when no
step cancels a previous denominator factor. Order can matter even for
two successive holds of the same RC circuit.

## Evidence and limits

- The differential equation, zero-order hold and DSP realization are
  standard. See the [source comparison](../neighbors.md#sampled-systems-and-digital-filters).
- [Lean](../lean/LatticeFiltration/SampledFilter.lean) checks the fixed-pole
  endpoint criterion, port energy, integral reflection and gap identity
  in integer coordinates. The analytic integration, index and duality
  arguments, triangular minimizers, shortest-vector comparison and
  changing-clock law above are written proofs.
- [Python](../src/lattice_filtration_equations/sampled_filter.py) uses
  exact fractions. The [tests](../tests/test_sampled_filter.py) compare
  independent finite constructions. They cover neither floating-point
  implementations nor hardware saturation or fixed-point rounding.
- [Next experiments](examples/sampled-systems.md#next-experiments)
  concern multiple state variables, multirate sampling and rounding.
  No priority claim or general equivalence of DSP and Euclidean
  lattices is intended.
