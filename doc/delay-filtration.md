# DSP II · From a lattice back to a filter equation

[Chapter](filter-equations.md) · [Index](examples/sampled-systems.md) · [Solver](../src/lattice_filtration_equations/delay_filtration.py) · [Independent tests](../tests/test_delay_filtration.py) · [Lean scope](../lean/README.md#dsp-ii--filter-equations)

Fix $N\ge1$. Can we design an equation that accepts **exactly** a
prescribed full-rank subgroup $K$ of integer input words? An input is
accepted when every observed channel is integral at every tick.
Internal signals may be fractional. Allow zero-start, causal,
time-invariant linear gates with rational gains and unit delays.
There is one input, with no bound on its integer amplitude.

**Answer.** Precisely the groups closed under delay can occur. They
have an especially simple canonical filtration. One can also find the
minimum number of scalar output channels. Even the complete list of
minimum covolumes together with the abstract input quotient can miss
this number.

## 1. Why the clock orders the filtration

Put $`D(x_1,\ldots,x_N)=(0,x_1,\ldots,x_{N-1})`$. Suppose first that
$L$ is any full lattice in real sample space with $DL\subseteq L$.
Use ordinary Euclidean sample energy. Let $`L_j`$ consist of lattice
points with the first $j-1$ coordinates zero. Its real span is the
entire corresponding tail, because it contains $`D^{j-1}L`$. Each
$`L_j`$ is saturated. The image of coordinate $j$ on $`L_j`$ is free
of rank one by the kernel $`L_{j+1}`$, so it has a positive generator
$`d_j`$. Choosing lifts of these generators gives a lower triangular
basis, by successive subtraction.

Delaying a witness for $`d_j`$ proves

```math
d_j\mathbb Z\subseteq d_{j+1}\mathbb Z,\qquad
d_j/d_{j+1}\in\mathbb Z_{\ge1}.
```

**Tail theorem.** The minimum covolume at rank $r$ is
$`d_{N-r+1}\cdots d_N`$. At a strict gap
$`d_{N-r}\gt d_{N-r+1}`$ the unique minimizer is $`L_{N-r+1}`$.
The canonical filtration takes tails, starting from zero, adding
one entire equal-length block at a time from the end.

**Proof.** Within a subgroup of rank $r$, take successively the first
nonzero coordinate and the kernel of that coordinate. Each image is
a subgroup of the corresponding cyclic pivot group. Choose positive
generator lifts. The minor on the increasing pivot rows has magnitude
at least the product of those $r$ pivots, hence at least the last
$r$ pivots' product. Cauchy–Binet bounds covolume below by that minor.
The tail attains the bound. At a strict gap equality requires precisely
the last $r$ rows as pivots. The subgroup lies in that tail with index
one. The slopes of the lower polygon are therefore the logarithms
of the reversed pivots. Equivalently, orthogonal projection away from
a tail leaves an equal-diagonal triangular block at each step. The
same minor argument makes that block semistable. This is the ordered
quotient criterion of [Grayson, Corollary 1.29](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=14).
Within a tie, uniqueness of minimizers need not hold.

The solver takes **integer column bases** $B$. It checks that
$`M=B^{-1}DB`$ is integral, changes to lower triangular form by reversing
the row order before column Hermite reduction and reversing both
orders afterwards, and checks the unimodular basis change. Returned
`Stage` vectors are coefficients in the supplied basis. This applies
in arbitrary positive rank within available resources. A Gram matrix
alone does not specify the clock. Divisible diagonal entries alone
do not certify delay closure.

```pycon
>>> from lattice_filtration_equations.delay_filtration import DelayLattice
>>> from lattice_filtration_equations import filtration_equations
>>> L = DelayLattice(((4, 0), (1, 2)))
>>> L.pivots, [(s.rank, s.det_squared) for s in L.stages]
((4, 2), [(0, 1), (1, 4), (2, 64)])
>>> print(filtration_equations(L.stages).chain)
C(L0) * C(L1) * C(L2)

```

**Limits and a generalization.** For a single nilpotent Jordan block
$T$ with $TL\subseteq L$ and operator norm at most one, use the tails
$`\mathrm{im}(T^{j-1})`$ in place of coordinate tails. On consecutive
rank-one projected quotients, $T$ induces a nonzero contraction. Thus
each projected generator length is at least a positive integer multiple
of the next. The same ordered quotient criterion works. Without the
norm bound take $`Te_1=2e_2`$, $`Te_2=0`$ on
$`\mathbb Z e_1+2\mathbb Z e_2`$. The canonical line is the first
axis, while the image is the second. Orthogonal sample coordinates
matter.

## 2. Why a filter exists

Write $F$ for the map of the decorated equation on words. A shift
on the output delays each channel separately. The synchronous laws
give $FD=DF$ by induction from the zero registers, hence

```math
K(F)=\lbrace x\in\mathbb Z^N:Fx\text{ is integral}\rbrace ,
\qquad D K(F)\subseteq K(F).
```

Clearing denominators gives finite index. Conversely let
$`K=B\mathbb Z^N`$ be delay stable. Each row $w$ of $`B^{-1}`$ gives
a scalar FIR equation with taps $`w_N,\ldots,w_1`$. Its last reading
is $wx$ and its reading $j$ ticks earlier is $`wD^jx`$. For $x\in K$
all these tests pass by stability. Conversely the final tests suffice
by the basis condition. This already constructs a bank of $N$ channels.
[FilterSynthesis.lean](../lean/LatticeFiltration/FilterSynthesis.lean)
isolates the two implications for iterated tests.

The single-input, all-ticks qualification is important. A final-only
test need not give a delay-stable lattice. Testing the last sample of
the gain $1/2$ at length two gives $`\mathbb Z\times2\mathbb Z`$.
Timing changes the inverse problem.

## 3. How many outputs are necessary?

Write the finite character group additively, with values modulo one.

```math
W=K^\ast/\mathbb Z^N
=B^{-\mathsf T}\mathbb Z^N/\mathbb Z^N,\qquad J=D^{\mathsf T}.
```

Delay stability gives $JW\subseteq W$. Pair by $`w^{\mathsf T}x`$
modulo one. This pairing with $`\mathbb Z^N/K`$ is perfect. Indeed,
testing all columns of $`B^{-\mathsf T}`$ detects membership in $K$,
and testing the standard inputs detects an integral character. Both
finite groups have order $\lvert\det B\rvert$. Any proposed family
of tests with kernel $K$ must generate $W$. Otherwise its span has
smaller order, and evaluation into the dual of that span cannot
inject the input quotient. Here a finite abelian group and its dual
have equal order by cyclic decomposition.

A channel contributes a terminal character $w$ and its iterates
$`J^j w`$. This applies to every commuting linear map, since moving
a shift through the map recovers every earlier row from the last.
Thus one needs at least as many channels as generators of $W/JW$.
Lift any such generators and let $G$ be the subgroup generated by
the lifts and all their shifts. Then $W=G+JW$ and $JG\subseteq G$.
Substitute repeatedly to get $`W=G+J^NW=G`$. This is the nilpotent
case of [Nakayama's lemma](https://stacks.math.columbia.edu/tag/00DV).
The local `lift_generators` proof needs only closure and the displayed
lifting premise. It follows that **the minimum is exactly the number
of nonunit Smith factors** of the following presentation.

```math
W/JW\simeq
\mathbb Z^N/(B^{\mathsf T}\mathbb Z^N+M^{\mathsf T}\mathbb Z^N),
\qquad M=B^{-1}DB .
```

Indeed $`z\mapsto B^{-\mathsf T}z`$ modulo one has kernel
$`B^{\mathsf T}\mathbb Z^N`$ and intertwines $`M^{\mathsf T}`$ with $J$.
The nontrivial cyclic summands suffice. A prime dividing the smallest
nonunit factor divides every subsequent factor, giving the matching
dimension bound modulo that prime. If $`U[B^{\mathsf T}\ M^{\mathsf T}]V`$
is Smith form, use the corresponding columns of $`B^{-\mathsf T}U^{-1}`$,
reversed and reduced modulo one. `synthesize()` makes the actual
[category term](../src/lattice_filtration_equations/filter_equations.py)
with a shared delay line and distinct gain vertices. Zero channels
means no constraints and returns `None`. Reducing taps modulo one
preserves the integrality test and can change the numerical output.

## 4. A counterexample with matching rank minima and quotient

```math
B_c=\begin{pmatrix}4&0&0\cr 0&2&0\cr 1&c&2\end{pmatrix},
\qquad M_c=\begin{pmatrix}0&0&0\cr 2&0&0\cr -c&1&0\end{pmatrix},
\qquad c\in\lbrace0,1\rbrace .
```

In both cases the chronological pivots are $(4,2,2)$, the nonzero
rank minima are $2,4,16$ and the input quotient has factors $(2,8)$.
Yet modulo two the presentation columns span $(1,c,0)$ and
$(c,1,0)$. Their rank drops from two to one. The quotient is a
2-group, so this alone gives the two different minima.

```pycon
>>> def example(c):
...     return DelayLattice(((4, 0, 0), (0, 2, 0), (1, c, 2)))
>>> for c in (0, 1):
...     L = example(c)
...     print(L.pivots, L.invariant_factors, len(L.minimal_taps()))
...     bank = L.synthesize()
...     domain = bank.observe(3).integral_source()
...     print(domain.index, domain.verify())
(4, 2, 2) (2, 8) 1
16 True
(4, 2, 2) (2, 8) 2
16 True

```

The tests enumerate the character group, its shifted span and every
input modulo eight. They also compare a skew rank-five flag in two
charts. This is an optimum in output count. It makes no claim about
minimum gain count, precision, memory or printed expression length.

The quotient-ring view identifies delay with multiplication by the
indeterminate in $`\mathbb Z[t]/(t^N)`$. These subgroups are exactly
its finite-index ideals, as in [Rossmann, Corollary 4.3](https://torossmann.github.io/files/cyclic.pdf#page=12).
The distinction between an abstract abelian group and its shift action
is essential here. The proofs specialize established algebra and
filtration criteria to the stated observation problem. Priority is
unassessed.

## 5. Even an isometry can change the minimum

For $\varepsilon=\pm1$ consider a second example.

```math
B_\varepsilon=\begin{pmatrix}8&0&0\cr2&4&0\cr0&\varepsilon&4\end{pmatrix},
\qquad M_\varepsilon=\begin{pmatrix}0&0&0\cr2&0&0\cr(1-\varepsilon)/2&1&0\end{pmatrix}.
```

Changing the sign of the final sample interchanges the lattices
up to negating the final basis vector. This isometry carries the
canonical plane to the canonical plane. It does **not** commute with
delay. Both quotients have Smith factors $(2,64)$, but modulo two the
presentation spans $`e_2`$ and $((1-\varepsilon)/2,1,0)$. Again it
suffices to count dimensions modulo two.

```pycon
>>> for sign in (1, -1):
...     L = DelayLattice(((8, 0, 0), (2, 4, 0), (0, sign, 4)))
...     print(L.pivots, L.invariant_factors, len(L.minimal_taps()))
(8, 4, 4) (2, 64) 2
(8, 4, 4) (2, 64) 1

```

**Why three coordinates?** In rank two the lower triangular chart
is $`B=\begin{pmatrix}qe&0\cr c&e\end{pmatrix}`$ for positive
integers $q,e$. Now $M$ has sole nonzero entry $q$ below the diagonal.
Two channels are necessary exactly when a prime divides every entry
of the presentation, equivalently $\gcd(q,\gcd(e,c))\gt1$. Otherwise
one suffices for any proper lattice. The pivot ratio determines $q$
and the first Smith factor (including units) is $\gcd(e,c)$. Hence
matching pivots and Smith data cannot separate the counts in rank
two. Rank one needs only the index. More intrinsically, any integer
ambient automorphism transporting the lattice and commuting with the
clock induces an isomorphism of the two character quotients. The sign
flip explains why the clock cannot simply be forgotten.
