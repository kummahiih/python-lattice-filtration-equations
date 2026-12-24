# DSP V · How many observed wires does the equation need?

[Inverse theorem](block-inverse.md) · [Typed equations](block-equations.md) · [Sampled systems](examples/sampled-systems.md) · [Implementation](../src/lattice_filtration_equations/block_characters.py) · [Tests](../tests/test_block_characters.py) · [Lean](../lean/LatticeFiltration/BlockCharacters.lean)

Suppose an observer only reports whether **every external reading**
was integral. Can we remove a wire without adding a delay? The two
outputs $x_k/2$ and $y_{k-1}/3$ both matter. Deleting either one
loses information. Yet their sum suffices, since a half and a third
cannot cancel modulo one unless each is integral.

There is a general answer. In the zero-start linear grammar with free
choice of integral output combinations, **any rational solution can be
reduced to minimum observation width without adding registers**. This
refutes H32 in that grammar. It does not preserve numerical readings.
The example uses typed gates in executable category terms. Upstream union alone cannot sum the two signals.

```pycon
>>> from sympy import Matrix, diag, eye, zeros
>>> from lattice_filtration_equations.block_equations import StateEquation, from_fraction
>>> from lattice_filtration_equations.block_characters import (
...     acceptance_lattice, block_convolution, block_width, terminal_bank,
...     postmix, fraction_index, stable_index)
>>> a = (diag(3, 0), diag(0, 2))
>>> eq = from_fraction(a, (6,)).minimal()
>>> U = postmix(eq.observation(2), 2)
>>> thin = StateEquation(eq.A, eq.B, U*eq.C, U*eq.D)
>>> eq.registers, thin.registers, U.shape
(1, 1, (1, 2))
>>> thin.run([(2, 1), (2, 0)]).outputs[1][0].is_Integer
False
>>> acceptance_lattice(eq.observation(4)) == acceptance_lattice(thin.observation(4))
True

```

One register is necessary here. Zero registers test each sample in
isolation, but the last $y$ is unrestricted and the others have to
be multiples of three. Whenever any finite solution exists, a uniform solution with
minimum register count exists by well ordering. Applying the theorem to it proves simultaneous attainability,
without finding that minimum for a general tower.

## 1. Characters in chronological order

Let $m\ge1$ and $K_N\subseteq\mathbb Z^{mN}$ have finite index. Use
columns, oldest block first. The clock $D$ inserts a zero **block**
at the front and discards the last one. Write $\pi$ for deletion of
the last block. Require the empty word at length zero.

**Compatibility (H26).** Prefix inclusion and exact leading-zero
pullback are necessary for zero-start convolution. They imply delay
stability because $Dx=(0,\pi x)$. Given exact pullback, stability
also implies prefix inclusion. Even stability and prefix together do
not force exact pullback. Take $K_N=2^N\mathbb Z^{mN}$. Conversely
the last-block-even rule has exact pullback but fails both other
tests. These examples apply for every positive $N$ as a family.
The two compatibility laws suffice for a formal rational-coefficient
bank if countably many channels are allowed. A finite bank requires
a width bound.

First fix one positive horizon, abbreviating $K_N=B\mathbb Z^{mN}$.
An integral full-rank basis $B$ gives the finite group of characters
and its adjoint shift

```math
W=B^{-\mathsf T}\mathbb Z^{mN}/\mathbb Z^{mN},
\qquad J=D^{\mathsf T},\qquad Q=W/JW .
```

The dot product modulo one pairs $W$ perfectly with
$X=\mathbb Z^{mN}/K_N$. The two kernels vanish by testing against
the basis of the opposite lattice, and both orders equal
$\lvert\det B\rvert$. Assume $M=B^{-1}DB$ integral. A scalar
channel contributes a terminal character $w$ and all $J^i w$.
Its taps are the successive **blocks** of $w$ in reverse order,
keeping port order within each block. This proves necessity of
stability and gives a construction when stability holds.

A bank cuts out exactly $K_N$ iff the terminal characters belong to
$W$ and generate $Q$ after projection. Indeed, the span of all shifts
must equal $W$ by perfect duality. Conversely if this span $G$ gives
$W=G+JW$, iterating gives $W=G+J^NW=G$. Equivalently, test the
terminal rows just on the preimage of $\ker(D:X\to X)$, the polar
of $JW$. They must separate that kernel. Operationally, move
backwards from $D^Nx=0$. Each successful terminal test on $D^ix$
then proves membership given membership of $D^{i+1}x$.

Thus the least width is $d(Q)$, the number of nonunit Smith factors of

```math
Q\simeq\mathbb Z^{mN}/
(B^{\mathsf T}\mathbb Z^{mN}+M^{\mathsf T}\mathbb Z^{mN}).
```

The map is $z\mapsto B^{-\mathsf T}z$ modulo one. A prime dividing
the first nonunit factor gives the matching lower bound by reduction
modulo that prime. Smith generators lifted by this map give the FIR
bank below. The empty family imposes no conditions.

Before Smith elimination the implementation takes a column Hermite
basis of the relation lattice. Its index divides the absolute
determinant of the input basis since the relations contain the
columns of the transpose. This supplies a valid determinant multiple
for modular Hermite reduction, even for an unreduced input basis.

The other direction of the computation uses ordinary lattice duality.
For a rational observation matrix $T$, the accepted column lattice
is dual to $\mathbb Z^{mN}+T^{\mathsf T}\mathbb Z^{sN}$.
Indeed pairing with the first summand forces integral inputs, and
pairing with the second forces integral readings. The implementation
clears a common denominator, takes a column Hermite basis and dualizes.

```pycon
>>> K = acceptance_lattice(eq.observation(2))
>>> taps = terminal_bank(K, 2)
>>> block_width(K, 2), taps[0].shape
(1, (1, 2))
>>> acceptance_lattice(block_convolution(taps, 2)) == K
True

```

## 2. Preserving an already chosen bank

Assume both compatibility laws. Restricting to leading-zero words
drops the first block of a terminal row. This surjects
$W_{N+1}\to W_N$. Indeed lift a basis of the first-block image
$\Lambda_{N+1}$ to accepted columns with top matrix $L$ and remaining
matrix $Y$. A short character $v$ extends by adjoining
$-v^{\mathsf T}YL^{-1}$ on the left of its row. The result vanishes
on these columns, and the leading-zero law covers the kernel. Prefix
inclusion gives padding on the right. Consequently

```math
J W_{N+1}=\mathrm{pad}(W_N),\qquad
|Q_{N+1}|=|W_{N+1}|/|W_N|=[\mathbb Z^m:\Lambda_{N+1}].
```

The last equality follows by projection to the first block and the
leading-zero kernel. Deletion commutes with the adjoint, inducing
surjections $Q_{N+1}\to Q_N$. Therefore the widths never decrease.

**Extension with fixed taps (H27).** Every fitting bank at $N$ extends
to $N+1$ without changing any existing coefficient, after padding
with zero channels to the new minimum if necessary. Here is the
finite abelian case of [Gaschütz's lifting lemma](https://www.dpmms.cam.ac.uk/~grw46/LectureNotes2021.pdf#page=34).
For a surjection of finite abelian groups $A\to B$, any generating
$k$-tuple of $B$ lifts to one of $A$ when $k\ge d(A)$. Work separately
on primary parts. Modulo $p$, choose a basis of the $k$-dimensional
coefficient space giving a basis of $B/pB$ followed by zeros. Lift
those basis images, then use the remaining slots to span the kernel
in $A/pA$. Undo the basis change. Any originally chosen lifts can
be corrected to these residues by actual kernel elements, since
the inverse image of $pB$ is $\ker(A\to B)+pA$. Generation modulo
$p$ suffices by iterating multiplication by $p$ on the finite primary
quotient. Reassemble the primary components.

Apply this to the two $Q$ groups. Representatives upstairs now restrict
to the prescribed characters up to $JW_N$. Correct by elements of
$JW_{N+1}$ using surjectivity on shifts. Finally add integral rows to
match the exact previously chosen rational coefficients. This last
step is about a formal bank, with no promise of a recurrence.

Starting with minimum width and padding as necessary gives one bank
of width $\sup_N d(Q_N)$, attaining each finite minimum on the active
rows. Even if unbounded, only finitely many channels are active at
each horizon. For example $K_N$ requiring divisibility of successive
blocks by $2^N,2^{N-1},\ldots,2$ gives $Q_N$ elementary abelian of
rank $mN$. For finite supremum the [DSP III](stream-equations.md)
finite-branching argument would suffice after reducing coefficients
modulo one. The lifting argument proves the stronger extension claim.

### 2.1. Compress by integral mixing

Suppose a finite bank already realizes the tower, and $\Lambda_N$
has reached its permanent value. This always occurs for a rational
bank, by §3. Choose minimum generators of $Q_N$ as integer combinations
of its terminal output classes. Use that same integer matrix $U$
at every tick. Restriction gives generators for every shorter record,
and the later surjections are isomorphisms by the order formula. Thus
the mixed terminal rows work at every horizon. This only uses a stable
first image and a finite bank. The impulse responses need not have
finite support or satisfy rational recurrences.

For the computation let $T$ be the chronological observation matrix
and $R$ its last block of rows. The prefix tests cut out the polar
lattice with basis $Z$ since they test $Dx$. The coefficient relations
for the original output classes are precisely the integer vectors $c$
such that $(RZ)^{\mathsf T}c$ is integral. Smith generators modulo
these relations give the rows of `postmix`. The standalone routine
checks the convolution shape. In fact the selected rows are part
of a unimodular matrix. If the relation basis is $C$ and
$V C W$ is Smith diagonal, use the transposes of the corresponding
columns of $V^{-1}$. Thus a **reversible integral change of output
coordinates followed by discarding channels** suffices. Intermediate
integer combinations require no state, using repeated additions
and signed gains. A separate stability certificate is
essential for a uniform conclusion. At length one in the opening
example the delayed output can still be discarded.

This optimization is specific to observation equivalence. It can
increase additions and printed term cost, alter the output type and
invalidate downstream numerical substitution. The same register
update still works. A zero-width observation means no constraints. An interface
requiring at least one output can instead use one zero gate.
No output cost lower bound for a prescribed numerical transfer follows.

## 3. Matrix fractions and the growth ratio

Let $S_N=\mathbb Z[t]/(t^N)$. A common scalar denominator gives
$H=A/b$, with integer polynomial entries, $b(0)\ne0$, $m$ inputs
and $s$ outputs. Set $R_N=S_N/(b)$ and write
$A_N:R_N^m\to R_N^s$. Testing a word $x$ means $Ax\in b S_N^s$,
since the triangular action of $b$ is invertible over the rationals.
Hence $X$ is naturally the image, with order

```math
[\mathbb Z^{mN}:K_N]=|\mathrm{im}(A_N)|
=\frac{|b(0)|^{mN}}{|\ker A_N|}
=\frac{|b(0)|^{sN}}{|\mathrm{coker}(A_N)|}.
```

The denominator in the last expression is the column index of the
integral truncated matrix for $[A\mid -bI_s]$. This is what
`fraction_index` computes. Pair each copy of $R_N$ by the
coefficient of $t^{N-1}$ in $uv/b$ modulo one. Testing monomials
detects every coefficient of $u/b$, so the pairing is perfect by
finite duality. The adjoint is $A_N^{\mathsf T}$ with its polynomial
entries acting by multiplication. Thus $|\ker A_N|$ is also the
cokernel order for the transpose. For $m=1$ this recovers the joint
ideal in DSP III. With several inputs that ideal of **entries**
loses even the growth rate. At $b=2$, $A=I_2$ and $A=\mathrm{diag}(1,0)$
both have unit entry ideal, giving indices $4^N$ and $2^N$.

### 3.1. A polynomial formula for the limiting ratio (H31)

More generally take $H=B^{-1}A$ with integer polynomial matrices and
$\det B(0)\ne0$ for the square $s$-row denominator. Let
$D=[A\mid -B]$ (local notation for this section), and let $\delta$ be the gcd **including content**
of all its $s$-rowed maximal minors over $\mathbb Z[t]$. They
generate the [zeroth Fitting ideal](https://stacks.math.columbia.edu/tag/07Z8)
of its cokernel. A gcd need not generate that ideal.

**Theorem.** Write $I_N=[\mathbb Z^{mN}:K_N]$, $I_0=1$. Then

```math
I_N=\frac{|\det B(0)|^N}{|S_N^s/D S_N^{m+s}|},\qquad
d=\lim_{N\to\infty}\frac{I_N}{I_{N-1}}
=\frac{|\det B(0)|}{|\delta(0)|}.
```

The ratio is eventually exact. Stop at its first occurrence, say
$N=h$. For all $N\ge h$ the index is $c d^N$ with $c=I_h/d^h$.
No minimality, full normal rank of $A$ or coprimality is assumed.

**Proof.** The first equality counts the image modulo $B S_N^s$ by
triangularity. First-block images descend and contain
$\det B(0)\mathbb Z^m$, because the matrix of inputs $(\det B)I_m$
produces the integral polynomial outputs $\mathrm{adj}(B)A$. They stabilize. By §2 the ratios are their
indices, so equality with the eventual index proves stabilization.

The determinant proof needs polynomial solution pairs.
Here is a short justification. Over $R=\mathbb Z[t]$ let
$Y=D R^{m+s}$. The ascending chain of submodules $(Y:t^n)$ stabilizes,
say at $a$, by Noetherianity. A word of length $N\gt a$ with its
integral output has polynomial lifts $z$ with $Dz=t^N u$.
Then $t^a u=Dw$ and $z-t^{N-a}w$ is a polynomial syzygy with the
same constant pair. Conversely every polynomial solution gives such
a word at every length.

Choose $m$ such columns $F=[P^{\mathsf T}\ V^{\mathsf T}]^{\mathsf T}$
with $P(0)$ a basis of the stable first image, so $AP=BV$.
The columns are independent over the fraction field. Put $M=\ker D$
over $R$. Reduction at zero identifies $M/tM$ with the stable first
image. Indeed the constant input determines the constant output
since $B(0)$ is nonsingular, and a pair vanishing at zero can be
divided by $t$ in $M$. Therefore $M=F R^m+tM$. For every prime $p$,
localize at $(p,t)$. This finitely generated module is spanned there by $F$
by [Nakayama](https://stacks.math.columbia.edu/tag/00DV).

In this local UFD the maximal minors of $F$ have gcd a unit.
Otherwise some prime element $q$ divides every minor. The columns
become dependent over the fraction field modulo $q$, so clearing
denominators gives $Fc=qz$ with some entry of $c$ outside $(q)$.
Then $Dz=0$, so $z=Fw$ locally, forcing $c=qw$ by independence.
This contradiction uses saturation of the solution pairs.

Finally over $\mathbb Q(t)$ write

```math
F=\begin{pmatrix}I_m\cr H\end{pmatrix}P,\qquad D=B[H\mid -I_s].
```

For any $m$-element row set $J$, expansion along the identity
entries on both sides leaves the very same minor of $H$, up to sign.
Consequently

```math
\det B\cdot\det F_{J,:}
=\pm\det P\cdot\det D_{:,J^c}.
```

Take gcds locally. Localization discards only prime factors becoming
units. Thus $\det B$ and $\det P\cdot\delta$ are associates there.
At zero each local unit evaluates to a $p$-local unit. Comparing
valuations for every $p$ gives the formula since
$|\det P(0)|=d$. Equivalently $\det B/\delta$ is, up to sign, the
least common polynomial denominator over the integers of **all**
minors of $H$, including the empty minor. Indeed those minors are
exactly the signed ratios of maximal minors of $D$ to $\det B$.

For a right fraction $H=AB^{-1}$ apply the left formula to
$H^{\mathsf T}$. Reversing the time blocks on both sides of the
ordinary transpose of the truncated matrix gives the truncation
of the transposed transfer. After clearing a common integer denominator
$q$, an integer matrix and its transpose have isomorphic images
modulo $q$ by Smith form. Their indices therefore agree. No
identification of the embedded input lattices follows. For these
two conventions use `matrix_fraction_index(a, b, n)` and
`matrix_fraction_index(a, b, n, right=True)` with sequences of
matrix coefficients in increasing lag.

```pycon
>>> [fraction_index(a, (6,), n) for n in range(1, 5)], stable_index(a, (6,))
([2, 12, 72, 432], 6)
>>> # Same transfer, with redundant factor 2-t.
>>> redundant = (2*a[0], 2*a[1]-a[0], -a[1])
>>> stable_index(redundant, (12, -6))
6

```

`stable_index` enumerates numerator minors for scalar denominators,
multiplying each minor of size $r$ by $b^{s-r}$. This may be expensive
for many ports. It avoids any guessed stopping window. For example
$t^k/2$ has growth ratio one through horizon $k$ and two thereafter.

### 3.2. Even the full Smith history can miss the width

Take the transfer and its transpose

```math
H=\frac14\begin{pmatrix}2&0\cr t&0\end{pmatrix},
\qquad H^{\mathsf T}=\frac14\begin{pmatrix}2&t\cr 0&0\end{pmatrix}.
```

Both have determinant zero and normal rank one. Their input quotients
are abstractly isomorphic at **every** horizon by the transpose
argument. For $H$ one tests even first-port inputs and multiples of
four except at the last tick. From horizon two the character quotient
has two independent elements of order two, the new half-test and
the delayed quarter-test modulo the padded half-test. The transpose
needs one output, and a unit second-port impulse at time zero fails
there at the second tick while passing for $H$.

```pycon
>>> h = (diag(2, 0), Matrix([[0, 0], [1, 0]]))
>>> pair = [acceptance_lattice(block_convolution(t, 2)/4)
...         for t in (h, tuple(c.T for c in h))]
>>> [(int(k.det()), block_width(k, 2)) for k in pair]
[(8, 2), (8, 1)]
>>> pair[0] == pair[1]
False

```

For a nonsingular constant pair, permuting the two diagonal entries
of $\mathrm{diag}(1/2,1)$ preserves determinant, Smith data and
width but switches the constrained port. Fixing the ordered interface
matters even in one tick.

## 4. A canonical direction mixing times (H33)

For identical positive definite block metrics and orthogonal time
slots the last-tick-first flag has projected lattices
$\Lambda_1,\Lambda_2,\ldots,\Lambda_N$ by the leading-zero law.
The slopes (log covolume per rank) are nondecreasing. If all these
lattices are semistable, merging equal slopes gives the canonical
filtration. Indeed, extensions of equal-slope semistable lattices
are semistable by intersecting a subgroup with the kernel and
projecting the rest, which can only decrease volume. Apply
[Grayson's criterion, Corollary 1.30](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=15).
For general time-dependent metrics the slopes have to be checked,
and cross-time terms can make orthogonal projection differ from coordinate
deletion. Even with ordinary energy, refining the individual blocks
can give slopes out of order.

Take two ticks, two input ports $(x,y)$ and three outputs

```math
\frac{x}{2},\qquad \frac{y}{4}+\frac{tx}{8},\qquad \frac{ty}{8}.
```

Use coordinates $(x_0,y_0,x_1,y_1)$ and standard columns $e_i$
numbered from one. The last-tick section has pivots $(2,4)$ and
the first projected block $(2,8)$. Even this **strict** increase
in block index fails to force the chronological plane. In fact
an ordered basis of the accepted words is

```math
2e_3,\quad 2e_1-e_4,\quad 4e_4,\quad 8e_2.
```

The tests say $x_0,x_1$ are even, $y_0$ is divisible by eight and
$y_1+x_0/2$ by four. Orthogonalizing gives strictly increasing
squared lengths $4,5,64/5,64$. Each quotient is a semistable line.
Hence the canonical plane meets the chronological plane in a line
and its mixed direction cannot be split into pure time directions.
Two ports and two ticks are minimal for such mixing by
[the scalar theorem](delay-filtration.md) and the absence of a time
cut at one tick.

```pycon
>>> from lattice_filtration_equations.general_flag_control import certify_general_flag
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.shifted_sections import adapted_smith
>>> def rows(M):
...     return tuple(tuple(map(int, row)) for row in M.tolist())
>>> E = eye(4)
>>> B = Matrix.hstack(2*E[:,2], 2*E[:,0]-E[:,3], 4*E[:,3], 8*E[:,1])
>>> flag = certify_general_flag(Lattice('K', rows(B.T*B)), rows(E), (0,1,2,3,4))
>>> [str(q.det_squared) for q in flag.quotients]
['4', '5', '64/5', '64']
>>> # Put the last tick first for the prefix convention of CCXVII.
>>> right = B[[2,3,0,1], [0,2,1,3]]
>>> split = adapted_smith(rows(E), rows(E), rows(right), 2, (0,2,4))
>>> split.grades, split.exponents, split.defects(1)
(((1, 2), (1, 3)), (0, 1, 3, 3), (0, 1))

```

The [pure sections](full-sections.md) sum to
$\mathrm{diag}(8,8,2,4)\mathbb Z^4$. Adjoining the mixed vector
gives [cyclic glue](glue-extension.md) of order four. Separately,
the [shifted-section defect](shifted-sections.md) obstructs a
simultaneous Smith basis of the ambient grid and this lattice
adapted to the chronological plane, already locally at two. This
uses the actual section flag and the common metric. None of the
planar covering or quantization optima of CCXVIII–CCXIX is needed.

## 5. Evidence and limits

[Lean](../lean/LatticeFiltration/BlockCharacters.lean) checks block
shift stability, the terminal polar criterion, and correction of
representatives given quotient lifts and a commuting surjection.
With these assumptions `uniform_classes` constructs coherent
fixed-width character tuples by recursion.
It also proves that an inclusion of towers is equality if tested at
one stable head of the smaller tower. For a longer word subtract a
smaller-tower word with the same first block and induct after deleting
the zero. Recover shorter horizons by leading zeros. These statements
do not assume surjectivity of prefix restriction.

The finite-group lifting argument, duality, polynomial gcd formula,
optimality and geometric identification are written proofs. The
[tests](../tests/test_block_characters.py) enumerate character
groups and residue boxes, run the compiled mixed equation, solve
fraction recurrences independently and replay the geometric checks.
The Lean proofs do not verify these algorithms. Mathlib's
[Smith bases over a PID](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FreeModule/PID.html)
are relevant to integer presentations. They would not license Smith
reduction over $\mathbb Z[t]$. No dependency is added. The tools
of finite duality, generator lifting, Fitting ideals and semistable
filtrations are established. The contribution here is their application
to ordered arithmetic observations and transformations of actual
equations. No priority claim is made.
