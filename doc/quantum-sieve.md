# CLXXXVIII — Can a prime sieve protect a qubit?

The numbers **3 and 5 can both arrive at 4**. One moves a step to
the right, the other a step to the left. If they stand for different
logical values, how can we undo the move without learning the value?

Repeat the sieve in blocks of 30. Give all copies of the class of 3
the same sign. For the class of 5, alternate the signs from one block
to the next. With **six blocks**, a Fourier transform can separate the
two ways of arriving at 4. We can then record just the error and undo
it, preserving a superposition of the two values.

This chapter proves that six blocks are necessary and sufficient for
the specified supports and nine errors. Even arbitrary complex weights
cannot make five blocks work if every prescribed site stays occupied.
The answer depends on the support constraint. A standard code protects
the same qubit against the same errors in just 18 levels.
[Chapter CXCI](sieve-overlap.md) shows how the answer changes when
some sites can stay empty and the errors can overlap.

The six signs have a direct precedent. [Pirandola and coauthors,
equations (13)–(15)](https://arxiv.org/pdf/0705.1099#page=2) give
exactly these two Fourier vectors for phase errors on six levels.
Here each vector is paired with a different set of residues. The
requirement to occupy every site of those two sets leads to the
lower bound in Section 3. See the [literature survey](../neighbors.md#quantum-error-correction-on-sieve-supports)
and the [comparison with other prime classes](sieve-periods.md).

[Published paper v3, Sections 1–3](https://certxiv.org/abs/certxiv:2612.00131v3) ·
[Walks on the sieve](sieve-walk.md) · [Runnable example](../src/lattice_filtration_equations/quantum_sieve.py) ·
[Tests](../tests/test_quantum_sieve.py) · [Lean proofs](../lean/LatticeFiltration/QuantumSieve.lean)

## 1. What changes when the data are quantum?

In [ordered sieve reconstruction, v3](https://certxiv.org/abs/certxiv:2612.00128v3)
the unknown is how far the pruning has gone. Within that ordered family,
when the number of walkers is known, the first $r+2$ ranked non-hub
probabilities divided by the hub probability identify finite stage $r$
in the exact limiting law. Here the sieve is known.
The unknown is a qubit $\alpha|0_L\rangle+\beta|1_L\rangle$.
Recovery must preserve the relative phase between $\alpha$ and $\beta$,
even when the qubit is entangled with another system.

We use the ordered divisibility tests directly. In each block, mark
the multiples of 2, then the remaining multiples of 3, then the
remaining multiples of 5. Their pattern repeats because $30=2\cdot3\cdot5$.
Keep the last two classes, including the sites 3 and 5 themselves.
The subscript on a set gives the first prime that marks it.

```pycon
>>> from lattice_filtration_equations.quantum_sieve import (
...     supports, moment_matrix, sieve_words, syndrome_table, gram_failures)
>>> A3, A5 = supports()
>>> A3, A5
((3, 9, 15, 21, 27), (5, 25))
>>> [(r, s) for r in A3 for s in A5 if abs(r-s) <= 2]
[(3, 5), (27, 25)]

```

Take $L\ge 1$ blocks on a ring of $N=30L$ sites. Write a site as
$x=30t+r$ with $0\le t\lt L$ and $0\le r\lt30$. The logical basis
state $|0_L\rangle$ has nonzero amplitude **exactly** at the sites
with $r\in A_3$. The state $|1_L\rangle$ uses exactly $r\in A_5$.
The two states are orthogonal because their supports are disjoint.

Let $\omega=e^{2\pi i/N}$. A position error moves a site, and a phase
error multiplies its amplitude by a phase depending on the site.

```math
X|x\rangle=|x+1\bmod N\rangle,\qquad
Z|x\rangle=\omega^x|x\rangle.
```

We want one recovery procedure for all nine errors

```math
E_{a,b}=X^a Z^b,\qquad a,b\in\lbrace-1,0,1\rbrace.
```

These include the identity and simultaneous position and phase errors.
This is a noise model on **one cyclic register**. A bit flip on a
physical qubit in a binary implementation could move a site much farther.

## 2. Why positive amplitudes fail

The [Knill–Laflamme condition, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13)
says that exact correction is possible precisely when

```math
\langle i_L|E^\dagger F|j_L\rangle
   = c_{E,F}\delta_{ij}
```

for every pair of allowed errors. Thus different logical states must
remain orthogonal even when we compare **different** errors. For the
same logical state the overlap must be independent of its value.

Take $E=X^{-1}$ and $F=X$. The only way a shift by two takes a site
from $A_3$ to $A_5$ is $3\mapsto5$ in each block. With positive uniform
amplitudes the overlap is

```math
\langle 1_L|X^2|0_L\rangle
  =\frac{L}{\sqrt{5L}\sqrt{2L}}=\frac1{\sqrt{10}}.
```

More blocks leave the answer unchanged. Any strictly positive weights
on those supports give a positive sum. A change of measurement basis
alone preserves this inner product. The encoding has to change.

## 3. Why five blocks cannot work

**Claim.** With the exact supports in Section 1, an encoding correcting
all nine errors exists if and only if $L\ge6$.

For necessity, allow arbitrary nonzero complex amplitudes $u_{t,r}$
on the first support and $v_{t,r}$ on the second. The one crossing per
block gives a sequence of nonzero products

```math
c_t=\overline{v_{t,5}}u_{t,3},\qquad \xi=\omega^{30}=e^{2\pi i/L}.
```

Compare $E=X^{-1}Z^b$ with $F=XZ^{b'}$. Up to a common phase,
$E^\dagger F=X^2 Z^d$ with $d=b'-b$. Every integer from $-2$ through
$2$ occurs. The off-diagonal condition forces

```math
0=\langle 1_L|X^2 Z^d|0_L\rangle
  =\omega^{3d}\sum_{t=0}^{L-1} c_t\xi^{dt}
  =\omega^{3d}\widehat c(d).
```

For $L\le5$ these five consecutive frequencies cover every residue
modulo $L$. Fourier inversion gives

```math
c_t=\frac1L\sum_{d=0}^{L-1}\widehat c(d)\xi^{-dt}=0.
```

This contradicts the occupied sites at 3 and 5. At $L=6$ only
frequency 3 is left. Consequently $c_t=C(-1)^t$ for a nonzero complex
constant $C$. The alternating pattern is forced on the **products**.
There is freedom in how to divide the phases between the two states.

### The integer lattice at the threshold

Intersect the nullspace of the five Fourier measurements with the
integer lattice of block weights.

```math
K_L=\lbrace c\in\mathbb Z^L:\widehat c(d)=0
       \text{ for }-2\le d\le 2\rbrace.
```

It is zero through five blocks. At six blocks, $C=c_0$ is an integer,
so the entire lattice is generated by a single primitive vector.

```math
K_6=\mathbb Z g,\qquad g=(1,-1,1,-1,1,-1),\qquad G=(6).
```

The Gram entry is $g\cdot g=6$ in the ordinary Euclidean metric.
Its canonical filtration has just one nonzero stage. The useful
calculation is finding the kernel and its shortest nonzero vectors
$\pm g$. We still have to check that the other error pairs work.

For an exact integer check, reduce powers of the root of unity modulo
its cyclotomic polynomial and set each coefficient to zero. For six
blocks the polynomial is $x^2-x+1$. For example, at frequency 1 the
six powers reduce to $1,x,x-1,-1,-x,1-x$. The two coefficients give
two integer equations. Frequency 2 gives two more and frequency 0
gives the sum. Negative frequencies are conjugates for real data.
The matrix below acts on rational
weights. Fourier inversion above covers general complex amplitudes.

```pycon
>>> [moment_matrix(n).rank() for n in range(1, 7)]
[1, 2, 3, 4, 5, 5]
>>> v, = moment_matrix(6).nullspace()
>>> g = v / v[0]
>>> tuple(g), g.dot(g)
((1, -1, 1, -1, 1, -1), 6)

```

## 4. A code and a recovery procedure for every $L\ge6$

Give the class of 5 three extra cycles of phase around the ring of
blocks. At six blocks this gives precisely the signs of $g$.

```math
|0_L\rangle=\frac1{\sqrt{5L}}\sum_{t=0}^{L-1}\sum_{r\in A_3}|30t+r\rangle,
```

```math
|1_L\rangle=\frac1{\sqrt{2L}}\sum_{t=0}^{L-1}\xi^{3t}
                    \sum_{r\in A_5}|30t+r\rangle.
```

Both states have the same position probabilities as their all-positive
versions. Their phases make the difference.

Split the site register into block $t$ and residue $r$. No allowed
shift crosses a block boundary because the occupied residues run from
3 to 27. Use the inverse quantum Fourier transform (QFT) on the block
register, with convention

```math
F_L^\dagger|t\rangle=\frac1{\sqrt L}
            \sum_{k=0}^{L-1}\xi^{-kt}|k\rangle.
```

After $E_{a,b}$ a term from logical state $j$ has a block phase
$\xi^{(3j+b)t}$ and a residual phase $\omega^{br}$. The normalized
sum over $t$ transforms into a single frequency, since the sum of
all powers of a nontrivial $L$-th root is zero. Write $R_0=A_3$ and
$R_1=A_5$. The full transformed state is

```math
(F_L^\dagger\otimes I)E_{a,b}|j_L\rangle
  = |(3j+b)\bmod L\rangle\otimes
    \frac1{\sqrt{|R_j|}}\sum_{r\in R_j}\omega^{br}|r+a\rangle.
```

The following table shows the two coordinates that the recovery
circuit can use **coherently**. Adding one to the frequency modulo $L$
makes the two bands easy to read.

| Logical origin | Shifted frequency $(k+1)\bmod L$ | Possible original residues |
| --- | --- | --- |
| Class of 3 | 0, 1, 2 | 3, 9, 15, 21, 27 |
| Class of 5 | 3, 4, 5 | 5, 25 |

The bands are disjoint for every $L\ge6$. Within each row the three
frequency values correspond in order to $b=-1,0,1$.
Within either support the distance between successive residues exceeds
two, so the shifted residue identifies the original residue and $a$.
Thus distinct triples $(j,a,b)$ occupy disjoint sets of output pairs.
Their 18 states are normalized and mutually orthogonal. This proves
sufficiency, with $c_{E,F}=\delta_{E,F}$.

### Undoing the error without reading the qubit

Consider the two arrivals at residue 4, with no phase error. The first
came from 3 with shift $+1$ and the second from 5 with shift $-1$.
The Python lookup uses the original frequency $k$. The table above
and the Lean proof add one modulo $L$ to display the two bands.

```pycon
>>> lookup = syndrome_table(6)
>>> lookup[0, 4], lookup[3, 4]
((1, 0), (-1, 0))
>>> len(lookup), len(set(lookup.values()))
(63, 9)

```

The table is a rule for a reversible operation. **Measuring the full
frequency would reveal the logical value** and destroy a superposition.

1. Apply the inverse QFT to the block register.
2. Use the two coordinates as controls to write only $(a,b)$ into a
   fresh register. Clear any temporary calculation. On unused slots
   the rule can return a fixed default.
3. Apply the forward QFT to restore the site representation.
4. Use the error register to apply $Z^{-b}X^{-a}$.

For a fixed error every component writes the same pair. The register
therefore carries no information about $\alpha$ or $\beta$. By linearity
a coherent sum of the allowed errors leaves the error amplitudes in
that register and returns the original logical state. The QFT here is
on six block labels at the threshold. No full-register Fourier
measurement, gate count or fault-tolerant implementation is assumed.

## 5. An independent check and a smaller reference code

The [Python example](../src/lattice_filtration_equations/quantum_sieve.py)
also works entirely in the original site basis. It stores a phase
$\omega^e$ as the exponent $e$. It computes all $18^2$ inner products
after the errors and tests equality with the identity Gram matrix by
polynomial remainders modulo $\Phi_N$. The test clears the positive
normalization factors. It uses neither the table nor a rounding tolerance.

```pycon
>>> positive = sieve_words(6, frequency=0)
>>> signed = sieve_words(6)
>>> [signed[1][5+30*t] for t in range(6)]
[0, 90, 0, 90, 0, 90]
>>> len(gram_failures(180, positive)), len(gram_failures(180, signed))
(12, 0)
>>> signed[1][35] = 0  # Change one minus sign to a plus sign.
>>> ((1, -1, 0), (0, 1, 0)) in gram_failures(180, signed)
True

```

The identity test is stronger than the general Knill–Laflamme
condition. In the failed examples the offending entry connects
**different logical values**, which rules out exact correction.

For comparison, [Gottesman, Kitaev and Preskill, Section II,
equations (8)–(11)](https://arxiv.org/pdf/quant-ph/0008040#page=3)
give a code on 18 sites. Use the two cosets of $6\mathbb Z$ inside
$3\mathbb Z$, reduced modulo 18. Put equal positive amplitudes on
each coset.

```pycon
>>> control = ({0: 0, 6: 0, 12: 0}, {3: 0, 9: 0, 15: 0})
>>> gram_failures(18, control)
()

```

For this code a shift changes the residue modulo 3. Within a coset
the three different phase errors give the three orthogonal Fourier
modes. All 18 dimensions are used by the nine two-dimensional error
spaces. At the six-block minimum the sieve construction uses 180
levels, ten times the reference dimension. The threshold measures
the cost of keeping **these two specified supports**. It gives no
general efficiency advantage.

## 6. What has been checked?

| Claim | Evidence |
| --- | --- |
| Sieve supports, unique forward crossing, allowable shifts and phase differences | [Lean arithmetic](../lean/LatticeFiltration/QuantumSieve.lean) |
| Five tested frequencies force at least six blocks | Lean proves coverage given periodicity, a nonzero Fourier coefficient and the five zeros. Section 3 derives these hypotheses. |
| Primitive alternating vector and Gram entry | Lean proves the five supplied integer equations are equivalent to alternation and checks the squared length. Python constructs the equations independently. |
| Distinct occupied output pairs for every $L\ge6$ | Lean proves separation of the two integer coordinates. Section 4 derives them using the QFT. |
| Exact error-image Gram matrices and sensitivity to a sign flip | [Python tests](../tests/test_quantum_sieve.py) at specified sizes |
| Complex Fourier inversion, quantum recovery and its noise assumptions | Arguments in this chapter using the cited correction criterion |

Run from the repository root after [installation](../README.md#install-and-run).

```bash
python -m lattice_filtration_equations.quantum_sieve
python -m doctest -v doc/quantum-sieve.md
python -m unittest discover -s tests -p test_quantum_sieve.py -v
lake build LatticeFiltration.QuantumSieve
lake env leanchecker -v LatticeFiltration.QuantumSieve
```

## 7. What if more sites cross?

For a fixed shift of two, suppose two other supports give $m\gt0$
crossings per block. Each crossing has a distinct source site $x$
and contributes a nonzero product times $(\omega^x)^d$ to the same
five equations. Hence **$mL\ge6$ is necessary**. Otherwise choose
$mL$ consecutive frequencies among the five. After removing a nonzero
factor from each column, the coefficient matrix is a square
Vandermonde matrix on distinct nodes $\omega^x$. Its determinant is
nonzero, so every product would vanish.

This count only tests one shift. Which pairs of sieve supports can
attain that bound while satisfying all the other error comparisons?

[Chapter CLXXXIX](sieve-periods.md) answers this for the class of 3
paired with every larger prime. The answer changes when equal
magnitudes are required.
