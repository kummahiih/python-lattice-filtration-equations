# How the sieve lattice fits the literature

[Paper](root-tower.pdf) · [BibTeX references](references.bib)

A three-bit counter has eight readings. Over one cycle, its four kinds
of jumps occur 4, 2, 1 and 1 times. In the forty-event sieve window
of Section 4 they occur 25, 10, 4 and 1 times. **The cycle determines
which integer vectors are allowed. The window determines their lengths.**
The distinction explains why a familiar arithmetic signal leads to a
separate question about the geometry of a lattice.

## Where the measurements come from

[Shekatkar, Bhagwat and Ambika](https://doi.org/10.1038/srep14280)
study the graph obtained by joining distinct integers when one divides
the other. [Rikula’s ordered sieve](https://certxiv.org/abs/certxiv:2612.00128v3)
uses the locations where independent walkers agree to infer how far
edge deletion has progressed. The observation here follows
[Moving sieve boundaries, Section 2](https://certxiv.org/abs/certxiv:2612.00135v2).
The walks use the original graph. The sieve classifies selected
incoming edges at each odd arrival.

Independence squares the retained and deleted fractions. Taking their
nonnegative roots **before** subtraction recovers the difference of the
two counts in edge units. That difference is a parity bit. The same
step function follows from [Bellemare, Langlois and Ransford, equation (1)](https://arxiv.org/pdf/2011.02847#page=1)
by taking their index 2, inverting the argument and multiplying by two.
The present experiment records a separate coordinate for each row and
event, including simultaneous events in different rows.

## A classical signal with integer restrictions

[Ramanujan, Section 2, equations (2.3) and (2.6)](https://ramanujan.sirinudi.org/Volumes/published/ram21.pdf#page=3)
gives the divisor sum behind the reset. Subtracting the formulas for
successive powers of two isolates a single bit jump after rescaling.
See also [Fowler, Garcia and Karaali, equations (3.1) and (3.27)](https://arxiv.org/pdf/1201.1060).
The roots of unity in that calculation and the square roots of walker
probabilities lead to the same signed signal by different routes.

[Tóth and Haukkanen, Sections 2.3 and 7](https://arxiv.org/pdf/1009.5281)
describe functions that depend only on a greatest common divisor.
[Yadav, Kuldeep and Joshi, Section 4](https://arxiv.org/pdf/1707.06283)
explain the connection with Haar contrasts. In the sieve, a new bit
splits only the class whose earlier bits all reset. Over a full cycle
the first two jump columns are orthogonal. Their inner product in the
forty-event window is −5. Also, doubling a basis vector preserves its
real span but doubles the index of the resulting sublattice. Proposition 1
therefore keeps the measured integer scaling. Corollary 1a identifies
membership with an integer average over one cycle.

[Dubner, Section 1, equation (1)](https://oeis.org/A028491/a028491.pdf#page=2)
identifies a string of binary ones as a Mersenne number. It gives the
size of the reset. Both 7 and 15 end in three ones, although only 7 is
prime. At full rank the cyclic quotient has as many elements as the
cycle has readings, one more than the size of the drop.

## Polynomial lengths and the stopping rule

There are two arithmetic questions in Sections 1b–1c. Does the length
plus one land on the final lattice axis at depth $d$? Is it the first
positive point there? The first question asks for divisibility by
$2^d$. The second asks for equality.

For $t^2+t+c$ with odd $c$, the derivative $2t+1$ is odd.
Each root after adding one lifts uniquely from one depth to the next.
This is the simple-root case of [Hensel lifting](https://doi.org/10.1515/crll.1904.127.51).
[Conrad, Theorem 2.1](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=1)
gives a modern statement. The two starting parities yield exactly
two input classes at each depth. [Heffernan, Lord and MacHale](https://doi.org/10.1017/mag.2024.11)
discuss the prime values of Euler’s quadratic. Its long prime streak
is compatible with an obstruction to equality modulo 63 for $c=41$.

For $c=1$, the equality becomes the classical equation
$(2t+1)^2+7=2^{d+2}$. [Nagell](https://doi.org/10.1007/BF02592006)
and [Mordell, p. 455](https://doi.org/10.1007/BF02591625) give
the five solutions. [Nesterenko and Shorey, p. 381](https://doi.org/10.4064/aa-83-4-381-389)
place 31 and 8191 in the distinct-base repunit problem. Here the
input may also be 0, 1 or 2. [Banwait](https://arxiv.org/abs/2604.09808v2)
previously formalized Ramanujan–Nagell in Lean with Mathlib. The proof
in this article uses pairs of integers, a recurrence and congruences
modulo powers of seven. Its Lean implementation uses the standard library.

The parity condition permits many choices of degree. Keeping the linear
and constant terms gives $t^3+t+1$. Adding one makes it factor, which
limits the complete runs to three inputs. Extending the geometric sum
instead gives $t^3+t^2+t+1$, already composite for every positive input.
These comparisons concern the stopping rule. They establish no claim
of priority for the underlying number theory.

## What selects the first block?

[Grayson, Corollary 1.30](https://doi.org/10.1007/BF02566369),
[Coulangeon, Proposition 2.7](https://pmb.centre-mersenne.org/item/10.5802/pmb.48.pdf#page=7)
and [Coulangeon and Nebe, Theorem 1.5](https://arxiv.org/pdf/1806.04984#page=5)
give the criterion for a canonical filtration. Its successive quotients
are semistable and ordered by increasing covolume per dimension.
In a plane this reduces to comparing the shortest squared length with
the area of a fundamental cell, as in [Fukshansky, equation (3)](https://www1.cmc.edu/pages/faculty/lenny/papers/semi-stable.pdf#page=1).

The crucial step for this sieve is Lemma 2. An injection between rows
shows that each class has at least as many events as all later classes
combined. Theorem 3 uses this inequality to justify comparing the last
two coordinates first and to control the order after projection.
When the original pair survives, Proposition 5 recovers the counts
from the ordered quotient volumes **and** the total event count.

## Why an extra bit can change the answer

Section 9 compares two distributions among even cofactors. One comes
from a full cycle and the other from the observed window. Proposition 9
expresses the final ratio as the odd-to-even count ratio multiplied by
one plus Pearson’s chi-square divergence, with the **observed** proportions
in the denominator.

[Csiszár and Shields, Section 4, equation (4.1) and Lemma 4.1](https://www.renyi.hu/~csiszar/Publications/Information_Theory_and_Statistics%3A_A_Tutorial.pdf#page=36)
show that merging classes cannot increase the divergence.
[Sason, Definition 4 and Appendix A, equations (A15)–(A18)](https://doi.org/10.3390/e21101022)
gives its squared loss under data processing. Here a full-cycle mass
splits equally. The observed mass may split unevenly. This gives
Proposition 4a’s exact change and explains why an equal split preserves
the test at a fixed window.

When depth and window grow together, the last class can be unusually
scarce. Section 6 estimates its contribution separately. The limiting
ratio reaches four at the coefficient one sixth. Section 7 shows why
integer endpoints can still select either outcome there. Monotonicity
under a fixed-window refinement alone cannot predict that threshold.

## Two ways to prepare the same quantum row

[De Wolf, Chapters 1–2](https://arxiv.org/abs/1907.09415v6) gives
the Hadamard and measurement rules. Section 10 starts with equal
amplitudes on all binary words. It measures a flag and keeps the
data when the word is nonzero. For three bits the success probability is 7/8.

Sections 10a–10b give a deterministic route. The interval preparation
is due to [Shukla and Vedula, Section 2.1, Algorithm 1, p. 4](https://arxiv.org/pdf/2306.11747v2#page=4).
Their circuit uses the positions of the ones in the requested length
to place rotations and Hadamards. Equations (2.2)–(2.4) on p. 5 give
the rotation coefficients. The Lean proof follows the gates of the
full algorithm using signed square roots of exact rational numbers.
It checks that labels zero through one less than the requested length
have equal positive amplitudes and that every other amplitude vanishes.

The sieve needs labels starting at one. Applying an X gate to every
bit reverses the order of the labels. At width three, a uniform state
on labels 0 through 6 becomes a uniform state on labels 1 through 7. This gives
exactly the accepted state of Section 10, including its phases.

**Why only Mersenne lengths?** At fixed width every nonempty
initial interval contains zero, which the flips send to the largest
word. The target interval starts at one, so it can include that word
only if its length is the largest representable value. Conversely,
that length fills every label except zero after the flips. This
restriction belongs to the all-bit conversion. Shukla and Vedula’s
interval preparation also works for other lengths.

## What the measurement reveals

The nonzero words are the columns of a binary simplex generator
matrix, as described by [Bouyukliev and coauthors, preprint p. 5](https://arxiv.org/pdf/1809.07090#page=5).
Section 11 uses a Walsh transform with bitwise exclusive-or. The
arithmetic sums in Section 8 use cyclic addition.

Before normalization, the units-bit coefficient is the deleted count
minus the retained count, the negative of the walker reading in edge
units. A measurement reveals its squared magnitude. Stationary
samples alone do not supply coherent phases or the reversible
access assumed in [Brassard and coauthors, Theorem 12](https://arxiv.org/pdf/quant-ph/0005055#page=19).
Both preparations work for composite and prime Mersenne lengths alike.

This targeted comparison identifies the steps that depend on the
particular sieve window. It does not establish priority, a primality
test or a quantum speedup.
