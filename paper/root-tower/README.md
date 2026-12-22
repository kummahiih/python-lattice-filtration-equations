# Canonical filtrations of dyadic sieve probability roots

Pauli Rikula · Published 21 December 2026 · [certXiv:2612.00136v2](https://certxiv.org/abs/certxiv:2612.00136v2) · [Published PDF](https://certxiv.org/pdf/certxiv:2612.00136v2.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.25516844) · [Cite v2](https://certxiv.org/cite/certxiv:2612.00136v2.bib)

[Chapter CXCV](../../doc/root-tower.md) · [Earlier lattice experiment](../../doc/probability-root.md) · [Local PDF](root-tower.pdf) · [LaTeX](root-tower.tex) · [25 references](references.bib)

What changes when the same probability root is observed at several
halved cutoffs? Each extra bit refines the last cofactor class. At full
rank the index doubles at each refinement. The canonical filtration
depends on how often the sieve actually visits each class.

For example, the windows with size and row cutoffs (63, 31) and (71, 35)
each contain exactly one cofactor divisible by four. In the first
window a plane enters together. In the second the pure final axis
enters first. Section 7 explains how to produce all three possible
first decisions at every depth from two onwards.

## How Mersenne lengths emerge

At arrival 5 the graph sizes 35, 17 and 8 give readings of one.
At size 4 the row disappears. Starting there with zero and reversing
each step gives 1, 3 and 7. The [Lean proof](../../lean/LatticeFiltration/Sieve/Walker.lean)
starts from ordered pair probabilities. It proves that the disappearance
condition distinguishes an exact Mersenne length from a prefix of ones.

## How the square and cube enter

A first reading of one requires an odd length. Every positive power of
an integer has the same parity as the integer. In the family with a
power term, a linear term and an odd constant, the two coefficients
must therefore sum to an even number. This is the depth-one lattice
condition. Taking both coefficients equal to one gives the following
examples. The degree is a choice.

| Length | Inputs giving a complete run | Prime lengths among them |
| --- | --- | --- |
| $t^2+t+1$ | 0, 1, 2, 5, 90 | 3, 7, 31, 8191 |
| $t^2+t+41$ | None | None |
| $t^3+t+1$ | 0, 1, 3 | 3, 31 |

For a complete run of depth $d$, adding one to the length has to give
the first positive point on the last lattice axis, at $2^d$.
Euler’s quadratic can produce as many initial ones as we ask for by
changing the input. It never reaches that first point. Sections 1b–1c
give the proofs for all nonnegative inputs. The [Lean statements](../../lean/LatticeFiltration/Claims.lean)
include the full Ramanujan–Nagell theorem used for the first row.

## Two preparations of the same walker row

In a row with seven eligible origins, preparing all three-bit labels
and rejecting zero succeeds with probability 7/8. A second circuit
prepares labels 0 through 6 deterministically. Flipping every bit
then gives labels 1 through 7 with the same positive amplitudes.

The [gate proof](../../lean/LatticeFiltration/Sieve/ShuklaVedula.lean)
starts at the zero register. It derives the uniform interval at every
positive length from [Shukla and Vedula's Algorithm 1](https://arxiv.org/pdf/2306.11747v2#page=4).
The [full complement](../../lean/LatticeFiltration/Sieve/Complement.lean)
takes that interval to the required labels exactly for Mersenne lengths
at the chosen width. The [flag proof](../../lean/LatticeFiltration/Sieve/Preparation.lean)
includes the off-diagonal entries and the Walsh readout. Neither method
uses primality.

## Claims and checks

certXiv recorded **TCB-0** for version 2. Its [Lean 4.34.0 replay](https://certxiv.org/objects/verifications/job-34b51393c60c/3Y3VOCRXLNNPSMZTZK7NJZERLT/report.json)
checked the [standalone source at `f7c2b34b0f`](https://github.com/kummahiih/lattice-root-probability-prime-sieve/tree/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f).
The [claim map](https://github.com/kummahiih/lattice-root-probability-prime-sieve/blob/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f/CLAIM_MAP.md) links each named Lean statement to its proof.
The global filtration and asymptotic results have written proofs.

Follow the argument on certXiv from the [first positive lattice point](https://certxiv.org/abs/certxiv:2612.00136v2#claim-first-axis)
to the [quadratic](https://certxiv.org/abs/certxiv:2612.00136v2#claim-quadratic-runs) and [cubic](https://certxiv.org/abs/certxiv:2612.00136v2#claim-cubic-runs) classifications.

| Paper | Result | Evidence |
| --- | --- | --- |
| §1, Proposition 1 | The integral span is the kernel of one dyadic congruence. | Written graph and index proof. Lean proves the recursive integer span in both directions. |
| §§1a and 3a | Mersenne resets, membership by period average and change under refinement. | Lean proves the binary and rational identities. The paper relates them to the window. |
| §§1b–1c | Coefficient parity, axis test, lifting and complete runs for the three polynomials. | Lean proves the classifications, including the classical equation at all exponents. |
| §§2–3, Lemma 2 and Theorem 3 | Injection of rows and classification for all weights satisfying the tail inequalities. | Written proof. Lean verifies the local kernel, lift, norm and pair comparisons. |
| §§3–4, Corollary 4 and Proposition 5 | Criterion for the final pair and recovery of class sizes from the total and ordered quotient volumes in that regime. | Written proofs and a forty-event example. |
| §5, Theorem 6 | Uniform finite guarantee for windows with all classes present and T at least two to the power d. | Written reduction and an exhaustive rational check of 1,113 mesh points in the replay. |
| §§6–7, Theorem 7 and Proposition 8 | Logarithmic transition, two outcomes at equality and finite families realizing each initial decision. | Written proofs, independent of the mesh calculation. |
| §§8–9 | Ramanujan identity and Pearson divergence in the parity test. | Written proofs and 13 rational examples. |
| §§10–11 | Two preparations, exact bit-flip criterion, correspondence with graph origins and interference. | Lean model of ideal gates, plus independent finite calculations. |

[Lean source](../../lean/LatticeFiltration/Sieve/RootTower.lean) · [Scope](../../lean/README.md) · [Python implementation](../../src/lattice_filtration_equations/root_tower.py) · [Unit tests](../../tests/test_root_tower.py)

The Python module returns stages in the ordered signal basis, ending
with the negative constant. The saturated stages use class coordinates.
It requires every class to occur. Section 2 gives the elementary diagonal
answer when the last classes are absent. The integer example code accepts
an exact rational cutoff. The proofs allow real cutoffs.

## Reproduce the checks

From the repository root, using Python 3.10 or later, the
[standalone replay](../../verify_root_tower.py) needs no installation.

```bash
python -I -S -B verify_root_tower.py > /tmp/root-tower-output.txt
diff -u paper/root-tower/expected-output.txt /tmp/root-tower-output.txt
python -I -S -B verify_observables.py > /tmp/observables.txt
diff -u paper/root-tower/expected-observables.txt /tmp/observables.txt
```

Compare the [recorded output](expected-output.txt). The replay differences
the bits at successive graph sizes and computes projected Grams independently
of the package. Local checks do not certify every mathematical claim.

After installing the project as in the [main README](../../README.md), run

```bash
python -m lattice_filtration_equations.root_tower
python -m doctest -v doc/root-tower.md
python -m unittest discover -s tests -p test_root_tower.py -v
lake build
lake env leanchecker -v LatticeFiltration.Sieve.RootTower
lake env leanchecker -v LatticeFiltration.Sieve.ShuklaVedula
lake env leanchecker -v LatticeFiltration.Sieve.Walker
lake env leanchecker -v LatticeFiltration.Claims
```

Build the paper in this directory with three passes of
`pdflatex -halt-on-error root-tower.tex`. All graphics and references
are in the source.

## Relation to the literature

The [literature study](literature.md) compares the derivations and
gives pinpoint references. See also the [BibTeX records](references.bib)
and the [standalone paper repository](https://github.com/kummahiih/lattice-root-probability-prime-sieve).

- [Bellemare, Langlois and Ransford, equation (1)](https://arxiv.org/pdf/2011.02847#page=1) give the step function underlying the bit, with a factor of two and an inverted argument.
- [Fowler, Garcia and Karaali, §3.1](https://arxiv.org/pdf/1201.1060#page=7) give the prime-power Ramanujan sums. At powers of two the jump contrasts are their negatives after division by the corresponding power of two. [Yadav, Kuldeep and Joshi](https://arxiv.org/abs/1707.06283) discuss Ramanujan sums in multiresolution analysis.
- [Grayson, Corollary 1.30](https://doi.org/10.1007/BF02566369) and [Coulangeon and Nebe, Theorem 1.5](https://arxiv.org/pdf/1806.04984#page=6) provide the filtration criterion. [Chapter CXCIV](../../doc/probability-root.md) treats the first pair for the sieve.

The proposed contribution is the classification with finite sieve
multiplicities and its consequences. This paper makes no priority
claim. It concerns interior jumps and makes no assertion about the
zeros of the zeta function.
