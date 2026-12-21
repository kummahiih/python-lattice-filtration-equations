# Canonical filtrations of dyadic sieve probability roots

[Paper draft](root-tower.pdf) · [LaTeX source](root-tower.tex) · [Chapter CXCV](../../doc/root-tower.md) · [Earlier lattice experiment](../../doc/probability-root.md)

What changes when the same probability root is observed at several
halved cutoffs? Each extra bit refines the last cofactor class. At full
rank the index doubles at each refinement. The canonical filtration
depends on how often the sieve actually visits each class.

For example, the windows with size and row cutoffs (63, 31) and (71, 35)
each contain exactly one cofactor divisible by four. In the first
window a plane enters together. In the second the pure final axis
enters first. Section 7 explains how to produce all three possible
first decisions at every depth from two onwards.

## Claims and checks

| Paper | Result | Evidence |
| --- | --- | --- |
| §1, Proposition 1 | The integral span is the kernel of one dyadic congruence. | Written graph and index proof. Lean proves the recursive integer span in both directions. |
| §§2–3, Lemma 2 and Theorem 3 | Injection of rows and classification for all weights satisfying the tail inequalities. | Written proof. Lean verifies the local kernel, lift, norm and pair comparisons. |
| §§3–4, Corollary 4 and Proposition 5 | Criterion for the final pair and recovery of class sizes from the total and ordered quotient volumes in that regime. | Written proofs and a forty-event example. |
| §5, Theorem 6 | Uniform finite guarantee for windows with all classes present and T at least two to the power d. | Written reduction and an exhaustive rational check of 1,113 mesh points in the replay. |
| §§6–7, Theorem 7 and Proposition 8 | Logarithmic transition, two outcomes at equality and finite families realizing each initial decision. | Written proofs, independent of the mesh calculation. |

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
```

Build the paper in this directory with three passes of
`pdflatex -halt-on-error root-tower.tex`. All graphics and references
are in the source.

## Relation to the literature

- [Bellemare, Langlois and Ransford, equation (1)](https://arxiv.org/pdf/2011.02847#page=1) give the step function underlying the bit, with a factor of two and an inverted argument.
- [Fowler, Garcia and Karaali, §3.1](https://arxiv.org/pdf/1201.1060#page=7) give the prime-power Ramanujan sums. At powers of two the jump contrasts are their negatives after division by the corresponding power of two. [Yadav, Kuldeep and Joshi](https://arxiv.org/abs/1707.06283) discuss Ramanujan sums in multiresolution analysis.
- [Grayson, Corollary 1.30](https://doi.org/10.1007/BF02566369) and [Coulangeon and Nebe, Theorem 1.5](https://arxiv.org/pdf/1806.04984#page=6) provide the filtration criterion. [Chapter CXCIV](../../doc/probability-root.md) treats the first pair for the sieve.

The proposed contribution is the classification with finite sieve
multiplicities and its consequences. This draft makes no priority
claim. It concerns interior jumps and makes no assertion about the
zeros of the zeta function.
