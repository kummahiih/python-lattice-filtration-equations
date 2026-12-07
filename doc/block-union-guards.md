# CXXXVIII — Nonnested slope-block guard selection

CXXXVII's nested canonical prefixes rank identically by rank, mean and
variance. This chapter instead selects supplied nonempty proper unions
of whole orthogonal canonical quotient blocks in a fixed rational
diagonal chart. These saturated coordinate summands need not be
canonical stages. Equal-slope blocks are kept intact; no chart-independent
splitting of a tied quotient is asserted.

For a selected axis set I, J includes the selected coordinates and B
projects onto the complementary coordinates. Their integral kernel
identity follows directly from the coordinate decomposition: an integer
vector has zero complementary coordinates exactly when it is in the
image of J. The restricted source has the corresponding principal Gram
matrix. Check equality of R J and E J, then independently certify the
restricted integral map's injectivity, norm and saturation index using
CXXXIV. No ambient equality or maximal full agreement kernel is claimed.

The [Lean model](../lean/LatticeConcentration.lean) isolates complementary
coordinate masks, their kernel identity, finite row agreement and an
integer moment-order reversal. Rational matrix entries can be cleared
row by row; the model is not a Python execution proof. The first-feasible
maximum theorem from CXXXVII applies to each chosen objective separately.

For diagonal squared lengths (1, 5, 6, 9), two rank-two unions retain
respectively (1, 9) and (5, 6). Their mean shares are 10/21 and 11/21;
their variance shares are 82/143 and 61/143. Thus rank cannot distinguish
them, and the two moments prefer different domains. These are shares
of the original uniform-cell moments, not membership probabilities.

```pycon
>>> from lattice_filtration_equations.block_union_guards import worked_example, select_block_guard
>>> r, candidates = worked_example()
>>> m = select_block_guard(r, candidates, objective="mean", max_rank=2, norm_squared_bound=1)
>>> v = select_block_guard(r, candidates, objective="variance", max_rank=2, norm_squared_bound=1)
>>> m.winner, v.winner
(1, 0)
>>> m.witness.verify(), v.witness.verify()
(True, True)

```

Each replacement differs from the reference outside its own guard.
The executable example checks the category rewrite on the actual
restricted map only. Supplied candidates are ranked before checking
feasibility; invalid higher scores fall back to later candidates.
No search over all sublattices, runtime speedup, or general nonorthogonal
moment formula is claimed.

Run `python -m lattice_filtration_equations.block_union_guards`.

**Python example source:** [`block_union_guards.py`](../src/lattice_filtration_equations/block_union_guards.py)
