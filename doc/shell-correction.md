# CLXXXI — Which Fourier reading was corrupted?

An instrument reports six signed complex readings on the [first
cubic shell](quarter-shell.md) in four dimensions. One pair may have
been replaced. Its location is unknown. Can the weights and the
original reading both be recovered?

**Yes, with a suitable schedule.** In this example the third reading
should be $(-5,-8)$. Even replacing both components by large numbers
leaves exactly one explanation.

```pycon
>>> from lattice_filtration_equations.shell_correction import decode, pair_excess
>>> from lattice_filtration_equations.shell_designs import shortest
>>> rows = shortest(4)
>>> observed = ((24, -5), (5, 2), (123, -100), (10, -5), (6, -5), (7, 4))
>>> answer = decode(rows, observed)
>>> answer.status, answer.verify(rows, observed)
('unique', True)
>>> weights, repaired, sites = answer.repair(rows, observed)
>>> weights, sites, repaired[sites[0]]
((3, 1, 4, 1, 5, 9, 2, 6), (2,), (-5, -8))

```

Indices in the code start at zero. A clean record gives an empty
tuple of changes. No method can determine whether a device replaced
a reading by exactly the same value.

[Implementation](../src/lattice_filtration_equations/shell_correction.py) ·
[Tests](../tests/test_shell_correction.py) ·
[Sources](theta-source-index.md#correcting-one-reading)

Run `python -m lattice_filtration_equations.shell_correction`.

## One unknown substitution costs two known erasures

Let $F$ send weights to a list of symbols. Here a symbol is an
integer pair, so the distance between two records is the number of
**positions** at which they differ. Both halves of a reading are
erased together. Take at least two positions.

Suppose two explanations $w,v$ for the same received record allow
a change at $i$ and $j$, respectively. Then $F(w)$ and $F(v)$
agree everywhere except possibly at those two positions. If every
two-erasure map is injective, the explanations agree. This also covers
$i=j$ since we can forget one additional position.

Conversely, suppose distinct inputs agree off two positions. Start
with the first output and copy position $i$ from the second. The new
record is within one change of each. Hence **unique correction of every
single substitution is equivalent to injectivity after every pair
of erasures**. This argument works for arbitrary alphabets and maps.
It is the usual distance-three criterion. [Lean](../lean/ShellCorrection.lean)
checks both implications, including the construction of the ambiguous record.

For quarter turns $t$, positive and negative integer weights $a,b$
give real and imaginary readings

```math
x=A(a+b),\qquad y=B(a-b).
```

Here positive and negative refer to the **points** $+e_j,-e_j$.
Both lists of weights can have either sign. Entries of $A$ and $B$
are zero or signed units with complementary supports.
For each deletion pair apply [the two-channel rank test](quarter-shell.md#which-samples-work)
to the surviving rows. Both channels must retain column rank $n$.
A rational kernel can be cleared of denominators and used with
opposite or equal weights, so integrality cannot rescue a deficient pair.
The helper `pair_excess` returns `None` for such a pair and otherwise
the [saturation index](quarter-shell.md#the-exact-cost-of-a-schedule)
divided by $2^n$.

```pycon
>>> from collections import Counter
>>> sorted(Counter(pair_excess(rows).values()).items())
[(1, 6), (3, 6), (4, 3)]

```

Thus all fifteen pairs permit recovery. Only six pairs have the
smallest possible integral index. [CLXXXII](shell-designs.md) finds
the minimum number of readings. [CLXXXIII](integral-samples.md)
also requires the least index at every deletion.

## Evidence for all three answers

The decoder tries omitting each single position in turn. Its
candidate set is the union of the integral fibers of these restricted
maps. An empty fiber, a singleton and an infinite affine lattice have
different consequences. A record with no changes can appear under many
omissions, so distinct **weight vectors** are counted.

* **Ambiguous.** Two different integer weights suffice. Direct sampling
  verifies them. If a surviving kernel is nontrivial, add its first
  basis vector to one solution. Even when every successful omission
  is injective, two different omissions can give competing solutions.
* **Impossible.** For every omitted site give an integer linear form
  $f$ and a modulus $d\ge0$. The form must vanish on all retained
  measurement columns modulo $d$ and fail on the retained record.
  Here zero modulus means exact equality. Such a form is a row of
  the left Smith transformation witnessing a failed divisibility test
  or a nonzero residual outside the rational image.
* **Unique.** Provide the weights. Every omission either has an
  exclusion as above or agrees with those weights and has full column
  rank in both channels.

The verifier uses the signed unit inputs to check a form on a basis.
It checks any remaining ranks over the rationals. It does not need
the decoder's Smith computation. The dense implementation accepts
1–12 axes and 1–64 readings. For a single position every weight vector
is within one replacement, so ambiguity is automatic.

### Competing sites

On one axis repeat the sum and the difference twice. Replacing a
reported sum by the other one gives two possibilities.

```pycon
>>> p = ((0,), (0,), (1,), (1,))
>>> z = ((5, 0), (7, 0), (0, 1), (0, 1))
>>> d = decode(p, z)
>>> d.status, sorted(d.witnesses), d.verify(p, z)
('ambiguous', [(3, 2), (4, 3)], True)

```

### A rational solution can still fail

A sum of five and a difference of two force half-integers. After any
one omission both numbers are still present. Each rejection therefore
needs a congruence, even though no real inconsistency is visible.

```pycon
>>> z = ((5, 0), (5, 0), (0, 2), (0, 2))
>>> d = decode(p, z)
>>> d.status, tuple(c.modulus for c in d.exclusions), d.verify(p, z)
('impossible', (2, 2, 2, 2), True)
>>> exact = decode(p, ((1, 1),)*4)
>>> exact.status, any(c.modulus == 0 for c in exact.exclusions)
('impossible', True)

```

The guarantee assumes at most one substitution. Several changes can
leave a record within one step of the wrong input. On a triplicated
one-axis sum and difference, take the all-zero input and alter two
sum readings to two. The result is within one error of weights
$(1,1)$, although neither original weight was one.

```pycon
>>> z = ((2, 0), (2, 0)) + ((0, 0),)*4
>>> decode(shortest(1), z).repair(shortest(1), z)[0]
(1, 1)

```

These are exact integer tests. There is no assumption of a noise
distribution or a bound on the magnitude of the replacement.
