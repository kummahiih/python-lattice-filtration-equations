# Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres

**Checksums and error detection with category equations**

Pauli Rikula · 23 December 2026

[PDF](sieve-certificates.pdf) · [LaTeX source](sieve-certificates.tex) · [BibTeX](references.bib) · [Submission notes on hold](certxiv.md) · [Research neighbors](../../neighbors.md#sieve-equations-alternating-cycles-and-short-witnesses)

The reader has a **trusted tag** and a record that might be damaged. It
must check the original record with a single ordinary category equation
whose constants are fixed by the tag. The question is how many trusted
bits this costs. A tag stored next to the record with no protection
falls outside this model. The checks cover accidental errors and give
no authentication.

**Further research in [CCVII](../../doc/circular-checksums.md)** shows
that the same three-block checksum below can correct a whole burst of
span up to `L` across a circular boundary. The chapter covers multiple
bursts, extra flips in the same event and known erasures. Run the
[standalone example](window_example.py) with `python window_example.py`
from this directory. The PDF describes the earlier model.

[CCVII, Theorem 4](../../doc/circular-checksums.md#the-circular-classification)
characterizes every tag partition at the puncturing bound. The
[equal-page construction has direct precedent](../../neighbors.md#when-the-puncturing-bound-is-sharp).
[CCVIII](../../doc/alternative-faults.md) compares two readers when the
damage is either a set of bursts or scattered flips. Run
`python alternative_example.py` here. Use `correct_alternatives` for
minimum storage and `nearest_alternatives` if a unique minimum in
Hamming distance is required. Both use a separate trusted tag.

## Try a checksum

Split any record of length `3L` bits into equal blocks `P, Q, R`. Keep
`P XOR Q` and `P XOR R` separately. On read, recompute both. A miss occurs
exactly when the same mask changed every block. The check detects any
one or two flipped bits and every single burst spanning at most `2L`
positions, including bursts with gaps. It can restore two known erased
blocks if the third is intact.

Run the following from this directory using Python 3.10 or later.
[checksum.py](checksum.py) uses the standard library for the byte operations.

```pycon
>>> from checksum import protect
>>> layout = protect(24, d=3, burst=16)
>>> original = bytes.fromhex("A6 3C 91")
>>> tag = layout.tag(original)
>>> tag.hex(" ")
'9a 37'
>>> damaged = bytes.fromhex("A6 34 91")
>>> layout.check(damaged, tag)
False
>>> recovered, flips, choices = layout.nearest(damaged, tag)
>>> recovered == original, flips, choices
(True, 1, 1)
>>> layout.restore(bytes.fromhex("00 00 91"), tag, range(16)) == original
True
>>> layout.check(bytes.fromhex("A7 3D 90"), tag)
True

```

The last line is an intentional miss. The mask `01 01 01` has weight
three and span 17. With one *unknown* change the unique closest payload
recovers the original. Beyond the correction radius, even a unique
nearest word can be wrong. For three 4 KiB pages the same construction
uses 8 KiB of trusted storage and detects any burst of span at most
65,536 bits. Protecting against that burst alone already costs 8 KiB.

## Choose a layout

**Theorem 3** gives the minimum in bits for a `c`-bit record. Set `d` to
one more than the maximum number of scattered errors and `B` to the
maximum nonwrapping burst span, including both endpoints. These are
alternative guarantees. An extra flip outside the burst can evade both.

```math
r=\max\lbrace B,c-\lfloor c/d\rfloor\rbrace .
```

Use `protect(c, d, burst=B)`. Here `d` is at least two and `B` ranges
from zero through `c`. Positions start at zero in the most significant
bit. Both records have zero low padding in the last byte. For each
ordered group keep the second member XOR the first, then do the same
for third members and later depths in turn, always in group order.
Append uncovered bits literally in increasing order.

For isolated flips alone, this model has high overhead. Detecting any
single flip uses half the record rounded up, while ordinary unrestricted
parity needs one bit. With a trusted tag and no burst requirement an
unrestricted checker can detect all double flips as well as singles
on 24 bits using five trusted bits.

## What the category equation does

Fix the trusted tag before reading the payload. It determines a reference
with every group leader zero. XOR the received set with that reference
inside the term. The equation forbids changes at fixed positions and
checks for an unchanged-to-changed arrow around each group's cycle.
It accepts exactly unions of complete changes. The implementation uses
[CCV's ordinary term](../../src/lattice_filtration_equations/component_roots.py)
without calling the Python checksum inside that term. Section 4 draws
the failing arrows for a two-bit example.

With the package installed, continue in the same interpreter.

```pycon
>>> from lattice_filtration_equations.semantics import context_equal
>>> frame, evaluate = layout.equation(tag)
>>> context_equal(evaluate(layout.selection(original)), frame.C())
True
>>> context_equal(evaluate(layout.selection(damaged)), frame.C())
False

```

The term can materialize quadratic intermediate relations on arbitrary
payloads. Use `check` for linear-time byte comparison. Every single
equation has majority-closed roots. Theorem 2 uses this fact to prove
the lower bound even for nonlinear tags. If an equation instead reads
both data and tag as variables, every output bit must be constant or
a signed copy. Detecting all single payload errors then costs a full copy.

## From sieve assignments to integrity checks

The full fibre consists of all assignments with the same named parent
totals. If its residual components are singletons and cycles, every
cycle is an independent switch. A switch changes four or six original
incidence bits. Theorem 12 chooses an optimal grouping in this metric.
For a positive [compiler](../../doc/component-roots.md) result `p` and
desired raw distance `D`, use the following steps.

1. Choose `layout = incidence(p.gram_diagonal, D)`. Agree on the same
   trusted base, layout and switch order.
2. On write, store `layout.tag(layout.read_selection(row, p))` separately.
3. On read, construct `frame, evaluate = layout.equation(tag, p)`.
   Test `context_equal(evaluate(received), frame.C())` on the **raw**
   incidence set. A partial switch fails automatically.
4. For nearest decoding use `layout.nearest_selection(received, tag, p)`.
   It counts raw positions, while `layout.nearest` counts switch bits.

In the positive certificate below, the two weights are 4 and 6. At
distance 10 only their union is safe. One XOR bit leaves two roots per
tag and detects every nonzero change of fewer than ten raw bits.

For a reproducible larger case, run the following with the package
installed. The million-cutoff run materializes over two million labels.

```python
from checksum import incidence, triangle_base
from lattice_filtration_equations.component_roots import compile_sieve

n = 10**6
p = compile_sieve(n, triangle_base(n))
assert len(p.labels) == 2_197_839 and p.gram_diagonal == (6,) * 47
layout = incidence(p.gram_diagonal, 18)
assert layout.redundancy == 32 and len(layout.groups) == 15
```

Proposition 13 constructs arbitrarily many switches. The 47 in this
example represent over 140 trillion assignments. The existing incidence
record carries 47 independent bits of choice. The tag length excludes
the agreed frame and base.

## When the whole fibre fails the equation test

**Theorem 4.** Some feasible choice of named prime totals needs exactly
five varying children to witness a failure of majority closure if and
only if the cutoff lies in 169–174 or is at least 289. The minimum
ranges over every triple in the fibre. At 175, fixing a particular
starting assignment raises the minimum from four to five.

**Theorem 14 and Proposition 15.** If the cutoff is unknown, invert the
rational observation by testing finite blocks, then use a recorded
minimum of five to filter the list. At arrival 19 the root 1/364 permits
169 and 268. Only 169 survives. A five-child witness exists at both
cutoffs, so the minimum carries more information. At arrival 15 the
reading 1/300 still permits 307 and 332 after filtering.

## Proof and computation

[Verification repository](https://github.com/kummahiih/exact-cutoff-classification) · [Revision used by the paper](https://github.com/kummahiih/exact-cutoff-classification/tree/ce528c49393a412f086faf1d2f3b515d956cfae8)

The Lean project checks the linked-coordinate and weighted difference arguments,
the local finite tables, fixed-column invariance,
the arithmetic cutoff criterion with an explicit prime-interval premise,
the stopping rule and the complete two-candidate inverse at arrival 19.
The counting and construction proofs, graph reduction and probabilistic model are written arguments.
Independent Python audits enumerate small cases directly. See Section 20
and the [proof map](https://github.com/kummahiih/exact-cutoff-classification/blob/ce528c49393a412f086faf1d2f3b515d956cfae8/README.md) for precise limits.

[CCIV](../../doc/category-equation-roots.md) and [CCV](../../doc/component-roots.md)
supply the equation criterion and compiler.
The [reference snapshot](https://github.com/kummahiih/python-lattice-filtration-equations/tree/dcf522b8dd24ada4ea09987a3e4631e1b1ca3a00)
uses a general depth-first search. The bound applies to the specialized
search in Section 8. In [experiments.py](experiments.py), `small_pair` takes an already
identified failing strong component and arcs of the form
`(old_parent, child, new_parent)`. Keep parallel arcs separate.

## Two inputs for independent verification

Section 18 specifies the checks. These compact examples use a priority
list for the base. For each composite from 4 through the cutoff, take
the first prime on the list that divides it, then apply the overrides.
Overrides and replacements are pairs of child and new parent. Totals
are pairs of prime and count, excluding the fixed hub edge.

### Positive certificate

```json
{
  "cutoff": 169,
  "priority": [2, 3, 13, 5, 7, 11],
  "overrides": [[39, 3], [117, 13], [35, 5], [77, 7], [55, 11]],
  "parent_totals": [[2, 83], [3, 26], [5, 8], [7, 5], [11, 2], [13, 5]],
  "ordered_blocks": [[2], [3, 13], [5, 7, 11]],
  "switches": [[[39, 13], [117, 3]], [[35, 7], [77, 11], [55, 5]]],
  "gram_diagonal": [4, 6]
}
```

The two switches can be applied independently. Expect four assignments
and a difference lattice of rank two. Check that every cross-block arc
points forward and that *all* internal arcs are accounted for.

### Negative certificate

```json
{
  "cutoff": 169,
  "priority": [2, 3, 5, 7, 11, 13],
  "overrides": [[65, 13]],
  "parent_totals": [[2, 83], [3, 27], [5, 9], [7, 6], [11, 2], [13, 2]],
  "left": [[35, 7], [91, 13], [65, 5]],
  "right": [[55, 11], [143, 13], [65, 5]]
}
```

Apply each list separately to the base. Both preserve every total.
The majority of the three incidence vectors changes only child 65.
Prime 5 gains one child and prime 13 loses one. The union of the edits
has width five. Section 9 exhausts all four assignments of this fibre
and proves that no smaller witness exists. Its difference lattice has
rank three.

Useful rejection tests include dropping the second arc of the positive
pair, reversing the block order, changing the Gram entry 6 to 4, or
copying the left edit list over the right one. Invalid base totals should
be reported separately from a valid obstruction.

## Reproduce the finite checks

From this directory with Python 3.10 or later, run

```bash
python -I -S -B experiments.py
```

With the package installed, also run

```bash
python -m doctest README.md
python ../../tests/test_switch_checksum.py
```

The experiment driver uses the standard library and deliberately enumerates small
instances. Its running time does not measure the compiler. Expected
results include 52,528 strong simple supports through order five,
1,125 sieve bases through cutoff 30, and minimum widths five and four
with and without the specified base at 175. The cutoff-classification sample
ends at 1000. Sections 7–11 give the general arguments.

To build the PDF with a TeX Live installation including TikZ, Palatino,
Latin Modern and microtype, run

```bash
pdflatex -halt-on-error sieve-certificates.tex
pdflatex -halt-on-error sieve-certificates.tex
```

The LaTeX source contains its own bibliography. The standalone BibTeX file
is for reference checking and submission.
