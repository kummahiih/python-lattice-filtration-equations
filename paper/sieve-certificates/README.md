# Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres

Pauli Rikula · 23 December 2026

[PDF](sieve-certificates.pdf) · [LaTeX source](sieve-certificates.tex) · [BibTeX](references.bib) · [certXiv submission notes](certxiv.md) · [Research neighbors](../../neighbors.md#sieve-equations-alternating-cycles-and-short-witnesses)

**Theorem 1.** Some feasible choice of named prime totals needs exactly
five varying children to witness a failure of majority closure if and
only if the cutoff lies in 169–174 or is at least 289. The minimum
ranges over every triple in the fibre. At 175, fixing a particular
starting assignment raises the minimum from four to five.

**Theorem 9 and Proposition 10.** If the cutoff is unknown, invert the
rational observation by testing finite blocks, then use a recorded
minimum of five to filter the list. At arrival 19 the root 1/364 permits
169 and 268. Only 169 survives. A five-child witness exists at both
cutoffs, so the minimum carries more information. At arrival 15 the
reading 1/300 still permits 307 and 332 after filtering.

## Proof and computation

[Verification repository](https://github.com/kummahiih/exact-cutoff-classification) · [Revision used by the paper](https://github.com/kummahiih/exact-cutoff-classification/tree/0e253298386c4f11497496e607899ceb90185b63)

The Lean project checks the local finite tables, fixed-column invariance,
the arithmetic cutoff criterion with an explicit prime-interval premise,
the stopping rule and the complete two-candidate inverse at arrival 19.
The graph reduction and the probabilistic model are written arguments.
The separate Python audit enumerates small cases directly. See Section 12
and the [proof map](https://github.com/kummahiih/exact-cutoff-classification/blob/0e253298386c4f11497496e607899ceb90185b63/README.md) for precise limits.

[CCIV](../../doc/category-equation-roots.md) and [CCV](../../doc/component-roots.md)
supply the equation criterion and compiler.
The [reference snapshot](https://github.com/kummahiih/python-lattice-filtration-equations/tree/dcf522b8dd24ada4ea09987a3e4631e1b1ca3a00)
uses a general depth-first search. The bound applies to the specialized
search in Section 3. In [experiments.py](experiments.py), `small_pair` takes an already
identified failing strong component and arcs of the form
`(old_parent, child, new_parent)`. Keep parallel arcs separate.

## Two inputs for independent verification

Section 10 specifies the checks. These compact examples use a priority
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
has width five. Section 4 exhausts all four assignments of this fibre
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

The driver uses the standard library and deliberately enumerates small
instances. Its running time does not measure the compiler. Expected
results include 52,528 strong simple supports through order five,
1,125 sieve bases through cutoff 30, and minimum widths five and four
with and without the specified base at 175. The large-cutoff sample
ends at 1000. Sections 2–6 give the general arguments.

To build the PDF with a TeX Live installation including TikZ, Palatino,
Latin Modern and microtype, run

```bash
pdflatex -halt-on-error sieve-certificates.tex
pdflatex -halt-on-error sieve-certificates.tex
```

The LaTeX source contains its own bibliography. The standalone BibTeX file
is for reference checking and submission.
