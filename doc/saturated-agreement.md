# CXLII — Exact saturated agreement kernels

[Previous: CXXXIX — Whole-block domains](composed-block-guards.md) · [Typed compositions](guarded-composition.md)

Whole canonical slope blocks need not exhaust the domain of a guarded
composition. This chapter constructs its entire common integral kernel,
with the induced Euclidean metric and an exact typed inclusion. It does
not assert that this kernel is a canonical stage of the ambient lattice.

## 1. Completeness, not just annihilation

Stack the pulled-back detector rows of a verified composition in an
integer matrix D with n columns. Write K for the integral kernel. If
an integral square matrix U has determinant plus or minus one, its
inverse is integral and every ambient integer vector has unique integer
coordinates in U. Let J denote the first k columns of U and Q the rest.

Suppose

```math
DJ=0,\qquad \mathrm{rank}(D)=n-k,\qquad |\det U|=1.
```

Then DQ has rank n-k: the columns of DU span the same image as D,
and its first k columns are zero. Hence for x=Ja+Qb, the equation
Dx=0 holds exactly when b=0. This proves that J generates the entire
integer kernel, not merely a finite-index sublattice of it. It is also
saturated, since a nonzero integer multiple of an integer detector
value is zero only when that value itself is zero.

The maximality is for the common detector kernel. The final reference
and replacement may agree elsewhere through cancellations, which this
construction does not attempt to discover.

## 2. Constructing the integral chart

Start with the identity chart and all columns active. For each detector
row evaluate it on the active columns. If the row vanishes there, do
nothing. Otherwise move a nonzero value to the first active column.
For a pair of values a,b with b nonzero, choose Bezout coefficients u,v
with ua+vb=g, the positive greatest common divisor. Replace the pair
of columns by multiplication with

```math
\begin{pmatrix}u&-b/g\cr v&a/g\end{pmatrix}.
```

This matrix has determinant one and changes the row values to (g,0).
Repeat over the active columns and retire the pivot by swapping it
to the end of the active range. Subsequent operations affect only
the remaining columns, which are annihilated by all processed rows.
Every step is unimodular. Each retirement reduces the active
kernel dimension by one; redundant rows retire nothing.

The certificate checker does not rerun this construction. It checks
exact integer types, the determinant of the complete chart, the
annihilation of its kernel columns, and the complementary rational
rank using SymPy. This is classical integer elimination, not a new
normal-form algorithm or a bit-complexity bound.

Clearing denominators separately in rational nullspace vectors is
not sufficient: the equation 2x+y+z=0 has rational basis
(-1/2,1,0), (-1/2,0,1). Clearing each separately yields
(-1,2,0), (-1,0,2), which miss the integral vector (-1,1,1).

```pycon
>>> from lattice_filtration_equations.saturated_agreement import integral_kernel
>>> k = integral_kernel(((2,1,1),), 3)
>>> k.verify(), k.rank
(True, 2)
>>> z = k.coordinates((-1,1,1))
>>> tuple(sum(a*b for a,b in zip(row,z)) for row in k.columns)
(-1, 1, 1)

```

## 3. Geometry and symbolic restriction

The CXXXIX source has Gram diag(1,1,4,9). Its pulled-back rows require
the first two coefficients to sum to zero and the last to vanish.
The old whole-block domain has rank one, retaining just the third
axis. The entire kernel has rank two: a convenient basis is
(1,-1,0,0), (0,0,1,0), whose induced Gram is diag(2,4).
Our constructed unimodular chart can use a different order or signs.

The inclusion has the induced Gram computed from the actual columns,

```math
G_K=J^T G J.
```

It is an isometric integral inclusion; the restricted reference
and replacement agree on every kernel generator. The target map
need not be injective. For a zero kernel the positive-rank typed
inclusion is absent, rather than inventing a rank-zero Lattice.

```pycon
>>> from lattice_filtration_equations.composed_block_guards import worked_example, maximal_block_domain
>>> from lattice_filtration_equations.saturated_agreement import saturated_agreement_domain
>>> from lattice_filtration_equations.symbolic_maps import prove_equal
>>> c = worked_example()
>>> d = saturated_agreement_domain(c)
>>> d.verify(), maximal_block_domain(c).rank, d.rank
(True, 1, 2)
>>> int(d.inclusion.source.det_squared)
8
>>> prove_equal(*c.restricted_expressions(d.inclusion))
True
>>> c.reference == c.replacement.matrix
False

```

The runnable example additionally checks a genuine category rewrite,
with the original contextual equality and typed commutation obligations.
Neither graph equality nor ambient equality follows merely from a
restricted matrix identity.

## 4. Scope and source connection

The chapter extends the local ordered-kernel and guarded-composition
calculus (CXXIX–CXXX) and the CXXXIX whole-block counterexample.
It is inspired by the ordered component kernels in Anthropic Paper 1,
rather than a translation of a new source theorem. The exact integral
chart method is independent elementary linear algebra.

The Lean model [SaturatedAgreement.lean](../lean/SaturatedAgreement.lean)
proves kernel coverage and uniqueness under supplied mutually inverse
coordinate maps and a complementary detector with trivial kernel.
It proves the integer torsion-free saturation implication and a
concrete mixed-vector example. The matrix rank bridge, chart
construction, Euclidean metrics and Python execution are not
formalized by this model.

The Python tests include a nonsaturated cleared-nullspace control,
dependent and zero rows, empty and full domains, exhaustive small
single rows and bounded point membership, malformed certificates,
and the actual composed-guard rewrite. No new dependency is required.
The next step is to study the intrinsic canonical filtration of the
agreement lattice, independently of the ambient slope flag.

Run `python -m lattice_filtration_equations.saturated_agreement`.

**Python source:** [saturated_agreement.py](../src/lattice_filtration_equations/saturated_agreement.py)
