# XCVIII — Certificate-preserving symbolic geometry

This is the first unified symbolic geometry and certificate algebra
increment, following the selective Paper 1 geometry roadmap.
It combines the existing [typed map e-graph](symbolic-transformations.md),
[finite level structures](level-geometry.md),
[exterior geometry](exterior-geometry.md),
[tensor metrics](tensor-geometry.md),
[reciprocal density](reciprocal-geometry.md), and
[polygon certificates](geometric-certificates.md).
The construction is a classical compositional invariant of these APIs,
not a new general isometry or canonical filtration discovery algorithm.

## 1. Transport the evidence, not only its numerical conclusion

A GeometryWitness snapshots a rational Euclidean lattice, an integral
unimodular adapted row basis $B$, its flag ranks, supplied positive
integral forms on full tensor-exterior powers, and a rational polygon
slack factor $S$. An optional finite level structure has kernel
$H\mathbb Z^n$. The raw record is not a proof token:
the existing XCVII verifier checks all the polygon premises.
The constructor snapshots mutable matrix inputs into exact immutable
tuples. It rejects foreign level endpoints and overlarge form snapshots.

Suppose a supplied integral coefficient-column map $A:L\to M$
is a unimodular isometry:

```math
A^{\mathsf T}G_M A=G_L,\qquad \lvert\det A\rvert=1.
```

The target adapted row basis is $B'=BA^{\mathsf T}$.
It is integral unimodular, and each prefix has exactly the same
restricted Gram, hence the same squared covolume and quotient ledger.
For an interior grade $g$ and exponent $m$, let $T$ be the
matrix of $(\bigwedge^g A^{-1})^{\otimes m}$, in the ordered
compound and tensor bases already used by the library.
It is integral unimodular and an isometry of the induced metrics
$K_L,K_M$, so $T^{\mathsf T}K_LT=K_M$.

If the source witness satisfies $\Phi_L\le C K_L$, define

```math
\Phi_M=T^{\mathsf T}\Phi_L T\le C K_M.
```

Congruence preserves positive definiteness and integer entries.
The exact rational form bound and the error factor $S$ are unchanged.
The target XCVII verifier recomputes all the form inequalities,
prefix determinants, and polygon slack comparisons. The returned
verified ledgers must agree. In particular exact certificates
remain exact, and positive slack remains positive; transport does
not improve the certified error. Inverse transport returns the
original raw witness. Composition of transports follows from
Cauchy–Binet and the Kronecker composition identity, with the
contravariant inverse in the form formula.

Density squared is invariant because the isometry is unimodular.
This is the geometric point density in the lattice span, not an
atomic motif or diffraction claim.

## 2. Carry a finite level structure

The image kernel is $AH\mathbb Z^n$. Take its column HNF to
produce the canonical target level representation. The quotient map

```math
[x]_H\longmapsto[Ax]_{\mathrm{HNF}(AH)}
```

is well-defined because differences in the source kernel go
to differences in the target kernel. The integral inverse gives
its inverse. The checker recomputes both forward and inverse
kernel images and verifies equality and the index.
No enumeration of labels is necessary. A numerical equality of
orders alone would be insufficient; distinct kernels can have
the same index. The induced quotient action is likewise not
determined by the metric pullback alone.

## 3. Simplify a typed expression, then replay transport

The existing e-graph retains exact typed matrices as semantic
class keys. Here the input expression and extracted expression
must have equal typed values and the cost must not increase.
For an arbitrary supplied raw geometry witness, transport
along the original composite and independently replay along
the extracted composite. The resulting raw target records
must be identical, not merely have equal numerical degrees.
Each target is checked by the polygon verifier.
The transport of an optional finite level structure checks
both kernel images.

    >>> from lattice_filtration_equations.certified_geometry import worked_example
    >>> c = worked_example()
    >>> print(c.solution.original)
    ((inv(b) ; b) ; inv(b))
    >>> print(c.solution.expression)
    inv(b)
    >>> c.solution.original_cost, c.solution.cost, c.verify()
    (7, 2, True)
    >>> tuple(map(int,c.target.check().determinants))
    (1, 1, 4)
    >>> c.source.density_squared, c.target.density_squared
    (Fraction(1, 4), Fraction(1, 4))
    >>> q = c.level_transport()
    >>> q.source.order, q.target.order
    (4, 4)
    >>> q.backward(q.forward((0,1)))
    (0, 1)

The symbolic cost falls from seven occurrences to two.
This measures expression tree size, not elapsed time or the
size of the dense witness matrices. E-graph insertion already
evaluates exact maps; certificate replay adds work. We do not
claim a speedup or a globally minimal expression.

The actual congruence is equality of typed maps, including
endpoints, not equality of ordinary category graphs.
No category-equations operator is changed. In a square
lattice, reflection and negation can have identical metric
pullbacks and identical degree bounds but act differently on a
skew finite level quotient. They cannot be interchanged by
the rewrite verifier just because those summaries coincide.
Tests also tamper with the extracted expression and the
transported record and require rejection.

## 4. Verification boundary and further research

The API requires the final composite to be an integral isometric
isomorphism. It does not assert that every intermediate map is an
isometry; the existing symbolic algebra can contain intermediate
sums and maps of other ranks. Neither an equal graph nor an equal
determinant suffices to admit a composite.
A failed witness or exceeded budget is not a proof that no
isometry or alternative certificate exists.

Independent tests use SymPy minors and Kronecker matrices to
check transported forms in grades one and two with exponent two,
check round trips and composition including quotient labels,
reject nonisometries and same-order different kernels, and
preserve positive-slack certificates. The snapshot limit is
65536 form entries; the default evaluation limit is 4096.
There is no general efficient high-rank transport claim.
No new dependencies, new local Lean theorem, source paper
translation, quantum or cryptographic routines are included.
Browser-rendered Markdown was not independently inspected.

Next research questions are to factor congruence witnesses
instead of materializing their full tensor matrices; add
separately typed certified duality and quotient operations;
and explore graph simplification only with an explicit
typed-path interpretation. None of those stronger claims
is made by this increment.

Run with `python -m lattice_filtration_equations.certified_geometry`.

**Python example source:** [`certified_geometry.py`](../src/lattice_filtration_equations/certified_geometry.py)
