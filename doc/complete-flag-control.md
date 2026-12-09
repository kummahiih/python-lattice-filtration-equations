# CXLVII — Minimum-index control of complete canonical flags

[Paper research roadmap](arithmetic-flag-control-roadmap.md) · [CXLVI: planar control](arithmetic-flag-control.md)

The planar theorem extends to a prescribed **complete saturated flag**
in any positive rank. This is a global minimum over all finite-index
sublattices, not only diagonal scalings. The mathematical statements
allow arbitrary positive-definite real Euclidean metrics; the exact
implementation below uses rational Grams and bounded ranks.

## 1. Complete flag and its projected lengths

Let L have rank n and let the prescribed flag consist of saturated
sublattices L_i of ranks i, for i from zero to n. Equivalently, choose
a complete rational subspace flag and intersect it with L. Choose an
integral adapted basis b_1,...,b_n of L whose successive prefixes
generate these sublattices. Such a basis exists by successive
extension of primitive generators in the torsion-free quotients.
Write a_i for the squared covolume of the rank-one projected
quotient L_i/L_(i-1). In an adapted Gram, if D_i is the leading
i-by-i Gram determinant and D_0=1, then

```math
a_i=D_i/D_{i-1}\gt0.
```

These numbers do not depend on the choice of adapted integral basis.
They are squared Gram-Schmidt lengths, not the squared lengths of
the original basis vectors.

We use the classical canonical-filtration characterization by
semistable projected quotients and strictly increasing slopes.
See Coulangeon and Nebe, [Slopes of Euclidean lattices, tensor product
and group actions](https://arxiv.org/abs/1806.04984), Theorem 1.5,
particularly the recursive description and increasing slopes on
page 6 of the [authors' manuscript](https://www.math.rwth-aachen.de/~Gabriele.Nebe/papers/slopesproduct.pdf).
The definitions of multiplicative slope on page 1 and the statements
on page 6 were inspected. We use the positive log-covolume convention,
equivalent to ordering their multiplicative slopes. In our complete
flag all quotients have rank one and hence are automatically semistable.
The theorem here is an elementary inverse-design application of the
classical criterion and HNF; no priority is asserted.

## 2. Classification by adapted Hermite diagonals

Let M be any finite-index sublattice of L. In the adapted integral
chart, write its unique column Hermite normal form H, upper triangular
with positive diagonal d_i and entries above the diagonal in row i
between zero and d_i-1.

M intersects the i-th prescribed subspace in exactly the integer span
of its first i HNF columns. Indeed, any coefficient vector with a
nonzero component after i has a largest such component; the
corresponding row of the triangular HNF product is nonzero.
The projected i-th column, modulo the real span of all earlier
columns, is d_i times the projection of b_i. Earlier column spans
equal the prescribed subspaces. Consequently the successive squared
quotient covolumes in the restricted flag are

```math
q_i=d_i^2 a_i.
```

The off-diagonal entries do not occur. Every restricted stage is
saturated in M, even though M itself need not be saturated in L.
The classical criterion therefore says that the canonical filtration
of M is exactly this complete restricted flag if and only if

```math
d_1^2 a_1\lt d_2^2 a_2\lt\cdots\lt d_n^2 a_n.
```

Equality of adjacent projected slopes is not a split canonical stage.
The word "exactly" is essential: a problem asking for only some of
the prescribed stages to occur is different.

## 3. Global minimum and number of minimizers

Define g_1=1 and for successive i choose

```math
g_{i+1}=\left\lfloor g_i\sqrt{a_i/a_{i+1}}\right\rfloor+1.
```

This produces a feasible diagonal. For any feasible diagonal d,
inductively d_1 is at least g_1. If d_i is at least g_i, strict
feasibility implies d_(i+1) is strictly above the threshold for
g_i. Its positive integral value must therefore be at least
g_(i+1). The greedy diagonal is componentwise least, and since
all factors are positive, the index is minimized exactly when
the diagonal equals g. In particular:

```math
m_{\min}=\prod_{i=1}^{n}g_i.
```

The diagonal scaling of the adapted basis attains this minimum,
but other sublattices may also attain it. All HNFs with the same
optimal diagonal are minimizing sublattices, and all their
off-diagonal choices are independent. There are

```math
C_{\min}=\prod_{i=1}^{n}g_i^{n-i}
```

distinct minimizing sublattices of L, not necessarily different
isometry classes. More generally, for a given positive index m,
the count is a sum over ordered positive factor tuples with product m
satisfying the strict inequalities in Section 2; each tuple d
contributes the product of d_i to the powers n-i.

This also gives the rank-two minimum-index result of CXLVI:
a_1 is the squared primitive length and a_1 a_2 is the squared
ambient covolume. For rank one there is only one minimizing
sublattice, the original lattice. For the standard cubic rank-n
lattice with a prescribed coordinate flag, g_i=i, so the exact
minimum index is n!, not just an upper bound.

## 4. A nonorthogonal rank-three example

Use the identity adapted chart and the Gram

```math
G=\begin{pmatrix}4&2&0\cr2&2&1\cr0&1&2\end{pmatrix}.
```

Its cumulative squared covolumes are 1,4,4,4 (including rank zero);
the projected squared lengths are 4,1,1. Thus the optimal diagonal
is (1,3,4), with index 12 and projected squared lengths 4,9,16.
The three distinct minimizers have the HNF columns given by

```math
H_z=\begin{pmatrix}1&0&0\cr0&3&z\cr0&0&4\end{pmatrix},
\quad z=0,1,2.
```

No smaller-index sublattice has this prescribed complete canonical
flag. The code counts ordered factor tuples without enumerating all
off-diagonal entries, and the tests independently enumerate actual
HNF matrices and compare their projected determinant ratios.

```pycon
>>> from lattice_filtration_equations.complete_flag_control import worked_example, count_at_index, classify_sublattice
>>> c = worked_example()
>>> c.verify(), c.diagonal, c.index, c.minimum_count
(True, (1, 3, 4), 12, 3)
>>> tuple(int(x) for x in c.scaled_lengths)
(4, 9, 16)
>>> count_at_index(c.lattice,c.basis,11), count_at_index(c.lattice,c.basis,12)
(0, 3)
>>> classify_sublattice(c.lattice,c.basis,((1,0,0),(0,3,2),(0,0,4)))[2]
True

```

## 5. Realizing the minimum inside an agreement kernel

Let J embed a complete saturated agreement kernel K into L.
The full unimodular chart U from CXLII has the columns of J first.
Let B be the adapted column basis of the desired complete flag in K.
If z is the coefficient vector of K, the minimum-index diagonal
restriction asks that each component of the vector B^(-1) z be
divisible by its corresponding g_i. Extend the covectors to the
ambient chart using the first rank(K) rows of U^(-1). The resulting
integer coordinate map is surjective onto the product of the
cyclic residue groups, both on K and on L. Thus the ambient index
and the pulled-back kernel index equal the product of g_i. This
realizes the global minimum in K with an ambient restriction of the
same index. No smaller ambient index could work, since the quotient
of K by its intersection with the ambient restriction injects into
the ambient quotient (CXLV).

The implementation uses the CXLV independent congruence certificates,
checks equality with the constructed minimum-index sublattice via
column HNF, and retains the original restricted symbolic agreement.
The tests use a proper rank-three agreement kernel, not just an
unrestricted lattice. The output map's injectivity and norm are
separate questions.

```pycon
>>> from lattice_filtration_equations.agreement_filtration import reversal_example
>>> from lattice_filtration_equations.complete_flag_control import controlled_agreement_flag
>>> from lattice_filtration_equations.coupled_examples import units
>>> d = reversal_example((4,1,1,9),(0,0,0,1))
>>> b = tuple(d.kernel.coordinates(v) for v in units(4)[:3])
>>> f,a = controlled_agreement_flag(d,b)
>>> f.verify() and a.verify(), a.indices
(True, (12, 12, 12))

```

## 6. Scope and evidence

The mathematical proof applies in arbitrary finite rank with a
supplied complete saturated flag. The implementation is limited to
positive definite rational Grams of rank at most eight, the existing
CXLV congruence budgets for agreement realization, and bounded
factorization enumeration for the fixed-index count. The greedy
minimum calculation uses exact integer square roots and no HNF
enumeration. The certificate checks strict order, the predecessor
integer threshold, and the actual quotient metrics via the existing
rank-one flag certificate; it does not discover arbitrary flags.

Independent finite tests enumerate rank-three HNFs and calculate
leading determinants directly, check non-diagonal minimizers, rational
metric rescaling and adapted-chart invariance, rank-four cubic and
rank-one cases, and verify restricted symbolic/category equality.
The Lean model [ArithmeticGuards.lean](../lean/ArithmeticGuards.lean)
proves a local greedy-step lower bound from supplied integer-cleared
thresholds and the concrete arithmetic example. It does not formalize
the canonical-filtration theorem, HNF geometry, counting or Python.

This is a candidate paper theorem, not a novelty claim. A prescribed
partial flag with higher-rank quotients has additional semistability
constraints and is not solved by this argument. The next research
questions are exact control of partial flags and simultaneous index,
metric and transformation constraints.

Run `python -m lattice_filtration_equations.complete_flag_control`.

**Python source:** [complete_flag_control.py](../src/lattice_filtration_equations/complete_flag_control.py)
