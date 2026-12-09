# CL — Exact higher-rank stability certificates

[Existence proof](stable-sublattice-existence.md) · [Block optimization](block-flag-control.md) · [Paper roadmap](arithmetic-flag-control-roadmap.md)

The preceding proof establishes that every prescribed saturated flag is
realizable by a finite-index restriction. This chapter provides two
different computational tools for the remaining semistability question:
a sufficient root-lattice certificate and a complete budgeted decision
procedure. The latter is not yet integrated into the CXLIX block solver.

## 1. Sufficient certificate and exact construction

Let G be the Gram matrix of a rank-n Euclidean lattice and put
T = I + J (the Gram of A_n). The preceding existence note proves
that every integral rank-k sublattice in the root metric has squared
covolume at least k+1, by Cauchy–Binet and the sum-zero minor argument.

Suppose a positive rational c satisfies the Loewner comparison
and the following strict inequalities:

```math
cT\preceq G,\qquad
c^{kn}(k+1)^n\gt(\det G)^k,\quad 1\le k\lt n.
```

Restricting the form inequality to any independent integral generators
and applying determinant monotonicity proves strict stability.
The checker reuses the XCVII exact positive-semidefinite form
comparison (including zero pivots). Failure of this sufficient
certificate says nothing by itself about semistability.

To construct an integral witness, use exact rational LDL transpose
factorizations G = L D L^T and T = U E U^T, where D and E are
positive diagonal matrices. The real matrix

```math
C=L^{-T}\mathrm{diag}(\sqrt{E_{ii}/D_{ii}})U^T
```

has C^T G C = T. Approximate each positive square root from below
by its dyadic truncation. For a positive rational ratio x and
precision b this is the integer square root of the floor of
2^(2b) x, divided by 2^b. All computations are rational, including
the multiplication and common-denominator clearing. If C_b is the
resulting rational matrix and t clears its denominators, H = t C_b
is integral. The new Gram is H^T G H.

Choose a rational epsilon in (0,1) by the finite margin inequalities
in the existence note. Test the sufficient certificate on the new
Gram with c = t^2 (1-epsilon)^2. The convergence C_b -> C and the
strict margin guarantee success at sufficiently high precision:
the normalized Grams converge to T, the lower comparison holds
eventually, and the strict determinant inequalities have a positive
margin at T. The implemented loop has an explicit precision cap.
If it succeeds, the independent certificate checks the actual
integral isometric inclusion and the squared index identity.
The construction is not an index minimization method.

```pycon
>>> from lattice_filtration_equations.stability_certificates import root_gram, certify_root_stability, stable_restriction
>>> from lattice_filtration_equations.transformations import Lattice
>>> certify_root_stability(Lattice("A4",root_gram(4)),1).verify()
True
>>> l = Lattice("oblique",((4,2,0),(2,2,1),(0,1,2)))
>>> c = stable_restriction(l)
>>> c.verify(), c.inclusion.source.det_squared == c.index**2*l.det_squared
(True, True)

```

## 2. A complete bounded decision via exterior coordinates

For a fixed grade k, with 1 <= k < n, let C_k(G) be the compound
Gram matrix in the lexicographic increasing-support basis of the
k-th exterior power. Its entries are the k-by-k minors of G.
An integral rank-k sublattice with a row basis has a wedge vector
of integer minors w; its squared covolume is the quadratic form
Q_k(w) = w^T C_k(G) w. Write D = det G.

A violation of strict stability, including a tie, can occur only
when

```math
Q_k(w)^n\le D^k.
```

It suffices to consider saturated sublattices: replacing a
sublattice by its saturation divides its covolume by the finite
index. Every saturated rank-k sublattice has a primitive
(gcd-one) exterior vector because its basis extends to an
integral unimodular basis.

Let B = C_k(G)^(-1). Cauchy–Schwarz in the compound metric gives
w_j^2 <= Q_k(w) B_jj. Thus every possible violation lies inside
the finite box with radii

```math
R_j=\left\lfloor(D^k B_{jj}^n)^{1/(2n)}\right\rfloor.
```

The checker computes these integer roots by exact comparisons.
The inverse compound metric is C_k(G^(-1)), so only its diagonal
minors are needed for the box. All norm comparisons are cleared
to integer powers. The sign of the first nonzero exterior
coordinate eliminates duplication by opposite orientation.

## 3. Decomposability and recovery of actual sublattices

A primitive integral exterior vector need not be decomposable.
For a nonzero k-vector w, construct the linear map

```math
v\longmapsto v\wedge w.
```

Its coefficient matrix is integral: in an increasing support
of size k+1 the column for the entry in position i is the
coordinate of the support with that entry omitted, with sign
(-1)^i. A nonzero k-vector is decomposable if and only if
this map has a k-dimensional kernel. One direction is
immediate for a wedge of independent generators. For the other,
extend k independent kernel vectors to a rational basis; in
that basis every nonzero wedge term must contain each of
the k kernel vectors (wedging with each basis vector separately
would otherwise give a nonzero term). Hence w is a scalar
multiple of their wedge.

CXLII computes the full saturated integral kernel of this map.
When the rank is k, its primitive exterior vector spans the
same rational line as w. Both have gcd one, so they agree up to
sign. The implementation checks this recovery using the actual
integer basis, and recomputes its Gram determinant directly.
In particular a nondecomposable short exterior vector cannot
be mistaken for a destabilizing sublattice.

The search examines every eligible primitive vector in the
finite boxes for every proper grade. A strict violation gives
an explicit saturated sublattice witness and the result
"unstable". If no strict violation occurs but equality occurs,
the result is "semistable" (not strictly stable), with a tie
witness. Otherwise it is "strictly_stable". Rank one is
vacuously strictly stable.

The certificate is replayable; a negative witness is also
checked through the actual saturated kernel and the direct
Gram determinant. A budget exception is not a classification.

```pycon
>>> from lattice_filtration_equations.stability_certificates import decide_stability, primitive_exterior_kernel
>>> l = Lattice("A4",root_gram(4))
>>> primitive_exterior_kernel(l,2,(1,0,0,0,0,1)) is None
True
>>> decide_stability(l).status
'strictly_stable'
>>> cube = Lattice("Z3",((1,0,0),(0,1,0),(0,0,1)))
>>> decide_stability(cube).status
'semistable'

```

## 4. A genuinely middle-rank obstruction

Take the rank-four orthogonal sum with Gram blocks H and (5/4)H,
where H is the A_2 Gram with diagonal 2 and off-diagonal 1.
The squared ambient covolume is 225/16. The shortest squared
length is 2, so the fourth power of the squared shortest length
is 16, strictly greater than 225/16: no line destabilizes.

The dual shortest squared length is 8/15. Its fourth power
exceeds the dual determinant 16/225, so there is also no
destabilizing hyperplane. This uses the usual reciprocal
covolume relation for primitive annihilator sublattices.
But the first A_2 plane has determinant 3, and

```math
3^4\lt(225/16)^2.
```

The lattice is unstable solely at the middle proper rank.
A shortest-vector test in the primal and dual lattices would
miss this instability.

```pycon
>>> from lattice_filtration_equations.stability_certificates import middle_rank_example
>>> r = decide_stability(middle_rank_example())
>>> r.verify(), r.status, r.witness.grade, int(r.witness.det_squared)
(True, 'unstable', 2, 3)

```

## 5. Evidence and limits

The mathematical decision argument is finite in every dimension.
The implemented scope is exact rational Gram matrices in ranks
one through eight, with explicit candidate-box and compound-entry
budgets. The counts recorded are the full reserved boxes, even
if a strict witness ends enumeration early. The number of
exterior coordinates grows binomially; this deliberately simple
complete procedure can be very expensive. No complexity
improvement or general flag discovery claim is made.

Independent tests use rank-two canonical reduction and
direct rank-four compound minors, the bivector Plucker relation,
and independent finite coordinate bounds. They verify the
middle-rank obstruction in all proper grades, strict and tied
cases, root bounds including the semidefinite boundary, actual
integer kernel coordinate recovery, rational rounding,
malformed certificates and budget failures.
The Lean additions in [ArithmeticGuards.lean](../lean/ArithmeticGuards.lean)
check monotone cleared powers and exclusion of coordinates
outside a supplied necessary bound. The root-minor argument,
compound metric, decomposability characterization, determinant
monotonicity, enumeration completeness and Python execution
remain external mathematical/computational obligations.

Next integrate the complete bounded decision with the block-HNF
optimizer, preserving the width-one/two optimized paths. The
root certificate may accept stable witnesses quickly, but must
never be used to reject a candidate for which it fails.
No priority claim is made; classical exterior geometry,
primitive sublattice theory and slope criteria are reused.

Run `python -m lattice_filtration_equations.stability_certificates`.

**Python source:** [stability_certificates.py](../src/lattice_filtration_equations/stability_certificates.py)
