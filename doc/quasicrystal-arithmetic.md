# CXXII — Arithmetic filtrations of quasicrystal parents

[CXXI: compatibility filtrations](arithmetic-filtration.md) · [LXXXVI: cut and project](quasicrystals.md) · [CXX: quasicrystal moiré](quasicrystal-moire.md)

![Five arithmetic stages of an octagonal quasicrystal, showing symmetry loss and recovery](images/quasicrystal-arithmetic.svg)

## 1. Filter the parent, not the physical plane

Keep the original octagonal cut-and-project scheme: the integer
parent Z⁴, its physical and internal projections, and the same closed
octagonal acceptance window. Add homogeneous prime-linear congruences
to the parent coordinates (a,b,c,d) before projecting.

| Stage | New condition | Parent index | Relative density | Rotation order | Canonical ranks |
| --- | --- | ---: | ---: | ---: | --- |
| K0 | None | 1 | 1 | 8 | 0, 4 |
| K1 | a+c even | 2 | 1/2 | 4 | 0, 2, 4 |
| K2 | b+d even | 4 | 1/4 | 8 | 0, 4 |
| K3 | a even | 8 | 1/8 | 4 | 0, 2, 4 |
| K4 | b even | 16 | 1/16 | 8 | 0, 4 |

The figure uses the same original coefficient box of radius five in
all panels. The accepted finite counts are 481, 245, 121, 57, 25.
Colored points survive the arithmetic and window constraints; pale
points were accepted by the original window but fail the current
arithmetic conditions. No chemical bonds or tile decomposition are
inferred.

    >>> from lattice_filtration_equations.quasicrystal_arithmetic import worked_example
    >>> c = worked_example()
    >>> c.indices, c.step_indices
    ((1, 2, 4, 8, 16), (2, 2, 2, 2))
    >>> c.verify()
    True
    >>> tuple(s.canonical_ranks for s in c.stages)
    ((0, 4), (0, 2, 4), (0, 4), (0, 2, 4), (0, 4))

## 2. Exact parent kernels, indices and density

For congruences row dot n ≡ 0 modulo p, the common kernel is the
dual of the integer lattice enlarged by the row vectors divided
by their primes. The existing CXVIII dual-Hermite construction
works in rank four without changing the rank-one/two rational
twist API. Each prime is validated and the existing common
modulus and index bounds apply. Consecutive HNF bases give an
integral inclusion; its index and squared covolume identity are
checked as in CXXI. The final kernel is independent of order.

Every finite-index sublattice of the original parent contains an
integer multiple of it. Consequently its internal projection is
still dense and the physical projection remains injective. The
window is unchanged and has boundary of measure zero. The regular
model-set density theorem applies to each new cut-and-project
scheme: the combined-space covolume is multiplied by the parent
index N, so the infinite model-set density is divided by N.
This does not require the auxiliary Euclidean parent metric to
be the combined-space projection metric.

    >>> tuple(s.lattice.det_squared for s in c.stages)
    (Fraction(1, 1), Fraction(4, 1), Fraction(16, 1), Fraction(64, 1), Fraction(256, 1))
    >>> tuple(s.density_ratio for s in c.stages)
    (Fraction(1, 1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16))

Finite coefficient-box counts need not equal these ratios. A
nonzero physical translation period is still excluded by
injectivity of both projections, internal density and boundedness
of the window, as in LXXXVI.

## 3. Rotation symmetry and canonical slopes

The original 45-degree physical turn is induced by the signed
cyclic parent rotation R(a,b,c,d) = (−d,a,b,c). The internal
octagon is invariant under the corresponding internal turn.
For a stage basis H the original rotation power R^j preserves
the entire kernel exactly when H⁻¹R^jH is integral. Its determinant
is a unit. The test checks all eight powers, rather than estimating
symmetry from a picture.

    >>> tuple(len(s.rotation_powers) for s in c.stages)
    (8, 4, 8, 4, 8)

When the 45-degree rotation survives, its conjugate on the kernel
is an integral isometry with the same irreducible characteristic
polynomial as in LXXXVI. Uniqueness of the canonical filtration
then excludes every proper rational canonical stage.

The other two example stages are orthogonal sums in the original
Euclidean parent metric. At K1 the constrained opposite pair has
orthogonal generators of squared length 2, while the other two
directions have squared length 1. At K3 the first pair has squared
length 4, while the second pair still has squared length 2.
Consequently their canonical ranks are 0,2,4. The implementation
detects orthogonal Gram components of size at most two and combines
their certified canonical slopes by the orthogonal-sum degree law
of LXXXVII, using exact rational power comparison. For other
nonorthogonal kernels without the irreducible-rotation certificate,
the slope profile is explicitly unknown.

    >>> c.stages[1].slope_profile, c.stages[3].slope_profile
    (((2, Fraction(1, 1)), (2, Fraction(4, 1))), ((2, Fraction(4, 1)), (2, Fraction(16, 1))))

The rotation orders refer specifically to the eight original
rotations, not a classification of all Euclidean isometries.
For the infinite centered model sets, the rotation test also
characterizes invariance under these eight rotations. If a rotation
does not preserve the kernel, a coset of the intersection of the
kernel with its inverse-rotated kernel lies outside the latter.
This coset has dense internal image (the intersection has finite
index), hence contains an accepted point whose rotation is not in
the original kernel. Physical injectivity prevents another parent
point from representing that rotated point.

## 4. Geometric API and reproduction

Each stage exposes its accepted points as an ordinary geometric
category term with exact physical coordinates and parent-index
site labels.

    >>> from lattice_filtration_equations.geometry import generator_labels
    >>> len(generator_labels(c.stages[2].as_term(1))) == len(tuple(c.stages[2].indices(1)))
    True

The tests use independent residue enumeration, all constraint
orders, and direct nested point comparisons. They also check
unknown-slope and redundant-constraint controls. Reproduce the
figure with:

```bash
python -m lattice_filtration_equations.quasicrystal_arithmetic --svg doc/images/quasicrystal-arithmetic.svg
```

This is a finite prime-linear congruence model on the octagonal
rank-four parent, not a general higher-rank twisted-lattice or
canonical-filtration solver, and not a GRH proof step. No new
dependencies or Lean claims.

**Python example source:** [`quasicrystal_arithmetic.py`](../src/lattice_filtration_equations/quasicrystal_arithmetic.py)
