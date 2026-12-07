# CXIX — Moiré patterns and exact coincidence lattices

[CXVII: arithmetic rotations](arithmetic-rotation.md) · [CXVIII: common kernels](arithmetic-deformation.md)

![Moiré overlay of the two exact square grids; gold dots are shared lattice sites](images/rational-moire.svg)

The blue and red square grids have identical unit spacing. Rotate
the red grid through the exact rational angle with cosine 399/401
and sine 40/401 (about 5.72 degrees). Their grid lines produce a
moiré pattern. The gold circles mark genuine shared vertices,
not arbitrary crossings of a blue and red line.

The physical coincidence lattice is ℤ² ∩ Tℤ².
Its short basis consists of (20,1) and (-1,20). These vectors
are perpendicular, each has squared length 401, and their
determinant is 401. The highlighted cell has area 401 and squared
covolume 160801. The two original grids still have unit covolume.

    >>> from lattice_filtration_equations.moire_example import moire_data, coincidence_points
    >>> r, common = moire_data()
    >>> r.index, common.index, r.image_level.kernel
    (401, 401, ((401, 20), (0, 1)))
    >>> r.model.twists[1].volume_squared
    Fraction(1, 1)
    >>> r.budget.budgets[0].loss
    1
    >>> (20, 1) in coincidence_points(r.image_level, 32)
    True

The illustration uses the physical image kernel, not the source
kernel: x-20y must be divisible by 401. The arithmetic deformation
constructor independently recovers the source kernel; the rotation
certificate maps it to the physical image. Both geometric terms
are constructed using the original turning API, and the Gram
and index–covolume certificates are replayed. The exact arithmetic
is used before any decimal conversion for drawing.

The moiré beat spacing of the two ideal families of corresponding
grid lines differs from the period of the exact coincidence lattice.

- **Visual beat spacing:** 1 / (2 sin(θ/2)) = √401 / 2 ≈ 10.012.
- **Coincidence lattice period:** √401 ≈ 20.025.

Here θ is the rotation angle. Both expressions are written in ordinary
Unicode text so they remain readable in clients that do not render LaTeX.
The visual beat and the exact lattice intersection are different objects.
The figure is a finite clipped coordinate view.

Reproduce the SVG:

```bash
python -m lattice_filtration_equations.moire_example --svg doc/images/rational-moire.svg
```

Tests compare every marked point against the two inverse-rotation
integer congruences and check reproduction of the committed SVG.
No plotting dependency is needed. This is a geometric and arithmetic
example, not an optical simulation or a new GRH proof.

**Python example source:** [`moire_example.py`](../src/lattice_filtration_equations/moire_example.py)
