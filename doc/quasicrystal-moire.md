# CXX — Quasicrystal moiré with the geometric API

[Geometric terms](geometric-terms.md) · [Cut and project](quasicrystals.md) · [Periodic moiré comparison](moire-lattices.md)

![Eightfold cut-and-project patches with a rational relative rotation](images/quasicrystal-moire.svg)

The blue patch is the octagonal Ammann–Beenker model from LXXXVI.
The red patch is the same finite coefficient box, turned by an angle
whose cosine is 24/25 and sine is 7/25 (about 16.26 degrees).
The original four-dimensional integer points pass the exact octagonal
internal-window test before physical projection.

Each accepted point becomes a geometric Site labeled with its parent
coordinates. The original geometric turning operation retains the labels,
so a parent-neighbor guide can be drawn in each layer. The guides are
not an inferred tile decomposition or chemical bonds.

    >>> from lattice_filtration_equations.quasicrystal_moire import moire_terms, overlay_data
    >>> from lattice_filtration_equations.geometry import generator_labels
    >>> indices, original, rotated = moire_terms(1)
    >>> rotated.operand == original
    True
    >>> len(generator_labels(rotated)) == len(indices)
    True
    >>> rotated.kind
    't'

The module checks each transformed coordinate against the exact
rational rotation, not merely its length. Both layers are finite
point terms, not bases of a rank-two Euclidean lattice.

The displayed radius-four coefficient box has 329 sites per layer.
Dark-edged gold dots mark the 1 exact shared sites of those finite
patches. Exact overlap is computed by intersection of the expanded
quadratic-field coordinates. Pale gold marks are only visual near-site
pairs within five pixels in the final drawing. They are not additional
exact coincidences or a calculated optical interference intensity.

## Periodic versus quasiperiodic moiré

In CXIX two square lattices share a full-rank periodic coincidence
lattice. Here the physical plane is the projection of a rank-four
parent; the selected model set also depends on the internal window.
A finite overlay does not establish a periodic coincidence cell,
a physical lattice index, an infinite-set intersection density,
or a new canonical filtration.

The underlying cut-and-project membership and the geometric rotation
use exact arithmetic. Only the SVG drawing uses floating coordinates.
An independent quadratic-integer reference checks the shared-site
count, and CI checks that the renderer reproduces the committed figure.

Reproduce:

```bash
python -m lattice_filtration_equations.quasicrystal_moire --svg doc/images/quasicrystal-moire.svg
```

No new plotting dependencies or Lean claims. This is a geometric API
example, not an optical simulation.

**Python example source:** [`quasicrystal_moire.py`](../src/lattice_filtration_equations/quasicrystal_moire.py)
