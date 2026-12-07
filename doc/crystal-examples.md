# Illustrated crystal examples

![Caesium chloride and honeycomb carbon motifs](images/crystal-motifs.svg)

These are finite samples from symbolic infinite periodic objects. The
3D CsCl illustration selects the nine sites in a closed conventional
unit cell from a larger patch and shows them obliquely; the graphene
patch is planar. The pale cubic cell edges and honeycomb distance
guides are not automatically
generated category edges or chemical bonds.

## CsCl: labeled cubic motif

    >>> from lattice_filtration_equations.crystal_examples import examples
    >>> from lattice_filtration_equations import generator_labels
    >>> X, G = examples()
    >>> X.rank, X.dimension
    (3, 3)
    >>> X.periods
    ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    >>> len(generator_labels(X.patch_ranges(range(2), range(2), range(2))))
    16

The repeating motif has two labels, Cs at the origin and Cl at
(1/2, 1/2, 1/2), in fractional cubic-cell coordinates. Its construction is
described in [crystal operations](crystal-operations.md).

## Graphene: two sites in a triangular translation lattice

    >>> G.rank, G.dimension
    (2, 2)
    >>> G.periods
    ((sqrt(3), 0), (sqrt(3)/2, 3/2))
    >>> len(generator_labels(G.patch_ranges(range(3), range(3))))
    18

The motif is two carbon sites, one at the origin and one displaced by
(0, 1), with nearest-neighbor distance one. The unit of distance is
arbitrary, not an experimentally calibrated bond length.

## Reproduce the figure

```bash
python -m lattice_filtration_equations.crystal_examples --svg doc/images/crystal-motifs.svg
```

All motif coordinates and periodic operations are exact before screen
projection. The renderer uses only the Python standard library and
the existing SymPy dependency. This is a geometric illustration, not
a physical model of energy, stability, or chemical bonding.

**Python example source:** [`crystal_examples.py`](../src/lattice_filtration_equations/crystal_examples.py)
