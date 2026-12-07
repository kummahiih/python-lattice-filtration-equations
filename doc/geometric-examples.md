# Illustrated examples: turning and scaling lattices

Start with just one unit vector. Turn a copy and connect it to the original.
The same construction language gives square, triangular, rectangular and
cubic lattices.

![Four lattice point samples constructed with turning and scaling](images/geometric-lattices.svg)

Colored arrows show basis vectors. Pale segments are lattice grid guides,
not the directed category edges. The dots are finite coefficient-box
samples of the actual integral spans. The cubic lattice is shown in an
oblique projection, not as a two-dimensional lattice.

## Square, triangular and rectangular lattices

    >>> from sympy import pi
    >>> from lattice_filtration_equations import geometric_from_operator, geometric_lattice, t, s
    >>> _, _, C = geometric_from_operator(2)
    >>> a = C((1, 0))
    >>> square = geometric_lattice(a*t(a, pi/2))
    >>> triangle = geometric_lattice(a*t(a, pi/3))
    >>> rectangle = geometric_lattice(a*s(t(a, pi/2), 2))
    >>> square.determinant, triangle.determinant, rectangle.determinant
    (1, 3/4, 4)

The angle determines the direction of the second basis vector, while
scaling changes its length. The determinant here is the Gram determinant,
i.e. squared covolume, not the area itself.

## Cubic lattice

Use the same turning operation in two different coordinate planes.
Indices are one-based.

    >>> _, _, C3 = geometric_from_operator(3)
    >>> b = C3((1, 0, 0))
    >>> T = b*t(b, pi/2, plane=(1, 2))*t(b, pi/2, plane=(1, 3))
    >>> L = geometric_lattice(T)
    >>> L.rank, L.dimension, L.determinant
    (3, 3, 1)
    >>> len(list(L.points(1)))
    27

There is no dimension limit in the operations themselves. This example
only uses dimension three to make the result visible.

## Reproduce the figure

From the repository root, with the package installed:

```bash
python -m lattice_filtration_equations.geometric_examples --svg doc/images/geometric-lattices.svg
```

The SVG renderer uses Python's standard library. Existing SymPy
computations remain exact until the conversion of the finite point sample
to screen coordinates. No new plotting dependency is needed.

See [the geometric operations and separate simplifier](geometric-terms.md)
for the mathematical semantics and limitations.

**Python example source:** [`geometric_examples.py`](../src/lattice_filtration_equations/geometric_examples.py)
