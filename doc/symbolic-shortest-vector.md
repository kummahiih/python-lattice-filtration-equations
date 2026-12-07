# Simple symbolic shortest-vector search (paper-aligned)

[Back to README](../README.md#symbolic-shortest-vector-search) ·
[Compare shortest-path routing](symbolic-shortest-path.md)

The paper's [pinned Euclidean definitions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean)
define SVP with approximation factor gamma relative to the first
successive minimum. This tutorial illustrates the exact case
(gamma equals one), on tiny classical rational lattices. It minimizes
the length of one nonzero vector, not the length of a walk:

```math
\lambda_1(L)^2=\min_{z\in\mathbb Z^n,\ z\ne0}z^{\mathsf T}Gz.
```

## Example 1 — Geometric cancellation

![Oblique Euclidean lattice: basis vectors a=(2,1), b=(2,2), and their difference (0,-1).](images/shortest-vector-oblique.svg)

The actual Euclidean basis vectors are a=(2,1), b=(2,2).
Their Gram is

```math
G=\begin{pmatrix}5&6\cr6&8\end{pmatrix}.
```

The category equation describes three *proposals*. A connection
from a signed basis label to a candidate label contributes the
corresponding signed unit coefficient. Graph union still means
union of connections; the vector addition is a separate explicitly
defined interpretation. Repeated edges do not increase coefficients.

```mermaid
flowchart LR
    A["+a"] --> U["a"]
    B["+b"] --> V["b"]
    A --> W["difference"]
    N["-b"] --> W
```

```pycon
>>> from category_equations import from_operator
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.symbolic_shortest_vector import symbolic_shortest_vector
>>> _, _, C = from_operator(lambda a,b: None)
>>> term = C("+a")*C("a") + C("+b")*C("b") + C("+a","-b")*C("difference")
>>> L = Lattice("oblique", ((5,6),(6,8)))
>>> result = symbolic_shortest_vector(L, ("a","b"), term)
>>> result.candidates
(('a', (1, 0)), ('b', (0, 1)), ('difference', (1, -1)))
>>> result.vector
(1, -1)
>>> result.squared_length
Fraction(1, 1)
>>> result.check()
(Fraction(1, 1), Fraction(1, 1))
>>> result.exact, result.verify()
(True, True)

```

The candidate lengths squared are 5, 8 and 1. The certificate
establishes a global lower bound of 1, not merely a minimum over
three proposals. In this example one can also see optimality
directly: every vector has integral Euclidean coordinates, so a
nonzero vector has squared length at least 1.

## Example 2 — Hexagonal norm grid

![Hexagonal basis with a, b and a-b all of length sqrt(2).](images/shortest-vector-hexagonal.svg)

For Gram entries 2 on the diagonal and 1 off diagonal, the very
same symbolic expression gives three vectors of squared norm 2.
The quadratic content is 2, so every nonzero squared lattice norm
is a positive even integer. The arithmetic refinement closes the
global lower bound and all three proposals attain it.

```pycon
>>> H = Lattice("hexagonal", ((2,1),(1,2)))
>>> result = symbolic_shortest_vector(H, ("a","b"), term)
>>> result.check()
(Fraction(2, 1), Fraction(2, 1))
>>> result.exact
True

```

Ties use the lexicographically first candidate label; uniqueness is
not claimed.

## Process: proposal versus global certificate

```mermaid
flowchart TD
    A["Signed category equation"] --> B["Freeze candidate vectors"]
    B --> C["Evaluate exact squared Gram norms"]
    C --> D["Choose least proposal"]
    A --> E["Gram and candidate suggestions"]
    E --> F["Synthesize integral-form and polygon proof"]
    F --> G["Replay and round global lower bound"]
    D --> H{"Global lower equals proposal length?"}
    G --> H
    H -->|Yes| I["Exact SVP witness"]
    H -->|No| J["Certified interval only"]
```

The verifier replays the raw CIV/CV geometric evidence. It does not
assume the symbolic proposal set contains a shortest vector.
For instance omitting the difference candidate from the oblique
example gives a proposal upper bound 5 and a global lower bound 1.
Even though the underlying synthesis may know a better upper
bound, the tutorial deliberately reports the chosen proposal's
length. A verified interval is not a verified exact solution.

```pycon
>>> incomplete = C("+a")*C("a") + C("+b")*C("b")
>>> result = symbolic_shortest_vector(L, ("a","b"), incomplete)
>>> result.check()
(Fraction(1, 1), Fraction(5, 1))
>>> result.exact, result.verify()
(False, True)

```

## Run and test

```bash
python -m lattice_filtration_equations.symbolic_shortest_vector
python -m unittest discover -s tests -p test_symbolic_shortest_vector.py -v
```

The ordinary unit suite independently compares the examples with
CII exact small-rank minima, checks picture data, invalid and
incomplete proposals, proof tampering and CLI output. Rank 2–4,
at most 128 proposals, 1024 frozen edges, and the existing
certificate budgets apply. This is a pedagogical signed-unit
proposal interpreter and a sufficient exact certificate,
not a general SVP algorithm or a reproduction of the paper's
quantum method. No new dependency or local Lean theorem is claimed.

**Python example source:** [`symbolic_shortest_vector.py`](../src/lattice_filtration_equations/symbolic_shortest_vector.py)
