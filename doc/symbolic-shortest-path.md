# CVIII — Simple symbolic shortest-path search

[Back to README](../README.md#symbolic-shortest-path-search) · [Library application examples](examples/symbolic-lattice-geometry.md) · [Shortest-path benchmarks](benchmarks.md#shortest-path-routing)

A small, runnable example of using ordinary category equations to
specify allowed directed connections between named lattice points.
The search minimizes **total Euclidean length**, not the number of
edges, expression size or the sum of squared edge lengths.

## Example 1 — More steps, shorter distance

![A square lattice with a three-edge straight route of length 4 and a two-edge detour of length 2 sqrt(13).](images/shortest-path-detour.svg)

The green route takes three connections but has geometric length 4.
The orange route takes two connections and has length $2\sqrt{13}$.
Only the depicted directed edges are permitted. The graph expression
is a union of two routes:

```python
C("S") * C("A") * C("T") + C("S") * C("B") * C("C") * C("T")
```

In this example $G=I_2$. The five named points have integral coordinates.
The category equation determines the actual connections; the coordinate
assignment and Gram matrix determine the lengths separately.

```pycon
>>> from category_equations import from_operator
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.symbolic_shortest_path import SymbolicPathGraph, shortest_path
>>> _, _, C = from_operator(lambda a, b: None)
>>> term = C("S")*C("A")*C("T") + C("S")*C("B")*C("C")*C("T")
>>> L = Lattice("square", ((1, 0), (0, 1)))
>>> points = {"S": (0, 0), "A": (2, 3), "B": (1, 0), "C": (3, 0), "T": (4, 0)}
>>> graph = SymbolicPathGraph.from_term(L, points, term)
>>> result = shortest_path(graph, "S", "T")
>>> result.path
('S', 'B', 'C', 'T')
>>> result.length
4
>>> result.verify()
True

```

## Example 2 — Exact diagonal distance

![Two routes from (0,0) to (2,2), one through (2,0) of length 4, and the shorter diagonal via (1,1) of length 2 sqrt(2).](images/shortest-path-diagonal.svg)

```mermaid
flowchart LR
    S["S (0,0)"] -->|2| A["A (2,0)"]
    A -->|2| T["T (2,2)"]
    S -->|sqrt 2| B["B (1,1)"]
    B -->|sqrt 2| T
    linkStyle 2,3 stroke:#15803d,stroke-width:3px
```

```pycon
>>> from lattice_filtration_equations.symbolic_shortest_path import examples
>>> result = shortest_path(examples()[1], "S", "T")
>>> result.path
('S', 'B', 'T')
>>> result.length
2*sqrt(2)
>>> result.verify()
True

```

## Search process

```mermaid
flowchart TD
    A["Category equation + points + Gram"] --> B["Freeze actual directed edges"]
    B --> C["Assign squared edge lengths"]
    C --> D["Dijkstra: exact radical-sum comparison"]
    D --> E["Select least tentative distance"]
    E --> F["Relax outgoing permitted edges"]
    F --> G{"More reachable vertices?"}
    G -->|Yes| E
    G -->|No| H["Build route witnesses"]
    H --> I["Verify all edge inequalities"]
    I --> J["Shortest route or unreachable goal"]
```

For coefficient points x,y in the supplied basis, each edge length is

```math
w(x,y)=\sqrt{(y-x)^{\mathsf T}G(y-x)}.
```

For a route P the objective is the sum of these lengths:

```math
\ell(P)=\sum_{(x,y)\in P}w(x,y).
```

Squaring individual lengths and then adding would be a different
optimization problem. For instance, a direct route from (0,0) to
(3,0) has length 3, while the route via (1,1) has length
$\sqrt{2}+\sqrt{5}$, which is larger. The sum of squared edge lengths
would incorrectly prefer the latter (7 rather than 9). A dedicated
unit test checks this distinction. Dijkstra uses exact comparisons of sums of
square roots: group rationally proportional radicals to detect
equality, then enclose a nonzero difference with dyadic rational
intervals. Distinct rational square classes have linearly independent
square roots over the rationals. A precision-budget failure raises an
exception rather than guessing an order. SymPy supplies the readable
symbolic expression for the result, not the comparison rule.

The separate verifier checks a feasible witness route for each
reachable node, with source distance zero, and every directed
edge inequality $d(v)\le d(u)+w(u,v)$. Telescoping along any
route proves the recorded distances are lower bounds; the witnesses
attain them. Reachable labels are closed under outgoing edges,
so an absent goal is certified unreachable. No missing edge is
implicitly added, and graph addition remains union, not arithmetic
addition of weights.

The [Lean path model](../lean/CertifiedShortestPath.lean) proves
finite-walk lower bounds and unreachable closure under supplied
ordered additive cost laws. It does not formalize the radical
comparator or Python execution. Certificate replay requires immutable
witness records and a valid comparison budget, including on an
edgeless graph.

## Run and test

```bash
python -m lattice_filtration_equations.symbolic_shortest_path
python -m unittest discover -s tests -p test_symbolic_shortest_path.py -v
```

The unit suite exercises both illustrated routes, an independent
simple-path enumeration, irrational comparisons and equality,
precision rejection, cycles, unreachable and identical endpoints,
invalid inputs, tampered proof records, the CLI example and the
SVG picture data. The ordinary full unit discovery command also
runs these tests; the example is included in existing CI.

Scope: finite directed graphs, at most 128 distinct named points,
4096 supplied edges, rank 1 through 8, and a bounded radical
comparison budget. This is a simple lattice-routing application,
not the paper's SVP/CVP problem or its quantum algorithm.
A direct edge, if permitted, is already shortest by the triangle
inequality. The search makes no claim about routes outside the
specified finite graph or asymptotic speedup.

**Python example source:** [`symbolic_shortest_path.py`](../src/lattice_filtration_equations/symbolic_shortest_path.py)
