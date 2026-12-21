# Factored metrics and symbolic lattice geometry

[Back to example categories](../../README.md#library-application-examples) · Chapters LXXVIII–LXXXII, CVIII, CXXXVI, CXL, CXLI and CXCVII.

78. [LXXVIII — Local quotients of factored lattices](../factored-lattice-d.md): Read a quotient from a factored block or graph without expanding unrelated rows. Run `python -m lattice_filtration_equations.factored_lattice`.

79. [LXXIX — Reusing a lattice factorization](../optimized-lattice-e.md): Keep unaffected blocks through determinant, repeated quotient and dual queries, and compare the ordinary rank-one and graph-local shortcuts.

80. [LXXX — Category equations as lazy lattice constructors](../lazy-lattice.md): Specify incidence lattices with symbolic destination cardinalities; query signed combinations, restrictions, and primitive line quotients without full matrices. The pair-feature shorthand and a minimum-cut proof give exact geometric consequences.
    Run `python -m lattice_filtration_equations.lazy_lattice_examples`.

81. [LXXXI — Lazy category products and implicitly constructed lattices](../symbolic-group-lattice.md): Symbolic generator groups, exact factored determinants, signed quotient metrics and shortest norms for complete bipartite and small group graphs.
    Run `python -m lattice_filtration_equations.symbolic_group_examples`.

82. [LXXXII — Exact lattice geometry through symbolic cuts and signed category equations](../symbolic-cuts.md): Exact group minimum cuts, signed-level and whole-group shortest-vector reductions beyond bipartiteness, compressed witnesses and full componentwise incidence-kernel quotients. Includes measured billion-rank constructions, independent reference searches and scoped Lean identities.
    Run `python -m lattice_filtration_equations.symbolic_group_examples`.

108. [CVIII — Simple symbolic shortest-path search](../symbolic-shortest-path.md): Exact geometric route length on a finite category-equation graph, with pictures and a separate optimality checker.
    Run `python -m lattice_filtration_equations.symbolic_shortest_path`.

136. [CXXXVI — Certified shortest-path methods](../shortest-path-benchmark.md): Canonical-stage heuristic and independent goal certificates. See [all shortest-path benchmark results and commands](../benchmarks.md#shortest-path-routing).

140. [CXL — Optional-factor products and their lattice invariants](../optional-factor-lattices.md): Study factor order, multiplicity, minimal representatives, Simon's congruence, square saturation, equal spectral polynomials with different canonical lattice filtrations, and rotation/shear degenerations.
     Run `python -m lattice_filtration_equations.optional_factor_examples`.

141. [CXLI — Efficiently testing Simon’s congruence with the lattice API](../simon-congruence.md): Compare the published general algorithm with the exact level-two API, paired incidence Grams, distinguishing subsequences and online lattice invariants.

197. [CXCVII — Can two observers see a third letter?](../word-origins.md) Turn the reports about a hidden letter into a lattice and generate category equations from its canonical filtration. Run [the example](../../src/lattice_filtration_equations/word_origins.py) with `python -m lattice_filtration_equations.word_origins`.

**Python example sources:** [`factored_lattice.py`](../../src/lattice_filtration_equations/factored_lattice.py) · [`lazy_lattice_examples.py`](../../src/lattice_filtration_equations/lazy_lattice_examples.py) · [`symbolic_group_examples.py`](../../src/lattice_filtration_equations/symbolic_group_examples.py) · [`symbolic_shortest_path.py`](../../src/lattice_filtration_equations/symbolic_shortest_path.py) · [`optional_factor_examples.py`](../../src/lattice_filtration_equations/optional_factor_examples.py)
