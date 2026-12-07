# Incidence relations and equation deduction

[Back to example categories](../../README.md#library-application-examples) · Chapters XIII–XXI.

13. [XIII — Collective incidence and quotient derivations](../graph-relations.md): Start from genuine category terms, discover exact collective relations, check boundary-preserving rewrites against direct column grouping and construct a typed quotient.
    Run `python -m lattice_filtration_equations.graph_relations`.
14. [XIV — Deduction of missing category equations](../graph-completion.md): Reconstruct binary neighborhoods from exact Gram kernels and integer relations, including weighted carries, ambiguity and infeasibility. Distinguish constrained completion from equality rewriting.
    Run `python -m lattice_filtration_equations.graph_completion`.
15. [XV — Compositional deduction](../compositional-deduction.md): Construct a full adder, balanced chains, cyclic and residual deductions with replayable proofs and simultaneous controls.
    Run `python -m lattice_filtration_equations.deduction_examples`.
16. [XVI — Automatic premise discovery](../kernel-deduction.md): Discover compositional category-equation deductions by bounded sparse search in a supplied Gram kernel, with raw-basis, redundant-pool and simultaneous-decoding controls.
    Run `python -m lattice_filtration_equations.kernel_examples`.
17. [XVII — Adaptive premise selection](../adaptive-deduction.md): Choose certified kernel premises using currently observed neighborhoods and actual category-expression costs; compare against static and simultaneous controls.
    Run `python -m lattice_filtration_equations.adaptive_examples`.
18. [XVIII — Signed category formula synthesis](../formula-synthesis.md): Derive compact difference, complement and residual-update constructions and bounded formulas from certified binary premises; verify contextual repair and compare proof costs.
    Run `python -m lattice_filtration_equations.formula_examples`.
19. [XIX — Partially observed category equations](../masked-deduction.md): Propagate individual observed incidences and exact Gram cardinalities into restricted category constructions, distinguishing absence from missing information.
    Run `python -m lattice_filtration_equations.masked_examples`.
20. [XX — Off-diagonal overlap deductions](../overlap-deduction.md): Use certified Gram intersections as active category premises, retain product facts separately from bits, and compare against bit-only and independent full-Gram controls.
    Run `python -m lattice_filtration_equations.overlap_examples`.
21. [XXI — Projected overlap deductions](../projection-deduction.md): Project certified local kernel choices and product facts into tighter overlap bounds, deriving positive category incidences with replayable provenance and independent prefix controls.
    Run `python -m lattice_filtration_equations.projection_examples`.

**Python example sources:** [`graph_relations.py`](../../src/lattice_filtration_equations/graph_relations.py) · [`graph_completion.py`](../../src/lattice_filtration_equations/graph_completion.py) · [`deduction_examples.py`](../../src/lattice_filtration_equations/deduction_examples.py) · [`kernel_examples.py`](../../src/lattice_filtration_equations/kernel_examples.py) · [`adaptive_examples.py`](../../src/lattice_filtration_equations/adaptive_examples.py) · [`formula_examples.py`](../../src/lattice_filtration_equations/formula_examples.py) · [`masked_examples.py`](../../src/lattice_filtration_equations/masked_examples.py) · [`overlap_examples.py`](../../src/lattice_filtration_equations/overlap_examples.py) · [`projection_examples.py`](../../src/lattice_filtration_equations/projection_examples.py)
