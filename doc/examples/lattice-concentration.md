# Lattice cells and concentration

[Back to example categories](../../README.md#library-application-examples) · Chapters CXXIII–CXXVIII, CLIII–CLIV and CLXXXVII. See also [CCXVIII–CCXIX](#planar-cells-and-projected-quotients).

123. [CXXIII — Fundamental-cell concentration in orthogonal lattices](../cell-concentration.md): Exact fractional central and boundary-layer volumes of orthogonal Voronoi cells, dimension dependence, and independent volume and inclusion–exclusion controls.
     Run `python -m lattice_filtration_equations.cell_concentration`.

124. [CXXIV — Squared nearest-lattice-point distance concentration](../distance-moments.md): Exact uniform-cell distance moments, rational shell-probability bounds, dimension and anisotropy controls.
     Run `python -m lattice_filtration_equations.distance_moments`.

125. [CXXV — Exact discrete lattice vector shell counts](../shell-counts.md): Truncated theta-factor convolution, rational norm grids, closed balls, explicit resource budgets and independent enumeration controls.
     Run `python -m lattice_filtration_equations.shell_counts`.

126. [CXXVI — Exact packing and covering radii of orthogonal lattices](../packing-covering.md): Exact squared radii, replayable shortest-vector and covering-corner witnesses, independent controls, rank and rescaling laws.
     Run `python -m lattice_filtration_equations.packing_covering`.

127. [CXXVII — Quantization error and normalized second moments](../quantization.md): Exact rational-root normalized moments, physical cell integration, orthogonal anisotropy and uniform rescaling.
     Run `python -m lattice_filtration_equations.quantization`.

128. [CXXVIII — Distance concentration along canonical slope stages](../filtration-concentration.md): Exact canonical quotient moment shares, effective concentration rank and independent polygon and integration controls.
     Run `python -m lattice_filtration_equations.filtration_concentration`.

See the [active research plan](../continuation-prompt.md) for subsequent distance, shell, covering and quantization chapters.

**Python example sources:** [`cell_concentration.py`](../../src/lattice_filtration_equations/cell_concentration.py) · [`distance_moments.py`](../../src/lattice_filtration_equations/distance_moments.py) · [`shell_counts.py`](../../src/lattice_filtration_equations/shell_counts.py) · [`packing_covering.py`](../../src/lattice_filtration_equations/packing_covering.py) · [`quantization.py`](../../src/lattice_filtration_equations/quantization.py) · [`filtration_concentration.py`](../../src/lattice_filtration_equations/filtration_concentration.py)

153. [CLIII — Theta series of rational cosets](../theta-cosets.md). Exact shell enumeration in skew Gram charts, a parity decomposition and an equalizer line. Run [theta_cosets.py](../../src/lattice_filtration_equations/theta_cosets.py) with `python -m lattice_filtration_equations.theta_cosets`.

154. [CLIV — Theta series along a primitive sublattice](../theta-fibers.md). Shifted fibers, quotient geometry and the first coefficient detecting an obstruction to orthogonal splitting. Run [theta_fibers.py](../../src/lattice_filtration_equations/theta_fibers.py) with `python -m lattice_filtration_equations.theta_fibers`.

## Contact graphs and canonical filtrations

187. [CLXXXVII — Can a contact graph determine a canonical filtration?](../contact-graphs.md)
     Keep 22,904 contacts fixed while a rank-two stage appears. Then fix
     the parent lattice and account for a 64-contact difference between
     two marked subsets of its shell. Run
     [contact_graphs.py](../../src/lattice_filtration_equations/contact_graphs.py)
     with `python -m lattice_filtration_equations.contact_graphs`.

## Planar cells and projected quotients

218. [CCXVIII — What does a projected flag forget about its Voronoi cell?](../planar-voronoi.md)
     Compute exact facets, deep vertices and second moments for the
     four index-eight planes. Compare projected products and actual
     canonical stages. Run [planar_examples.py](../../src/lattice_filtration_equations/planar_examples.py)
     with `python -m lattice_filtration_equations.planar_examples`.
     See the [certificate](../../src/lattice_filtration_equations/planar_voronoi.py),
     [reference calculations](../../tests/test_planar_reference.py),
     [regressions](../../tests/test_planar_voronoi.py) and
     [Lean proofs](../../lean/README.md#ccxviii--planar-voronoi-cells).

219. [CCXIX — A canonical plane followed by a line](../planar-attachment.md)
     Compute exact overlaps, covering witnesses and moment corrections.
     Run [attachment_examples.py](../../src/lattice_filtration_equations/attachment_examples.py)
     with `python -m lattice_filtration_equations.attachment_examples`.
     See the [certificate](../../src/lattice_filtration_equations/planar_attachment.py),
     [3D reference](../../tests/test_attachment_reference.py),
     [extrema](../../tests/test_attachment_extrema.py) and
     [Lean proofs](../../lean/README.md#ccxix--planar-attachments).
