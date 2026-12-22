# Category equations and their roots

[Read the paper](category-equations.pdf) · [Chapter CCIV](../../doc/category-equation-roots.md) · [LaTeX source](category-equations.tex) · [Paper index](../README.md)

A collection draft for review. The six versioned articles supply the problems. Chapters CXCVIII–CCIII supply the selection equations used in the comparisons. The article identifiers and archive DOIs are on the final page. The draft has no publication identifier.

## Build and replay

From this directory, build with a standard TeX Live installation including the Palatino and Latin Modern fonts, TikZ and pdfLaTeX. The references are in the source.

```bash
pdflatex -halt-on-error category-equations.tex
pdflatex -halt-on-error category-equations.tex
python -I -S -B root_replay.py
python -I -S -B replay.py
```

The two replays use only Python 3.10+ and its standard library. [root_replay.py](root_replay.py) compares direct majority closure and residual cycles, verifies the two-block example at 169 and checks the translated site sets. [replay.py](replay.py) checks determinant observations and the word, flag, walk, jump and spacing calculations.

For the real operators, [install the parent project](../../README.md#install-and-run) and run these commands from its root.

```bash
python paper/category-equations/api_roots.py
python -m doctest doc/category-equation-roots.md doc/component-roots.md
python -m unittest discover -s tests -p test_category_collection.py -v
lake build LatticeFiltration.SelectionFibers LatticeFiltration.ContextDeterminants
```

[api_roots.py](api_roots.py) constructs a fixed term on a connector. It uses one feasible assignment and the eligible incidences to build the equation. It reports an explicit forced root when cycles overlap. The [CCV compiler](../../doc/component-roots.md) finds the switches by strong components. The independent replay still enumerates simple cycles for comparison. The [Lean scope](../../lean/README.md#cciv--category-equations-and-their-roots) is limited to the stated models. The sieve-specific classification and the first cutoffs have written proofs.
