# Can a lattice filtration improve channel pruning?

**Pauli Rikula · 1 January 2027 · [certXiv:2701.00007v1](https://certxiv.org/abs/certxiv:2701.00007v1)** · [Chapter CCXXVIII](../../doc/neural-compression.md)

[Journal PDF](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf) · [Cite this article](https://certxiv.org/cite/certxiv:2701.00007v1.bib) · [TCB-0 replay](https://certxiv.org/objects/verifications/job-f9d866b177b5/RHQDIYPEEDHOICEASQ73BXN75O/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence)

The [verification repository](https://github.com/kummahiih/guarded-lattice-pruning-lean) hosts the publication files.
The [version checked by certXiv](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58) contains the self-contained
paper, Lean proofs and both experiments.
Pages 4 and 7 give five algorithms. Page 6 shows why knowing the full
polygon still leaves the pruning decision open. Page 9 bounds the cost
of both dense schedules. Page 12 traces the scalar experiment.

[PDF mirror](https://raw.githubusercontent.com/kummahiih/guarded-lattice-pruning-lean/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1.pdf) · [TeX](https://raw.githubusercontent.com/kummahiih/guarded-lattice-pruning-lean/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1.tex) · [Paper references](https://raw.githubusercontent.com/kummahiih/guarded-lattice-pruning-lean/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1.bib) · [Claim mappings](https://raw.githubusercontent.com/kummahiih/guarded-lattice-pruning-lean/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1-claims.json) · [Zenodo ZIP](https://raw.githubusercontent.com/kummahiih/guarded-lattice-pruning-lean/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1-zenodo.zip) · [Checksums](https://raw.githubusercontent.com/kummahiih/guarded-lattice-pruning-lean/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1-SHA256SUMS.txt)

## What does the filtration contribute?

The flag proposes deletions that the score order misses. Proposition 4
keeps the lattice, every exposed stage and all four distinct singleton
scores fixed. Changing the sign of one output weight reverses the better
choice. Only the comparison of the two refitted losses decides.

The **segment guard** switches between the orders at common prefix sets.
The **two-pass guard** allows any switch that keeps the sets nested.
Among paths limited to the two proposed masks per rank and no worse
than the score order at every rank, one path attains every available
gain. Theorem 5 proves this and Algorithm 5 computes it. A strictly
greedy baseline precludes all changes, even with other masks available.

The [replay](reachability.py) checks 7,199 synthetic comparison patterns
and a three-column case in which the two-pass guard lowers the rank-two
loss from 23 to 38/9. In the stored grouped and scalar fits, the only
safe sequence was the score path. Four of the five grouped runs have
a calibration win at rank 11. None can be used in a safe path. This
reanalysis uses the archived calibration losses without fresh inference.

For the specified dense operations, Theorem 8 proves matching upper
and lower bounds covering setup, enumeration, ranking, both loss
curves, the guard and each requested fit. The bounds depend on the sum
of the retained widths exported. They exclude indexing, memory traffic,
Boolean control, bit complexity and elapsed time.

## What happened on a pretrained network?

[Grouped measurements](results.json) · [Scalar measurements](scalar.json) · [Offline consistency tests](../../tests/test_pretrained_pruning.py)

We deleted whole output maps of the last convolution in the frozen
[ONNX Model Zoo MNIST-8 CNN](https://github.com/onnx/models/tree/c5cae0f1942c8d7727372c7b1f6b485aa39e4421/validated/vision/classification/mnist).
Each map contributes 16 inputs to the final classifier. Every method
uses the same refit of the surviving classifier weights with fixed bias.
Each cell gives mean squared logit error / top-1 accuracy, averaged over
five separate fits on the same 10,000 held-out images. The original
model scored 98.90%.

| Maps removed | Grouped coordinate flag | Guard | Static refitted score | Recomputed greedy |
| --- | --- | --- | --- | --- |
| 4 of 16 | 10.508 / 98.684% | 6.212 / 98.820% | 6.212 / 98.820% | 6.212 / 98.820% |
| 8 of 16 | 29.946 / 98.248% | 20.935 / 98.380% | 20.935 / 98.380% | 20.994 / 98.370% |
| 12 of 16 | 96.838 / 94.920% | 82.413 / 95.518% | 82.413 / 95.518% | 75.909 / 95.948% |

The guard rejected all nine proposed segments. The flag had larger
mean logit error at all 15 interior budgets. Restricting to the 40
interior exposed stages across fits gives 36 losses and four ties.
This controls for the arbitrary within-stage order. At eight deletions
the paired error difference was +9.011 with standard error 0.204.
At ten deletions accuracy favored the flag despite higher logit error.
A single model and one held-out split cannot establish any general
ranking of methods.

- [experiment.py](experiment.py) refits with an input moment plus an
  isotropic penalty on weight changes. The coefficient is 0.0001 times
  the mean diagonal. Feature 48 (zero-based) vanished in the second
  block of 4,096 training images. The five blocks are disjoint, starting
  at image zero. Test images and labels enter after the fits are fixed.
- The flag minimizes half log determinant on unions of complete groups,
  using each classifier column norm as its scale. It enumerates 65,536
  masks, keeps rank minima, checks every chord against the lower hull
  and breaks within-stage ties by label. The manuscript derives the
  exponential cost, a linear bound on stack comparisons and a cheaper
  sweep for evaluating a **given** order. The experiment checks the sweep
  against all 510 direct refits. No runtime speedup is inferred.
- `score` sorts one-group removal losses with refitting, once.
  `greedy` repeats the comparison conditional on deletions so far.
  `magnitude` and `unrefitted` rank by weight size and uncompensated
  error. The latter also gets a refit for evaluation.
- [scalar.py](scalar.py) runs the existing exact rational algorithm on
  eight first-layer maps and checks all 256 masks for a local objective
  on the first calibration block. The binary64 moment is converted
  exactly. Stacking the kernel offsets omits cross-site terms. With
  four deletions the flag improved local loss and final accuracy but
  increased final logit error. The oracle optimizes only the local loss.

## Reproduce the measurements

For offline checks, run the following from the project root. Only the
standard library and the checkout are required. These tests check the
recorded paths, comparisons, fold summaries, archive and claim passages.
Only a fresh inference run can check the individual test predictions.

```bash
python -I -S -B paper/neural-pruning/reachability.py
python -m unittest discover -s tests -p 'test_pretrained_pruning.py' -v
```

For a fresh run, use a separate environment. We used CPython 3.12.16 and
NumPy 2.3.5 on Linux. Only the scalar experiment needs the project
installed. The scripts reject unexpected SHA-256 digests before reading
the six weight tensors, the published reference example or the IDX data.
The model reader supports this single pinned artifact.

```bash
python -m venv .venv-pruning
. .venv-pruning/bin/activate
python -m pip install --only-binary=:all: numpy==2.3.5
python -m pip install .
cd paper/neural-pruning
data=$(mktemp -d)
revision=c5cae0f1942c8d7727372c7b1f6b485aa39e4421
root=https://media.githubusercontent.com/media/onnx/models/$revision/validated/vision/classification/mnist/model
curl -fL "$root/mnist-8.onnx" -o "$data/mnist-8.onnx"
curl -fL "$root/mnist-8.tar.gz" -o "$data/sample.tar.gz"
for name in train-images-idx3-ubyte.gz t10k-images-idx3-ubyte.gz t10k-labels-idx1-ubyte.gz
do
  curl -fL "https://storage.googleapis.com/cvdf-datasets/mnist/$name" -o "$data/$name"
done
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python experiment.py "$data" --out "$data/results.json"
python scalar.py "$data" --out "$data/scalar.json"
```

Compare `budgets[r][method]` in the two grouped reports. Loss is the
mean over images of the sum of ten squared logit differences. Accuracy
and disagreement with the original model are percentages. For each
metric `fold_sd` measures variation over the five calibrations.
`minus_score` uses paired differences on each image. Its `image_se`
uses the standard deviation of the 10,000 within-image averages divided
by 100. The two entries in `train` are regularized and raw calibration
loss. Orders and stage membership are in `calibrations`. Floating-point
results may vary with BLAS and hardware. Data and weights stay outside Git.

The post-fit `design_comparison` entries report the smallest and largest
generalized eigenvalues of the test moment relative to the regularized
calibration moment. Their ratios range from 12.81 to 140.72. This makes
the uniform bound in [Theorem 6, p. 8](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf#page=8)
too loose to explain the observed equality.
These are floating-point diagnostics on the two samples. They play no role
in selecting or fitting models.

## Proof replay

[Standalone replay](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58/proof) · [43 claim mappings](https://github.com/kummahiih/guarded-lattice-pruning-lean/blob/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1-claims.json) · [Proof guide](../../lean/README.md#grouped-pruning)

The local archive is a small regression fixture for this checkout.
To test the fixture, start
in this directory and unpack into a fresh location. With Lean
4.34.0 installed the project needs no external libraries.

```bash
dest=$(mktemp -d)
unzip -q guarded-pruning-lean.zip -d "$dest"
cd "$dest/proof"
lake build
lake env leanchecker -v
lake env lean Claims.lean
lake env lean Audit.lean
```

[package.py](package.py) rebuilds the ZIP from an explicit list of
sources. It checks claim passages, their dependency order and bibliography
keys. The Lean audit checks theorem dependencies including private
declarations. The accepted foundational axioms are propositional
extensionality, classical choice and quotient soundness.

## Published edition

The local TeX source uses a shorter BibTeX filename. Rebuild here
with a TeX distribution including PGFPlots.

```bash
pdflatex -halt-on-error guarded-pruning.tex
bibtex guarded-pruning
pdflatex -halt-on-error guarded-pruning.tex
pdflatex -halt-on-error guarded-pruning.tex
```

certXiv awarded **TCB-0** for the [Lean 4.34.0 replay](https://certxiv.org/objects/verifications/job-f9d866b177b5/RHQDIYPEEDHOICEASQ73BXN75O/report.json)
at [`866414764a239ce77de14ea8d86f237bea8d4f58`](https://github.com/kummahiih/guarded-lattice-pruning-lean/commit/866414764a239ce77de14ea8d86f237bea8d4f58).
The [edition evidence](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence) records 58 declaration checks,
including the 43 named in the author’s claim map.

The conditional transfer theorem requires a uniform quadratic comparison
of designs. We make no such assumption about MNIST. The identification
of the pivot sum with log covolume is proved in prose. Python execution,
floating-point decisions, experimental findings and timings are outside
the Lean proofs.

The [citation audit](https://certxiv.org/audit) matched 12 of 13
references, with no mismatches. The ONNX model card has no registry
match. We checked it manually against the pinned model revision, hashes
and example.
