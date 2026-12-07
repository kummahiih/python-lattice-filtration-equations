# CVII — Lightweight first-minimum certificates

[Back to README](../README.md#symbolic-shortest-vector-search) ·
[CVI benchmark](svp-benchmark.md)

The preceding benchmark found that full polygon synthesis and replay
are expensive relative to classical rank-two methods. Here we retain
the same signed proposals and replace the global lower-bound proof
with a direct rational certificate for the first minimum alone.
No exterior powers, adapted flag, determinant-window synthesis,
or higher successive minima are needed.

## Direct bound

Let delta be the positive rational quadratic content of the Gram G
(diagonals and twice off-diagonals). Every nonzero integral vector
has squared norm at least delta. If a positive rational t satisfies

```math
tI\preceq G,
```

then a nonzero integral vector is either a signed coordinate unit,
of squared length at least the minimum diagonal entry, or has
squared coordinate length at least two. Consequently

```math
\lambda_1^2\ge
\max\left(\delta,\ \delta\left\lceil
\frac{\min_i(G_{ii},2t)}{\delta}\right\rceil\right).
```

Here the minimum ranges over the diagonal entries and the common
number 2t. This is a sufficient bound, not a necessary characterization.
Given a proposed norm q, try only the scale
$t=\min(q,\min_iG_{ii})/2$ if the grid does not already attain q.
Use the existing exact Loewner checker. If the scale fails,
return the grid bound alone. A raw certificate consists of the
lattice, a nonzero integral vector, and an optional scale. Replay
checks the actual inequality and recomputes the bounds, not a
stored claim of exactness.

```pycon
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.lightweight_svp import first_minimum_certificate
>>> L = Lattice("shared", ((101,100),(100,101)))
>>> p = first_minimum_certificate(L,(1,-1))
>>> p.check()
(Fraction(2, 1), Fraction(2, 1))
>>> p.exact, p.verify()
(True, True)
>>> p.scale
Fraction(1, 1)

```

The unit vectors have squared length 101; all others have squared
coordinate norm at least two and G dominates I. The difference
attains two. The diagonal, oblique and hexagonal examples can
use the arithmetic grid without any PSD test.

```mermaid
flowchart TD
    A["Signed proposals + rational Gram"] --> B["Choose smallest proposal"]
    B --> C["Compute quadratic content"]
    C --> D{"Grid already attains proposal?"}
    D -->|Yes| E["Replay direct certificate"]
    D -->|No| F["Try one exact scaled identity inequality"]
    F --> E
    E --> G{"Global bound equals attained norm?"}
    G -->|Yes| H["Exact first minimum"]
    G -->|No| I["Verified interval only"]
```

## Matched timing and scope

CVI now includes a fifth method, lightweight. It receives exactly
the same signed equation as the full symbolic pipeline. The
existing baseline methods, seven cases, timing protocol, memory
tracing and negative control remain unchanged. The additional
instrumented module alias is counted. No speed threshold is a
unit assertion. The direct verifier supports rank 1–12, and the
illustrated proposal adapter retains rank 2–4. This is a bounded
pedagogical construction on ordinary rational lattices, not a
general SVP solver or an implementation of a cryptographic
reduction. The certificate may remain an interval even when the
candidate is shortest; no fallback is silently counted as success.

```bash
python -m lattice_filtration_equations.lightweight_svp
python -m lattice_filtration_equations.svp_benchmark --repeat 5
python -m unittest discover -s tests -p test_lightweight_svp.py -v
```

The previous full CVI run (Python 3.12, three repeats) measured
4.951 ms construction and 1.229 ms verification for the full
symbolic Shared-1000 example, versus 0.120 ms and 0.032 ms for
Gauss. These are historical CI observations, not the new method's
measurements. The new comparison is printed by CI; no new
runtime result is claimed until the logs can be inspected.
No dependencies or local Lean theorem were added. Printed
papers and browser-rendered Markdown were not independently inspected.

**Python example sources:** [`lightweight_svp.py`](../src/lattice_filtration_equations/lightweight_svp.py) · [`svp_benchmark.py`](../src/lattice_filtration_equations/svp_benchmark.py)
