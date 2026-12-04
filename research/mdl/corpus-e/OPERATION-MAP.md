# Operation map for the optimized comparison

The question is not whether one hand-picked determinant calculation gets
shorter. Which operations already used by the proofs can be derived
from a retained factorization, and which still require separate evidence?
The optimized conventional and graph-from-D corpora will answer the
same judgments from the same factored inputs. A–D are unchanged.

The register below covers all six [D targets](../corpus-d/PROTOCOL.md).
Related A–C IDs are lookup pointers to the accepted proof records,
not newly available premises. “Candidate” does not mean that a shortcut
has been proved or works better than its conventional counterpart.
The [occurrence crosswalk](occurrences.json) records the exact accepted
target IDs and covers every D target. A reference can be a prerequisite
or analogue, not evidence that the earlier proof performs the new step.

| Operation | Occurrence | What the factor or graph can give | Evidence still needed | Factored conventional competitor |
| --- | --- | --- | --- | --- |
| Repeat, overlay, restrict | D entry, private block, bridge, sign | Keep copies indexed; restrict before expansion; a new feature identifies touched rows | Typed label identities, matching coefficients, and disjoint edge sets or an explicit rule for collisions | Symbolic direct sum, sparse update, coordinate masks |
| Compose row and feature data | D entry, sign; A images and quotient landing; C weak-filtration composition | Restrict the weighted row meet to common features; use a typed path without repeating the resulting composite | Actual payloads and their multiplication/sum; equal endpoints do not identify maps | Factor access, sparse dot product, named typed composites |
| Certify orthogonal blocks | D block, bridge, sign | Absence of cross features certifies zero cross terms; a local bridge suggests which blocks merge | Signed overlap may cancel; only nonzero metric entries force a coordinate merge | Block-diagonal Gram test with exact local updates |
| Restrict, count rank, check saturation | D blocks and query; A additivity and Euclidean bridge | A named subset gives a coordinate span and its representable rank; formal restriction copies only that block | Coordinate bases freely complement their span; not a certificate of saturation for arbitrary generator maps | Projection and inclusion in a given basis |
| Form the projected quotient | D quotient and query; A additivity/images; B quotient-piece bounds | A single eliminated row touches only rows with a nonzero pairing; untouched blocks stay factored | Positive pivot and orthogonal projection (Schur subtraction), including new cross terms | Blockwise Schur complement and sparse outer product |
| Compose projected quotients | D supplies the one-step premise; new two-step control; C composes supplied weak filtrations, not Schur complements | Keep the elimination sequence symbolic; carry only the affected blocks forward | Nested coordinate spans and actual orthogonal projections; recheck fill and ensure denominators stay positive | Quotient-in-stages lemma or successive Schur complements |
| Multiply or update Gram determinants | A pseudo-basis degree/additivity; B threshold and intersection determinant; D has no determinant targets | Reduce to independent blocks; after a single bridge retain all untouched determinant factors | Certified orthogonality (not just named blocks), normalized determinant convention and verified active block formula | Direct-sum determinant and rank-one determinant lemma |
| Derive quotient determinant, covolume and slope | A degree/slope and additivity; B determinant bounds; C flag-line degree | Reuse the block factorization and positive pivots without recomputing a full Gram | Positive determinant, saturation, the square root for covolume, rank normalization, real Euclidean convention versus Arakelov data | Schur determinant ratio, blockwise volume product, rank-weighted slopes |
| Dualize and reverse | A duality and chain characterization | Inversion preserves a verified block decomposition | Must identify the metric dual and invert actual blocks; reversing graph edges alone is not duality | Blockwise inverse in the dual basis |
| Tensor, exterior power, place weighting | A tensor/exterior and degree; C Weyl weights, products and norm bounds | Product and subset selectors can name repeated choices without enumeration | Correct tensor metrics, wedge signs, integral or ideal factors, place weights and norm proof | Kronecker or compound identities and combinatorial counts |
| Detect thresholds, order, and semistability | A threshold/characterization and polygon; B successive thresholds; C weighted flags/slopes | Graph routing can select candidates or component tests | Strictness, norm and slope inequalities, semistability, optimization or existence theorems do not follow from incidence alone | Inequalities and ordinary filtration/optimization lemmas |

## Bound the first matched experiment

Use the complete D family: its private repeated blocks, one bridge and
both signed copies, for the same allowed rank and regularizer. Reprove
all six D judgments on both sides; do not require either side to retain
D's exact wording or to name an already deduced object twice. Add these
judgments because they are downstream of the mapped local operations,
not because their scores are known:

1. Coordinate rank, saturation and the orthogonal-sum certificate for
   each family. Apply one certificate to restriction and to the
   unaffected part of a projection.
2. Whole Gram determinant, covolume and mean degree per rank for all
   families. The single bridge must use its affected part or an
   equally factored rank-one update. Track positive covolume and the
   real Euclidean degree convention instead of importing place data.
3. Full projected-quotient determinant after eliminating the named
   row and determinant of its two-row restriction; distinguish
   the two determinants and compare with the unchanged principal
   restriction as a negative control.
4. Two-stage projection by coordinate rows and its determinant
   factors, checked against eliminating their span at once. For
   every family eliminate b_0 then a_1, and query the projected
   metric on a_0 and b_1. Include the bridge-induced fill and same
   support signed cancellation cases.
5. The dual determinant and untouched-block decomposition in the
   coordinate dual basis of each original family.

Tensor/exterior, arbitrary generator saturation, general semistability,
Arakelov ideals, and optimization over flags are mapped but outside
this first pair: they require additional constructors or hypotheses
not supplied by D. This does not claim that they offer no useful
optimization. Do not select only the proof records that improve.

## Matched optimization and accounting

Write a baseline-independent specification of each judgment before
optimizing. Share and charge standard determinant and quotient
identities if both lanes use them; justify them or state the exact
common background explicitly. Allow each side one newly named reusable
composition/locality lemma, plus direct rewriting and references to
existing paid results. Allow each side one full proof rewrite and
one correctness review before the freeze, asking exactly what
deduction the new lemma replaces. The ordinary side may use the
same factor information and may derive its own sharp block shortcut.

Charge the factored input, abbreviation/interface, any new hypotheses
or certificates, the shared lemma once, and each actual use. Do not
also charge an expanded matrix unless the proof genuinely needs it.
Use the same canonical bit encoder as A–D and keep fixed-input
proof counts distinct from evaluator materialization, if measured.
This is a bounded empirical comparison of two presentations, not
a global minimum or an exhaustive hunt for optimizations. Freeze the
entire paired packet and review checks before measuring either side.
