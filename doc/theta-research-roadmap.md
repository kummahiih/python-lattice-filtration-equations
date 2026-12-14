# Category equations, theta lifts and arithmetic correspondences

The organizing question is which equality a diagram certifies and on which domain. Work in the lattice repository unless a graph operation is independently reusable. [Continuation checkpoint](theta-continuation-prompt.md) · [Sources](theta-source-index.md).

| Phase | Result to seek and acceptance criterion |
| --- | --- |
| I. Audit | Pin sources and compare definitions and proof bodies. Separate original archive, shorter GRH edition, local Lean and Python. Expand the [initial source map](theta-source-index.md) as each edge is used. |
| II. Theta series | Exact shells, cosets, orthogonal products, weighted series, inclusion and filtration stages. Prove identities coefficientwise. Compare an isospectral pair with an all-degree proof. |
| III. Typed maps | Extend existing typed evaluation only where necessary. Specify rational-map endpoints and the integral subdomain before certifying composition, tensors or direct sums. |
| IV. Equalizers | Certify final-path equalizers, congruences, simultaneous restrictions and induced metrics. Compare pullback, postcomposition, duality and tensor operations, including failures. |
| V. Finite kernels | Start with finite weighted sums over named sets. Check product measures, stabilizers, common denominator, valuations and rank against independent enumeration. Read an actual finite matched-data square before proposing a translation. |
| VI. Theta correspondence | Build from finite Fourier transforms to the Weil action and dual pairs. For each local/global example identify representation, intertwining, convergence and normalization hypotheses. |
| VII. GRH chains | Trace one edge, square, chain expansion, multiplicities and two determinant bounds back to source declarations. Record exactly where height and auxiliary forms enter. |
| VIII. Independent work | Test whether inverse filtration optimization adds content after restriction to the final equalizer. Compare existing fixed-metric theorem and prior literature. Maintain a ledger of candidate statements and failed conjectures. |
| IX. Applications | Consider spectral or coincidence-lattice questions only with quantitative examples. Any proposed quantum advantage requires an input model, accuracy, cost and classical baseline. |

## Agreement and its limits

For parallel homomorphisms from a finite-rank lattice to a torsion-free abelian group, write $D=P-Q$. The inclusion of $\ker D$ is an equalizer among abelian groups: any map $h$ with $Ph=Qh$ has image in the kernel and factors uniquely by the same elementwise assignment. For integral matrices its induced metric also gives this universal property in the local category with arbitrary integral linear maps. The zero object must be allowed to cover a trivial kernel; the Python Lattice class requires positive rank.

If $ax$ lies in the kernel for nonzero integer $a$, then $aD(x)=0$, hence $D(x)=0$. Thus the kernel is saturated. If agreement holds on an index-$m$ subgroup, then $mx$ belongs to that subgroup for every $x$ and global equality follows. A proper exact equalizer therefore has smaller rank. Rational matrices into a common rational vector space have the same property on a specified integral source; clearing a common nonzero denominator preserves exact kernels. Modulo $m$ the conclusion changes: the identity and zero on the integers agree on precisely $m\mathbb Z$ for $m\ge2$. Clearing denominators inside a congruence requires a separate modulus calculation.

Precomposing pulls the equalizer back. Postcomposing with $T$ replaces $\ker D$ by $D^{-1}(\ker T)$ and may enlarge it, even to the full lattice if $T=0$. Stacking every intermediate guard can therefore lose agreement by cancellation. Distinguish exact equality on a sublattice, equality modulo an integer, isometry of image lattices and equality after applying theta or another invariant. For instance the identity and negation have isometric images and the same squared norms everywhere, but agree exactly only at zero.

## Open mathematical and publication ledger

The coset and equalizer facts above are classical, with direct proofs and finite regression examples. The parity chart has a standalone local Lean proof. There is no novelty claim. A candidate for review is whether specified theta information on successive equalizer stages constrains the minimizers of the published flag problem beyond their ranks and determinants. First seek counterexamples among equal-volume inequivalent forms. Preserve unsuccessful examples and the source of each obstruction. A publishable claim needs an all-input theorem, prior-art comparison, proof, independently reproducible checks and referee-style objections before a manuscript or submission.

CLIV completes the primitive-coordinate fiber identity and unshifted first-discrepancy calculation in [Theta fibers](theta-fibers.md). The [finite square](theta-source-index.md) provides the first exact matched-test example for Phase V. The continuation checkpoint specifies the next weighted-composition increment.

Phase V now has exact composition on finite measured sets, primitive denominator witnesses, and comparisons with the existing congruence and saturated kernel certificates. [CLV](weighted-kernels.md) and its [three-block square](theta-square-blocks.md) give the worked cases. CLV also computes integrality throughout a chain and shows the gap from endpoint integrality can be arbitrarily large. Next construct an actual finite groupoid span and verify its weak-pullback normalization.

[CLVI](action-spans.md) constructs and composes spans for elementary abelian two-group actions with explicit middle isomorphisms. The example detects a lost stabilizer factor and shows that equal evaluated matrices can come from inequivalent apices. The chapter also verifies a nonabelian double-coset cardinality and the rank-one finite flag Hecke relation. Next inspect the primitive-character hypotheses for the pinned Fourier square.

The [boundary Fourier square](theta-fourier-boundary.md) settles the binary obstruction and a ternary zero-block case. The [positive-block ternary square](ternary-fourier.md) now connects phases IV–VI with the finite step of VII. It classifies the 130 signed plane coordinates, isolates nine visible coordinates, and computes the exact and modular kernels of those evaluations. The inverse of the raw Gauss scalar has integral-source index 27. Equality for every datum in a single chart fails to imply the matched-test square. The next chapter examines changes of chart and the intersection of their exact and modular tests. Keep the arithmetic filtration by congruence distinct from a metric canonical filtration.

[CLVIII](ternary-charts.md) proves a minimum of 18 charts for exact recovery, identifies the six-dimensional ternary Grassmann code as the compact obstruction modulo three, and gives integral bases for the full simultaneous kernels. Coordinate permutations miss 84 planes. The [chain source trace](theta-source-index.md#where-the-fourier-square-enters-the-chain) shows that the finite scalar is only one part of the actual exchange factor. Its second block has size at least 15.

**Publication ledger.** The code and collinear parity checks are established constructions. The specific covering number, the identification via Fourier tests and the integral Smith profiles are candidates for prior-art review only. Check finite projective geometry, flag covers, line codes and integral incidence modules before making any novelty claim. The rank 65 calculation still merits a conceptual proof.
