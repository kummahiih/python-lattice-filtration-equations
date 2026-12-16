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

[CLIX](matrix-gauss.md) computes the matrix corner and the finite normalization by triangular averaging. A complementary-minor pair gives a matched square with scalar one and a datum detecting the phase. The [source trace](theta-source-index.md#matrix-gauss-sums-and-the-residue-ring) identifies the actual squarefree triangle and the extra character data required there. The modulus 21 example gives opposite phases at odd ranks and identical operators at even ranks. The field and integer residue formulas have prior art. Return to the lattice by comparing the Smith factors, inverse denominators and metric filtrations of the normalization ideals.

[CLX](gauss-domains.md) connects phases II, IV and V. Local valuations give the full Smith profile of joint integral inputs for specified Gauss paths. Even isometric trace ideals with identical full theta series and the same individual step profiles can have an unbounded ratio of least denominators. Agreement modulo the coefficient lattice can exceed joint integrality. The example over three and seven quantifies this by a relative index of 729. [Classical precedents](theta-source-index.md#valuations-and-cyclotomic-symmetry) include the cyclotomic symmetry argument itself. Next handle trace characters of finite extension fields, with the phase checked separately from valuations.

[CLXI](nine-fourier.md) tests a quadratic residue field, its trace pairing, a norm-lifted character, and the degree-two lifting sign. The normalized valuation modulo integers retains only the restriction to base units. This defeats the proposed extension of the prime-field injectivity assertion. At matrix rank two, exponents 2 and 6 agree on all scalar frequencies. One changed diagonal entry separates them. The [next chain comparison](theta-source-index.md#a-gauge-bound-for-combinations-of-chains) is the arithmetic of jointly weighted sums of paths under an ultrametric gauge bound.

[CLXII](chain-gauge.md) compares step, path and sum bounds in fixed rational coordinates. The two gaps can grow independently. The largest local lattices for prefix, individual and sum integrality change even their shortest directions. The [three upstream uses](theta-source-index.md#three-applications-of-the-gauge-bound) involve point-dependent Weyl gauges and genuine level conditions. Next study which leading matrices and integral restrictions survive changes of lattice at intermediate nodes. Keep local basis changes separate from changes of the lattice itself.

**Publication ledger.** The code and collinear parity checks are established constructions. The specific covering number, the identification via Fourier tests and the integral Smith profiles are candidates for prior-art review only. Check finite projective geometry, flag covers, line codes and integral incidence modules before making any novelty claim. The rank 65 calculation still merits a conceptual proof.

For CLX the local maxima, extraction of elementary divisors and loss of unit information are consequences of standard ideal arithmetic. Treat the two families as worked obstructions to reconstruction. A further question is to characterize which embedded ideals can arise from paths with a fixed multiset of local characters and fixed norm. Compare cyclotomic ideal factorization, Stickelberger ideals and Gauss or Jacobi sums before treating any such classification as new.

[CLXIII](path-lattices.md) solves the free path and shared two-step problems for signed exponents at one prime. The shared minimum is the rounded maximum cycle mean when a cycle exists. At a feasible bound there is a greatest admissible sublattice of the fixed middle lattice. The strongest counterexample so far has two identity composites and an arbitrarily large common step cost. [Rank-one and cycle literature](theta-source-index.md#shared-lattices-and-rank-one-products) precludes treating the cycle idea itself as new. Compare the explicit sublattice and the finite word bound with prior work before making any novelty claim. A candidate for Phase VIII is the interaction of this index optimizer with a prescribed canonical metric flag. There is no reason yet to assume that the unconstrained optimizer realizes that flag.

[CLXIV](one-prime-flags.md) handles the first prescribed metric flag in Phase VIII. Inside the greatest compatible lattice in rank two, the exact relative optimum at one prime is the geometric minimum or its successor. It is unique. The proof combines [the published planar result and a local determinant test](theta-source-index.md#the-planar-line-with-local-constraints). The counterexample has total indices 9 and 12 and separates inclusion from invariance. A prime-power index restriction can rule out every realization. Record the combined constraint as a candidate for literature review, with no novelty assertion.

[CLXV](simultaneous-flags.md) handles finitely many local bounds on a shared plane. Gcd cancellation reduces any competitor to one retaining the primitive line generator with no larger index, strictly smaller for a nontrivial line multiplier. The optimum is unique. Counts at larger indices require the shear residues. The [gap comparison](theta-source-index.md#simultaneous-bounds-and-gaps) uses the classical Jacobsthal function. Two ternary Gauss divisions admit a prescribed line at every finite set of optimal step bounds, yet no single middle lattice works at every prime. The input domain, middle lattice and coefficient ideal are different requirements. Review the combined minimization and counting arguments against prior work before considering a manuscript.

[CLXVI](all-prime-flags.md) treats all primes with finitely supported signed integer limits. Rational matrix contents implement the simultaneous local inequalities. A single gcd and the geometric threshold decide existence of a prescribed line in a compatible plane. For two inverse ternary Gauss sums the smallest admissible scale is 27, while total index 25 first occurs at scale 225. The [ball-order comparison](theta-source-index.md#invariant-lattices-in-the-ternary-case) locates the established local structure. Before any claim of novelty, review algorithms for invariant lattices, integral representations of orders and prescribed slope flags. The cost here is an arithmetic bound on coordinate operators. A height inequality for actual theta chains remains a separate question.

[CLXVII](chain-minors.md) combines the pointwise cycle optima into one least rational scale when a cycle exists and there is no flag constraint. The prescribed ternary line destroys the divisibility minimum. A nonzero minor of a sum of paths measures five separate integer losses. The [source reading](theta-source-index.md#from-a-local-chain-bound-to-a-global-normalization) distinguishes the normalization in the upper bound from the separate lower-bound argument. Next model the latter with auxiliary columns, exact signed heights and common corrections. Treat the decomposition as an application of established facts.

[CLXVIII](auxiliary-heights.md) computes the least signed height of an eventually constant family of nonzero rationals and models the completed basis bound with rectangular injective maps. Separate minimization of scalar and volume factors can violate the inequality. A common selection at each prime restores it. The [source map](theta-source-index.md#signed-heights-and-completion) tracks the distinct obligations for actual auxiliary forms. Next examine the multiplicities and extra scalar in the chain volume ratio. This is an elementary reconstruction with a counterexample to a simplification. No independent publication claim is assigned.

[CLXIX](chain-volumes.md) computes the determinant on the actual successive images of a weighted path. It exposes rank loss, the primitive metric and the index of the image in its saturation. [CLXX](determinant-transfer.md) verifies a different comparison using traces of powers of separate Gram operators, an ordered product and a dimension power of a scalar. The [dependency map](theta-source-index.md#two-routes-to-the-chain-determinant) distinguishes equal individual spectra from equal joint multiplicities. Both chapters reconstruct standard identities and a rational model. The next arithmetic question is whether joint eigenspace projectors preserve the integral lattice, even with perfectly matched traces.

[CLXXI](joint-projectors.md) computes the largest domain where a rational joint splitting becomes integral. Equal joint multiplicities can leave different integral quotients. The [pinned source reading](theta-source-index.md#joint-labels-and-integral-splitting) separates projection, spanning and trace comparison. [CLXXII](cube-filtration.md) computes the partial Walsh domains, indices and successive quotients in a common basis. Symmetry forces each stage to be semistable in the standard metric. These are elementary deductions. Compare with integral representations, polynomial descriptions of Boolean functions and code lattices before assigning novelty.

[CLXXIII](reference-phase.md) tests a phase-sensitive Fourier measurement and a boundary problem. A known reference can distinguish a reflected weighted shell that every bare intensity misses. Identical exposed endpoints can hide different operations. The parity domain for an integral midpoint recurs. Keep the [physics comparison](theta-source-index.md#interference-and-boundaries) separate from the arithmetic theorems. Next investigate recovery of an integer-valued shell from selected phase samples, including unavoidable ambiguities and integral reconstruction costs.

[CLXXIV](port-lattices.md) and [CLXXV](two-ports.md) close the
boundary side question with the exact integral harmonic domain and
a sharp determinant construction. The two-terminal divisibility has
[prior art](theta-source-index.md#two-vertex-divisors).
[CLXXVI](boundary-theta.md) returns to phases II, IV and V. Even
the full uniform-mass response misses the embedded integral domain.
The resulting canonical filtrations can differ. Adding the domain
fixes the harmonic metric, but the complete energy series still needs
information about shifted fibers. This is a finite reconstruction
question. No physical holographic duality is inferred. Next test which
signed Fourier observations distinguish integer weights on a prescribed
shell and compute the image lattice of the measurements.

[CLXXVII](quarter-shell.md) gives the signed quarter-turn map, all
integral fibers and a sharp index formula. [CLXXVIII](shell-erasures.md)
separates exact recovery after one lost sample from retaining the
minimum image index. [CLXXIX](shell-images.md) classifies optimal
square images up to Euclidean isometry, counts their shells in all
degrees and proves semistability. [CLXXX](record-grams.md) realizes
the [classical rank-sixteen comparison](theta-source-index.md#binary-images-and-root-lattices)
in these coordinates. It meets the isospectral comparison objective
of Phase II and exhibits a four-vector coefficient on the shortest
shell. The proof of triple agreement here concerns only that shell.

[CLXXXI](shell-correction.md) characterizes correction of one unknown
substitution by two known erasures and supplies checkable outcomes.
[CLXXXII](shell-designs.md) reaches the sharp length for uniqueness
in every dimension. At four axes the six-reading optimum has worst
excess at least four, and the bound is attained. [CLXXXIII](integral-samples.md)
also preserves the least index after every pair of erasures. The
two signed channels meet the binary length bound subject to the
six-reading support minimum. [Classical inputs and limits](theta-source-index.md#correcting-one-reading).

Next study a known erasure together with an unknown substitution
elsewhere. Test the distance-four requirement in the signed channels,
including a possible odd-prime obstruction when lifting three check
columns. Keep the two objectives separate. Another open question is
the least worst excess at the shortest length beyond four axes.
