# Categorical foundations and equation solving

[Back to example categories](../../README.md#library-application-examples) · Chapters XXII–XXIX and [later applications](#subtraction-and-roots).

22. [XXII — Categorical foundations](../categorical-foundations.md): Prove a balanced ordinary fragment is an ordered monoid, realize a strict monoidal refinement category and a typed Karoubi subcategory, and identify an exact Gram functor on relabelings and its limits.
    Run `python -m lattice_filtration_equations.categorical_examples`.
23. [XXIII — Idempotents and categorical completion](../categorical-completion.md): Classify all balanced idempotents and their isomorphisms, characterize splitting, identify the nonpassing Karoubi category with edge-set cospans up to equivalence, and establish a categorical product criterion.
    Run `python -m lattice_filtration_equations.completion_categories_examples`.
24. [XXIV — Passing arrows and adjunctions](../passing-categories.md): Describe all Karoubi hom-sets, characterize the nonpassing factorization ideal and exact partial reflection/coreflection domains, and exhibit tensor and edge-functor obstructions.
    Run `python -m lattice_filtration_equations.passing_categories_examples`.

25. [XXV — Hom lattices and zero completions](../hom-enrichment.md): Derive canonical dependency posets, finite distributive hom lattices, join enrichment, explicit meet and absorption obstructions, free quantaloid completion and the separate ideal quotients.
    Run `python -m lattice_filtration_equations.hom_enrichment_examples`.

26. [XXVI — Categorical residuation](../residuation.md): Solve typed compositional inequalities directly by allowed boundary and edge bits; characterize exact factors by output-cover clauses, and derive products of principal ideals with actual category terms.
    Run `python -m lattice_filtration_equations.residuation_examples`.

27. [XXVII — Simultaneous category equations](../simultaneous-equations.md): Intersect fixed-factor residual caps, characterize greatest simultaneous solutions by their coordinate projections, derive maximal solutions by increasing sweeps, and compile coupled products to generator conflicts and exact covers.
    Run `python -m lattice_filtration_equations.simultaneous_equations_examples`.

28. [XXVIII — Repeated variables and exact equations](../exact-equations.md): Derive square root intervals and repeated-variable conflicts, compile shared exact equations into dependency/cover constraints, and verify bounded complete search and incomparable minimal solutions.
    Run `python -m lattice_filtration_equations.exact_equations_examples`.

29. [XXIX — Square closure and safe substitution](../square-closure.md): Derive cross-term defects, the greatest nucleus domain containing passing endomorphisms, and a canonical root quotient; exhibit a metric and contextual obstruction.
    Run `python -m lattice_filtration_equations.square_closure_examples`.

**Python example sources:** [`categorical_examples.py`](../../src/lattice_filtration_equations/categorical_examples.py) · [`completion_categories_examples.py`](../../src/lattice_filtration_equations/completion_categories_examples.py) · [`passing_categories_examples.py`](../../src/lattice_filtration_equations/passing_categories_examples.py) · [`hom_enrichment_examples.py`](../../src/lattice_filtration_equations/hom_enrichment_examples.py) · [`residuation_examples.py`](../../src/lattice_filtration_equations/residuation_examples.py) · [`simultaneous_equations_examples.py`](../../src/lattice_filtration_equations/simultaneous_equations_examples.py) · [`exact_equations_examples.py`](../../src/lattice_filtration_equations/exact_equations_examples.py) · [`square_closure_examples.py`](../../src/lattice_filtration_equations/square_closure_examples.py)

## Paper companion on random walks

[The divisibility network](../divisibility-walk.md) has two exact constructions using category stars and inclusions of coordinate sublattices. Compare its canonical filtration with the filters of multiples and recover weighted probabilities. Run [divisibility_walk.py](../../src/lattice_filtration_equations/divisibility_walk.py) with `python -m lattice_filtration_equations.divisibility_walk`.

[Minimizing the walk equation](../divisibility-minimum.md) uses the unit block of successive canonical filtrations and exact rectangle covers. Run [divisibility_minimum.py](../../src/lattice_filtration_equations/divisibility_minimum.py) with `python -m lattice_filtration_equations.divisibility_minimum`.

## Kernel and Fourier examples

155. [CLV — Finite weighted kernels and arithmetic domains](../weighted-kernels.md). Compare normalization on orbits, certify rational operators, and distinguish exact agreement from integral output. Run [weighted_kernels.py](../../src/lattice_filtration_equations/weighted_kernels.py) with `python -m lattice_filtration_equations.weighted_kernels`.

156. [CLVI — Finite action-groupoid spans](../action-spans.md). Construct weak pullbacks, compare their orbit and stabilizer counts with weighted matrix composition, and exhibit inequivalent apices with identical evaluation. Run [action_spans.py](../../src/lattice_filtration_equations/action_spans.py) with `python -m lattice_filtration_equations.action_spans`.

157. [CLVII — Ternary Fourier square and agreement domains](../ternary-fourier.md). Compare all matched tests with a fixed Fourier chart, recover the exact phase and certify the congruence domains before and after normalization. Run [ternary_fourier.py](../../src/lattice_filtration_equations/ternary_fourier.py) with `python -m lattice_filtration_equations.ternary_fourier`.

158. [CLVIII — Fourier charts and simultaneous recovery](../ternary-charts.md). Prove the minimum of 18 charts, find the six modular obstructions and construct full bases for the congruence domains. Run [ternary_charts.py](../../src/lattice_filtration_equations/ternary_charts.py) with `python -m lattice_filtration_equations.ternary_charts`.

159. [CLIX — Matrix Gauss sums](../matrix-gauss.md). Separate the triangular and rectangular counts, check two small matrix ranks exhaustively, and see an additive phase error disappear at even rank. Run [matrix_gauss.py](../../src/lattice_filtration_equations/matrix_gauss.py) with `python -m lattice_filtration_equations.matrix_gauss`.

160. [CLX — Integral domains of Gauss paths](../gauss-domains.md). Compute simultaneous integral inputs, distinguish them from agreement modulo a lattice, and compare isometric ideals with different denominators. Run [gauss_domains.py](../../src/lattice_filtration_equations/gauss_domains.py) with `python -m lattice_filtration_equations.gauss_domains`.

161. [CLXI — A residue field with nine elements](../nine-fourier.md). Compare trace and norm lifts with a split ring, compute digit weights and see why a single changed diagonal entry can separate scalar responses. Run [nine_fourier.py](../../src/lattice_filtration_equations/nine_fourier.py) with `python -m lattice_filtration_equations.nine_fourier`.

162. [CLXII — Sharp bounds for weighted chains](../chain-gauge.md). Compare cancellation within products and between summands, compute the three local input lattices and follow the change in shortest direction. Run [chain_gauge.py](../../src/lattice_filtration_equations/chain_gauge.py) with `python -m lattice_filtration_equations.chain_gauge`.

163. [CLXIII — Choosing one lattice for several paths](../path-lattices.md). Two identical composites can force a positive common step bound. Compute the optimal exponent, the largest feasible sublattice of the middle plane, and its index as the bound varies. Run [path_lattices.py](../../src/lattice_filtration_equations/path_lattices.py) with `python -m lattice_filtration_equations.path_lattices`.

164. [CLXIV — A prescribed canonical line at one prime](../one-prime-flags.md). Compare the geometric minimum with the least index that keeps the step bound, and see why a restriction to prime-power indices can prevent existence. Run [one_prime_flags.py](../../src/lattice_filtration_equations/one_prime_flags.py) with `python -m lattice_filtration_equations.one_prime_flags`.

165. [CLXV — One canonical line with simultaneous prime constraints](../simultaneous-flags.md). Find the unique optimum, count other realizations by local residues and compare finite sets of primes with all primes for two ternary Gauss normalizations. Run [simultaneous_flags.py](../../src/lattice_filtration_equations/simultaneous_flags.py) with `python -m lattice_filtration_equations.simultaneous_flags`.

166. [CLXVI — A finite test for bounds at every prime](../all-prime-flags.md). Decide whether a full middle lattice exists, then test a prescribed planar line by one gcd. Compare the smallest scale with the smallest attainable index for the ternary Gauss example. Run [all_prime_flags.py](../../src/lattice_filtration_equations/all_prime_flags.py) with `python -m lattice_filtration_equations.all_prime_flags`.

167. [CLXVII — What a nonzero minor sees in a chain](../chain-minors.md). Attain the shared optimum at all primes, then split the determinant estimate into five integer factors. Run [chain_minors.py](../../src/lattice_filtration_equations/chain_minors.py) with `python -m lattice_filtration_equations.chain_minors`.

168. [CLXVIII — Signed heights and auxiliary columns](../auxiliary-heights.md). Complete a rational basis, compute the common correction index, and see why two separately optimal height factors can give a false bound. Run [auxiliary_heights.py](../../src/lattice_filtration_equations/auxiliary_heights.py) with `python -m lattice_filtration_equations.auxiliary_heights`.

169. [CLXIX — Volume on successive images](../chain-volumes.md). Follow the mean and contrast through a two-point transform. Separate lattice content from metric volume for rectangular paths. Run [chain_volumes.py](../../src/lattice_filtration_equations/chain_volumes.py) with `python -m lattice_filtration_equations.chain_volumes`.

170. [CLXX — Traces and determinant transfer](../determinant-transfer.md). Check trace multiplicities, the ordered Gram identity and the scalar correction in the height of a ratio. Run [determinant_transfer.py](../../src/lattice_filtration_equations/determinant_transfer.py) with `python -m lattice_filtration_equations.determinant_transfer`.

171. [CLXXI — Joint projectors on integer inputs](../joint-projectors.md). Compare a swap and a sign change with identical spectra and different integral splittings. Run [joint_projectors.py](../../src/lattice_filtration_equations/joint_projectors.py) with `python -m lattice_filtration_equations.joint_projectors`.

172. [CLXXII — Partial averages on the Boolean cube](../cube-filtration.md). Compute all depths in one basis and distinguish arithmetic restrictions from the canonical chain. Run [cube_filtration.py](../../src/lattice_filtration_equations/cube_filtration.py) with `python -m lattice_filtration_equations.cube_filtration`.

173. [CLXXIII — What does the detector keep?](../reference-phase.md) Compare two circuits with the same interfaces and test boundary recovery. Run [reference_phase.py](../../src/lattice_filtration_equations/reference_phase.py) with `python -m lattice_filtration_equations.reference_phase`.

## Boundary values and integer lattices

174. [CLXXIV — Which integer boundaries have an integer interior?](../port-lattices.md) Recover harmonic states, test paired erasures and compare five finite groups. Run [port_lattices.py](../../src/lattice_filtration_equations/port_lattices.py) with `python -m lattice_filtration_equations.port_lattices`.

175. [CLXXV — The least interior determinant for a two-port law](../two-ports.md) Compose currents and potentials and realize the minimum for a specified conductance and period. Run [two_ports.py](../../src/lattice_filtration_equations/two_ports.py) with `python -m lattice_filtration_equations.two_ports`.

176. [CLXXVI — Can the boundary determine the lattice?](../boundary-theta.md) Compare harmonic filtrations for identical responses and recover the full energy counts from shifted theta series. Run [boundary_theta.py](../../src/lattice_filtration_equations/boundary_theta.py) with `python -m lattice_filtration_equations.boundary_theta`.

## Signed Fourier samples and record lattices

177. [CLXXVII — How many Fourier readings recover a weighted shell?](../quarter-shell.md) Recover signed weights, certify a full kernel and test which records can occur. Run [quarter_shell.py](../../src/lattice_filtration_equations/quarter_shell.py) with `python -m lattice_filtration_equations.quarter_shell`.

178. [CLXXVIII — Losing one Fourier reading](../shell-erasures.md) Construct shortest schedules for a known erasure and determine the exact divisibility cost. Run [shell_erasures.py](../../src/lattice_filtration_equations/shell_erasures.py) with `python -m lattice_filtration_equations.shell_erasures`.

179. [CLXXIX — Four Fourier samples and the eight-dimensional root lattice](../shell-images.md) Classify the optimal square images, derive their theta series and test semistability. Run [shell_images.py](../../src/lattice_filtration_equations/shell_images.py) with `python -m lattice_filtration_equations.shell_images`.

180. [CLXXX — Which measurements distinguish two rank-sixteen lattices?](../record-grams.md) Prove equality of the ordinary theta series and locate the first distinction among shortest-vector Gram distributions. Run [record_grams.py](../../src/lattice_filtration_equations/record_grams.py) with `python -m lattice_filtration_equations.record_grams`.

181. [CLXXXI — Which Fourier reading was corrupted?](../shell-correction.md) Verify a repair, conflicting inputs or a proof of impossibility. Run [shell_correction.py](../../src/lattice_filtration_equations/shell_correction.py) with `python -m lattice_filtration_equations.shell_correction`.

182. [CLXXXII — The fewest readings for one unknown error](../shell-designs.md) Verify the three families of optimal schedules and count all four-axis index profiles. Run [shell_designs.py](../../src/lattice_filtration_equations/shell_designs.py) with `python -m lattice_filtration_equations.shell_designs`.

183. [CLXXXIII — Correcting one reading with the least integral index](../integral-samples.md) Construct complementary signed checks and locate even-valued errors with integer syndromes. Run [integral_samples.py](../../src/lattice_filtration_equations/integral_samples.py) with `python -m lattice_filtration_equations.integral_samples`.

## Random walks and port lattices

184. [CLXXXIV — What can a walker tell us about the boundary?](../walker-zeta.md) Recover hitting probabilities and the integral domain from deleted walk determinants. Compare two port placements and check a [partial observation experiment](../../src/lattice_filtration_equations/walker_observations.py). Run [walker_zeta.py](../../src/lattice_filtration_equations/walker_zeta.py) with `python -m lattice_filtration_equations.walker_zeta`.

185. [CLXXXV — Can a walker recognize the sieve?](../sieve-walk.md) Hold the degree lattice fixed, solve the hub equation and compare the return probabilities of [356 graph shapes](../data/sieve-census.csv). Run [sieve_walk.py](../../src/lattice_filtration_equations/sieve_walk.py) with `python -m lattice_filtration_equations.sieve_walk` or [verify the census](../../verify_sieve_walk.py) with the standard library.

186. [CLXXXVI — The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning](../sieve-family.md) Keep the prime test fixed while changing the degree lattice. Run [sieve_family.py](../../src/lattice_filtration_equations/sieve_family.py) with `python -m lattice_filtration_equations.sieve_family` or [replay the paper](../../verify_sieve_family.py) with the standard library.

192. [CXCII — The walker’s hidden origin and the Riemann zeta function](../sieve-amplitudes.md) Derive the [critical-line spectrum from retained and deleted origins](../sieve-origin-spectrum.md) and follow the [proofs about zeros](../sieve-zero-proofs.md). Run the [rational certificate](../../src/lattice_filtration_equations/sieve_zero_certificate.py) with `python -m lattice_filtration_equations.sieve_zero_certificate` or [replay the walk](../../verify_sieve_amplitudes.py) without dependencies.

## Quantum error correction

Continue with [CCIX](../quantum-supports.md) for all feasible supports at the minimum in the overlap regime, their canonical filtration and their ordinary equations. [CCXX](../orbit-overlap.md) compares whole-period shifts and two recent RH arguments.

188. [CLXXXVIII — Can a prime sieve protect a qubit?](../quantum-sieve.md) Find the alternating vector in a Fourier kernel, prove the six-block threshold for two fixed sieve supports and recover nine shift and phase errors. Run [quantum_sieve.py](../../src/lattice_filtration_equations/quantum_sieve.py) with `python -m lattice_filtration_equations.quantum_sieve`.

189. [CLXXXIX — How many sieve periods protect a qubit?](../sieve-periods.md) Compare the [known six-level code](../../neighbors.md#quantum-error-correction-on-sieve-supports) with the full supports of 3 and a larger prime. Derive the minimum number of periods and the integer lattice of crossing products. Run [sieve_periods.py](../../src/lattice_filtration_equations/sieve_periods.py) with `python -m lattice_filtration_equations.sieve_periods`.

190. [CXC — How far can a sieve code correct a shift?](../sieve-radius.md) Derive the two exact ranges, find a shortest integer row and classify the larger optimal codes. Run [sieve_radius.py](../../src/lattice_filtration_equations/sieve_radius.py) with `python -m lattice_filtration_equations.sieve_radius`. Read the [paper](../../paper/quantum-sieve/README.md).

191. [CXCI — Can we recover the qubit without identifying the error?](../sieve-overlap.md) Compute the shared phase overlaps for six occupied sites, then check why 150 levels suffice for recovery and 180 are needed for distinguishable errors. Run [sieve_overlap.py](../../src/lattice_filtration_equations/sieve_overlap.py) with `python -m lattice_filtration_equations.sieve_overlap`. Inspect the [15 exact rank witnesses](../../paper/quantum-sieve/certificate-150.txt).

## From moving sieve boundaries to the critical line

193. [CXCIII — Why does the zeta mean square grow like T log T?](../sieve-mean-square.md) Count how often possible walker origins change as the graph grows. Run [verify_sieve_mean_square.py](../../verify_sieve_mean_square.py) with `python -I -S -B verify_sieve_mean_square.py`. Read the [paper and literature study](../../paper/sieve-mean-square/README.md). See [published v2](https://certxiv.org/abs/certxiv:2612.00135v2) and the [local PDF](../../paper/sieve-mean-square/sieve-mean-square.pdf). The [Lean proof](../../lean/LatticeFiltration/Sieve/MeanSquare.lean) checks the finite reconstruction.

194. [CXCIV — Read a probability root from a lattice filtration](../probability-root.md) Recover the bit from the entry stages of two marked axes, then compare the jump lattice with its saturation. Run [probability_root.py](../../src/lattice_filtration_equations/probability_root.py) with `python -m lattice_filtration_equations.probability_root`.

195. [CXCV — Which sieve probability roots enter the lattice first?](../root-tower.md) Follow the jumps at halved cutoffs, compute the canonical flag and test when the original pair splits. Run [root_tower.py](../../src/lattice_filtration_equations/root_tower.py) with `python -m lattice_filtration_equations.root_tower`. Read [certXiv v2](https://certxiv.org/abs/certxiv:2612.00136v2) and the [verification guide](../../paper/root-tower/README.md).

196. [CXCVI — Why do dyadic sieve probability roots select the critical line?](../critical-scale.md) Derive the exact and bulk jump-energy ratios, compare Mersenne primes with composite controls, extend the conditional histogram to all powers, and test the limits of energy matching by off-line Mellin cancellations and a four-cell dyadic approximation obstruction. Run [critical_scale.py](../../src/lattice_filtration_equations/critical_scale.py) with `python -m lattice_filtration_equations.critical_scale`. The [finite Lean model](../../lean/LatticeFiltration/Sieve/CriticalScale.lean) is separate from the analytic arguments.

## Subtraction and roots

198. [CXCVIII — What are the roots of (X − A) * (X − B)?](../discard-roots.md)
     Use subtraction to build exact root tests, recover a graph rule from
     probes and find the gaps in a word. Run [discard_roots.py](../../src/lattice_filtration_equations/discard_roots.py)
     with `python -m lattice_filtration_equations.discard_roots` and
     [word_cuts.py](../../src/lattice_filtration_equations/word_cuts.py)
     with `python -m lattice_filtration_equations.word_cuts`.

199. [CXCIX — Which arrows does a lattice filtration give us?](../filter-arrows.md)
     Draw the directed order on the marked axes. Subtract two networks
     to find the requirements lost when a tie splits. Run
     [filter_arrows.py](../../src/lattice_filtration_equations/filter_arrows.py)
     with `python -m lattice_filtration_equations.filter_arrows`.

200. [CC — A lattice filtration as the solutions of one equation](../filtration-words.md)
     Read the legal cuts of a shortest word. Rebuild a probability
     lattice from the solutions. Run
     [filtration_words.py](../../src/lattice_filtration_equations/filtration_words.py)
     with `python -m lattice_filtration_equations.filtration_words`.

201. [CCI — Can we recover the counts without the denominator?](../population-counts.md)
     Find the smallest compatible population. Use a marked length or
     the number of unlabelled outcomes to distinguish its multiples. Run
     [population_counts.py](../../src/lattice_filtration_equations/population_counts.py)
     with `python -m lattice_filtration_equations.population_counts`.

202. [CCII — What if the probability roots are rounded?](../rounded-roots.md)
     Recover every bounded experiment consistent with the marked stages
     and the displays. Run
     [rounded_roots.py](../../src/lattice_filtration_equations/rounded_roots.py)
     with `python -m lattice_filtration_equations.rounded_roots`.

203. [CCIII — Can the possible counts be roots of a category equation?](../count-equations.md)
     Test two answers with a rectangle, find a forced extra root
     and encode every answer as a word cut. Run
     [count_equations.py](../../src/lattice_filtration_equations/count_equations.py)
     with `python -m lattice_filtration_equations.count_equations`.

204. [CCIV — Category equations and their roots](../category-equation-roots.md)
     Use the two-root rectangle at cutoff 12 and find the majority obstruction
     at 18. Read the [collection draft](../../paper/category-equations/category-equations.pdf)
     and run [api_roots.py](../../paper/category-equations/api_roots.py)
     with `python paper/category-equations/api_roots.py`.

205. [CCV — Compiling a sieve equation by strong components](../component-roots.md)
     Recover the switch lattice from one assignment or exhibit a forced
     extra root. Compare the [compiler](../../src/lattice_filtration_equations/component_roots.py)
     with the independent replay by running
     [check_components.py](../../paper/category-equations/check_components.py)
     with `python paper/category-equations/check_components.py`.

206. [CCVI — Finite-list recovery from a tied sieve root](../tied-roots.md)
     Recover the possible cutoff and marked quotient from a tied reading.
     Run [example.py](../../paper/tied-roots/example.py) with
     `python paper/tied-roots/example.py`. Read the
     [arithmetic module](../../src/lattice_filtration_equations/tied_roots.py),
     [tests](../../tests/test_tied_roots.py) and
     [standalone integrity protocols](../../paper/tied-roots/README.md).

207. [CCVII — Correcting bursts in a circular record with category equations](../circular-checksums.md)
     Recover a damaged record across the ring boundary and combine
     bursts with scattered errors and known erasures. Try the
     [example](../../paper/sieve-certificates/window_example.py) with
     `python paper/sieve-certificates/window_example.py`. See the
     [layouts](../../paper/sieve-certificates/checksum.py) and
     [exhaustive tests](../../tests/test_switch_checksum.py).

208. [CCVIII — Checksums when the reader does not know the fault type](../alternative-faults.md)
     Compare the minimum storage for an announced fault, an unknown
     fault and a unique Hamming-nearest repair. Run the
     [example](../../paper/sieve-certificates/alternative_example.py)
     with `python paper/sieve-certificates/alternative_example.py`.
     See the [two decoders](../../paper/sieve-certificates/checksum.py),
     [exhaustive tests](../../tests/test_switch_checksum.py) and
     [survey](../../neighbors.md#burst-or-scattered-errors).

209. [CCIX — Which occupied sites can protect a qubit?](../quantum-supports.md)
     Classify supports with vacancies, recover the integer change lattice
     and count the ordinary equations required with one logical support
     fixed. Run the [example](../../src/lattice_filtration_equations/quantum_supports.py)
     with `python -m lattice_filtration_equations.quantum_supports`.
     See the [direct enumeration](../../tests/test_quantum_supports.py)
     and [Lean proof map](../../lean/README.md#ccix--quantum-support-lattices).

210. [CCX — Which tensor stages do the factor filters predict?](../tensor-filters.md)
     Realize any single staircase of blocks. Test which complete flags work
     for one pair of diagonal metrics, including simultaneous arrivals.
     Run the [example](../../src/lattice_filtration_equations/tensor_filters.py)
     with `python -m lattice_filtration_equations.tensor_filters`.
     See the [independent census](../../tests/test_tensor_filters.py)
     and [Lean model](../../lean/LatticeFiltration/TensorFilters.lean).

211. [CCXI — Are 3×3 checks enough for a tensor filtration?](../tensor-subgrids.md)
     Check every 3×4 and 4×4 order, including ties. Recover integer
     factor weights or a contradiction involving at most four arrows.
     Run the [example](../../src/lattice_filtration_equations/tensor_subgrids.py)
     with `python -m lattice_filtration_equations.tensor_subgrids`.
     See the [deletion witnesses and tests](../../tests/test_tensor_subgrids.py)
     and [Lean model](../../lean/LatticeFiltration/TensorSubgrids.lean).

212. [CCXII — Which tensor filtrations are possible on a finite grid?](../tensor-cancellation.md)
     Prove the cancellation criterion in both directions. Turn any
     balanced list of comparisons into a category equation. Check
     the six single reversals of an impossible 4×5 order and count
     which refinements work, including ties.
     Run the [example](../../src/lattice_filtration_equations/tensor_cancellation.py)
     with `python -m lattice_filtration_equations.tensor_cancellation`
     and the [census](../../src/lattice_filtration_equations/tensor_census.py)
     with `python -m lattice_filtration_equations.tensor_census`.
     See the [tests](../../tests/test_tensor_cancellation.py)
     and [Lean proofs](../../lean/README.md#ccxii--tensor-cancellation).

213. [CCXIII — What do tensors reveal about sieve probability roots?](../sieve-tensors.md)
     Recover a binary word from one marked graph. Test the joint
     period mean on independent events and determine the shared-event
     lattice from the two largest depths.
     Run the [example](../../src/lattice_filtration_equations/sieve_tensors.py)
     with `python -m lattice_filtration_equations.sieve_tensors`.
     See the [integer checks](../../tests/test_sieve_tensors.py)
     and [Lean proofs](../../lean/README.md#ccxiii--sieve-tensors).

214. [CCXIV — How do equal slopes merge in a tensor filtration?](../tensor-grades.md)
     Compute the jumps from quotient ranks and squared covolumes.
     Check a rank-12 tensor directly and compare two flags with the
     same determinants but different semistability results.
     Run the [example](../../src/lattice_filtration_equations/tensor_grades.py)
     with `python -m lattice_filtration_equations.tensor_grades`.
     See the [tests](../../tests/test_tensor_grades.py)
     and [Lean proofs](../../lean/README.md#ccxiv--tensor-grades).

215. [CCXV — What does a sum of full sections miss?](../full-sections.md)
     Compute the index and projection factor for two overlapping planes.
     Compare the canonical flags before and after saturation.
     Run the [example](../../src/lattice_filtration_equations/full_sections.py)
     with `python -m lattice_filtration_equations.full_sections`.
     See the [independent tests](../../tests/test_full_sections.py)
     and [Lean proofs](../../lean/README.md#ccxv--full-sections).


216. [CCXVI — Which block isometries survive enlargement?](../glue-extension.md)
     Test embedded finite glue, primary obstructions and surviving block symmetries.
     Run the [example](../../src/lattice_filtration_equations/glue_extension.py)
     with `python -m lattice_filtration_equations.glue_extension`.
     See the [independent tests](../../tests/test_glue_extension.py)
     and [Lean proofs](../../lean/README.md#ccxvi--finite-glue-extension).

217. [CCXVII — Local degree changes and adapted filtrations at one prime](../local-degrees.md)
     Compare signed primary lengths, projected quotient covolumes and canonical flags.
     Run the [example](../../src/lattice_filtration_equations/local_degrees.py)
     with `python -m lattice_filtration_equations.local_degrees`.
     See the [independent tests](../../tests/test_local_degrees.py)
     and [Lean proofs](../../lean/README.md#ccxvii--local-degree-ledgers).
     [Section 9 — When is a common adapted basis possible?](../shifted-sections.md)
     Run the [construction](../../src/lattice_filtration_equations/shifted_sections.py)
     with `python -m lattice_filtration_equations.shifted_sections`.
     Compare [section indices](../../tests/test_shifted_sections.py),
     [canonical stages and typed squares](../../tests/test_shifted_geometry.py)
     and [Lean proof scope](../../lean/README.md#shifted-sections).

218. [CCXVIII — Planar Voronoi cells and projected flags](../planar-voronoi.md)
     Check the reduction square and compare integral lifts on the same
     inclusion and quotient graph. Run [planar_examples.py](../../src/lattice_filtration_equations/planar_examples.py)
     with `python -m lattice_filtration_equations.planar_examples`.
     See the [cell calculations and independent tests](lattice-concentration.md#planar-cells-and-projected-quotients).

219. [CCXIX — Planar attachments and integral lifts](../planar-attachment.md#8-integral-maps-and-category-equations)
     Compare sections with the same graph and extend signed grade isometries.
     Run [attachment_examples.py](../../src/lattice_filtration_equations/attachment_examples.py)
     with `python -m lattice_filtration_equations.attachment_examples`.
     See the [typed checks](../../tests/test_attachment_examples.py) and
     [geometric tests](../../tests/test_attachment.py).

220. [CCXX — How much dimension can overlap hide?](../orbit-overlap.md)
     Use a sieve code to study the second moment in the shortened
     Alpöge–Claude proof and the integer determinant in OpenAI’s RH argument.
     Run [orbit_overlap.py](../../src/lattice_filtration_equations/orbit_overlap.py)
     with `python -m lattice_filtration_equations.orbit_overlap`.
     Compare the [tests](../../tests/test_orbit_overlap.py),
     [phase bounds](../../tests/test_phase_moment_bounds.py) and
     [Lean proofs](../../lean/README.md#ccxx--period-overlaps).

## Information from overlaps

[What can overlapping observations tell us together?](../overlap-information.md)
Use the [observation equations](../../src/lattice_filtration_equations/overlap_information.py)
to find pairs of states that a new reading must distinguish. Run
`python -m lattice_filtration_equations.overlap_information`.
Compare the [independent census](../../tests/test_overlap_census.py)
and the [common neighbors of two rows](../overlap-incidence.md).

221. [CCXXI — How many sieve rows recover the cutoff?](../cutoff-recovery.md)
     Test the four rows, resolve a tie adaptively and compare the
     [two lattices](../observation-lattices.md).
     Run [cutoff_recovery.py](../../src/lattice_filtration_equations/cutoff_recovery.py)
     with `python -m lattice_filtration_equations.cutoff_recovery`.
     Compare the [independent checks](../../tests/test_cutoff_recovery.py),
     [Lean proofs](../../lean/README.md#ccxxi--cutoff-recovery) and
     [two proof applications](../overlap-audit.md).

222. [CCXXII — How rare are ambiguous sieve readings?](../short-separators.md)
     Bound unresolved pairs, choose a short second row and search by
     reduced denominator. Run [short_separators.py](../../src/lattice_filtration_equations/short_separators.py)
     with `python -m lattice_filtration_equations.short_separators`.
     Compare [optimal decisions](../observation-decisions.md) with
     [integer sums of proper records](../record-torsion.md).
     Run [observation_decisions.py](../../src/lattice_filtration_equations/observation_decisions.py)
     with `python -m lattice_filtration_equations.observation_decisions`
     and [record_torsion.py](../../src/lattice_filtration_equations/record_torsion.py)
     with `python -m lattice_filtration_equations.record_torsion`.
     See [Lean scope](../../lean/README.md#ccxxii--short-separators) and
     [the translate audit](../overlap-audit.md#4-what-the-arithmetic-adds).

223. [CCXXIII — Which rows can still agree?](../primitive-slopes.md)
     Use one gcd to identify every failed row, then choose tests and
     split a recovered integer target. Run [primitive_slopes.py](../../src/lattice_filtration_equations/primitive_slopes.py)
     with `python -m lattice_filtration_equations.primitive_slopes`.
     See [large fibers and tied queries](../large-fibers.md),
     [integer synthesis](../record-torsion.md#two-minima-without-enumerating-supports),
     [the trace estimate](../overlap-audit.md#6-a-finite-budget-for-random-subspaces)
     and [Lean scope](../../lean/README.md#ccxxiii--primitive-slopes).

224. [CCXXIV — What does one more direction cost?](../shared-obstructions.md)
     Compute the inclusion triangle for old and new rational rows.
     Run [shared_obstructions.py](../../src/lattice_filtration_equations/shared_obstructions.py)
     with `python -m lattice_filtration_equations.shared_obstructions`.
     See [selection in the shortened argument](../shared-obstructions.md#5-the-shortened-argument)
     and [Lean scope](../../lean/README.md#ccxxiv--shared-obstructions).

225. [CCXXV — What can the selected forms pay for?](../gram-floor.md)
     Use the Gram determinant of the selected list, then compare the
     [two sign kernels](../involution-cost.md) of an involution.
     Run [involution_cost.py](../../src/lattice_filtration_equations/involution_cost.py)
     with `python -m lattice_filtration_equations.involution_cost`.
     See [frame separation](../frame-separation.md) and
     [Lean scope](../../lean/README.md#ccxxv--selected-rank-and-sign-kernels).

226. [CCXXVI — Which coordinate views recover the canonical filtration?](../coordinate-excess-entropy.md)
     Compare fixed-size and priced observations, then test whether the same
     view indices can hide different stages. Run the exact count with
     `python -m doctest doc/coordinate-excess-entropy.md`.

227. [CCXXVII — Which canonical stages do the readings force?](../forced-stages.md)
     Identify a plane without knowing the earlier stages. Compare
     the two price intervals on [page 5 of the published paper](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=5).
     See [why the two midpoints suffice](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=22) for every compatible lattice.
     Run `python -m doctest doc/forced-stages.md` to check both gap signs.

228. [CCXXVIII — Canonical lattice filtrations and neural network compression](../neural-compression.md)
     Compare the coordinate flag, individual scores, the guarded hierarchy
     and the exact optimum. Run the [pruning module](../../src/lattice_filtration_equations/neural_pruning.py)
     with `python -m lattice_filtration_equations.neural_pruning --budget 8`.
     See the [published paper](https://certxiv.org/abs/certxiv:2701.00007v1) and [proof map](../../lean/README.md#neural-compression).

229. [CCXXIX — Arithmetic persistence of canonical lattice filtrations](../arithmetic-persistence.md)
     Compute exact [persistence certificates](../../src/lattice_filtration_equations/persistence.py).
     Run [the projected reconstruction](../../src/lattice_filtration_equations/persistent_sections.py)
     with `python -m lattice_filtration_equations.persistent_sections`.
     Check the [exploratory counts](../../research/arithmetic_persistence.py)
     with `python research/arithmetic_persistence.py`.

230. [CCXXX — Extremal geometry of arithmetic persistence](../extremal-persistence.md)
     Compute [probability bounds](../../src/lattice_filtration_equations/probability_bounds.py)
     with `python -m doctest doc/extremal-persistence.md`.
     Run `python -I -S research/extremal_persistence.py` to check the
     [rank-seven example and tail bounds](../../research/extremal_persistence.py).
