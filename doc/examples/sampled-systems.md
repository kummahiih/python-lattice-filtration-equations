# Sampled systems and digital filters

[Library application examples](../../README.md#library-application-examples) · [Research directions](../../README.md#research-directions) · [Primary sources](../../neighbors.md#sampled-systems-and-digital-filters)

This parallel direction studies category equations through digital
filters. Which equations have unique signal solutions? Which rewrites
respect arithmetic and geometry? Specify the clock, amplitude units,
initial state, observation and metric before computing a filtration.

## Worked chapter

1. [DSP I — When does a digital filter produce a lattice?](../sampled-filter.md)
   Follow an RC circuit through an exact one-stage digital realization.
   Test whether one reading certifies a whole record, then find the
   sampling interval at which a canonical line appears.
   Run `python -m lattice_filtration_equations.sampled_filter`.
   [Python](../../src/lattice_filtration_equations/sampled_filter.py) · [Tests](../../tests/test_sampled_filter.py) · [Lean](../../lean/README.md#dsp-i--sampled-filters)

2. [DSP II — Digital lattice filters as category equations](../filter-equations.md)
   Wire and solve a feedback equation, interchange sections and
   reconstruct reflection stages. The output can hide a change of flag.
   [Inverse problem](../delay-filtration.md) · [Literature and comparison](../filter-equation-neighbors.md) · [Lean](../../lean/README.md#dsp-ii--filter-equations)

3. [DSP III — One category equation for every record length](../stream-equations.md)
   Recover a uniform filter from a denominator and a boundary lattice.
   Compare formal taps with rational realizations and see why one
   register at every finite window can fail to give one common circuit.
   [Sources and costs](../stream-equation-neighbors.md) · [Lean](../../lean/README.md#dsp-iii--one-category-equation-for-every-record-length)

4. [DSP IV — Which category-equation rewrites are arithmetically possible?](../arithmetic-rewrites.md)
   Prove prime-local path feasibility, exhibit integral disconnected endpoints
   and necessary detours, and recover the endpoint domain by a sum of path grids.
   [Sources and comparison](../arithmetic-rewrite-neighbors.md) · [Lean](../../lean/README.md#dsp-iv--arithmetic-rewrites)

5. [DSP V — Which multiple-input category equations realize prescribed arithmetic behavior?](../block-inverse.md)
   Recover an equation from a finite boundary, minimize its observed
   width and compare single, parallel and nested state rewrites.
   [Ordered interfaces](../block-equations.md) · [Characters, indices and geometry](../block-characters.md) · [Additive rewrites](../additive-rewrites.md) · [Lean](../../lean/README.md#dsp-v--multiple-inputs)

| Run with `python -m lattice_filtration_equations.` followed by | Source | Independent checks |
| --- | --- | --- |
| `filter_equations` | [Wiring and feedback](../../src/lattice_filtration_equations/filter_equations.py) | [Signals and state](../../tests/test_filter_equations.py) |
| `reflection_equations` | [Analysis and synthesis](../../src/lattice_filtration_equations/reflection_equations.py) | [Reflection tests](../../tests/test_reflection_equations.py) |
| `delay_filtration` | [From a lattice to an equation](../../src/lattice_filtration_equations/delay_filtration.py) | [Character counts](../../tests/test_delay_filtration.py) |
| `stream_equations` | [Rational equations](../../src/lattice_filtration_equations/stream_equations.py) | [Transfer certificates](../../tests/test_stream_equations.py) |
| `stream_synthesis` | [Uniform inverse](../../src/lattice_filtration_equations/stream_synthesis.py) | [Polar and congruence checks](../../tests/test_stream_synthesis.py) |
| `arithmetic_rewrites` | [Route certificates and domains](../../src/lattice_filtration_equations/arithmetic_rewrites.py) | [Independent observability and graph checks](../../tests/test_arithmetic_rewrites.py) |
| `block_equations` | [State equations and ordered wiring](../../src/lattice_filtration_equations/block_equations.py) | [Independent recurrence and rank](../../tests/test_block_equations.py) |
| `block_characters` | [Characters and output compression](../../src/lattice_filtration_equations/block_characters.py) | [Residues and canonical directions](../../tests/test_block_characters.py) |
| `block_inverse` | [Uniform reconstruction](../../src/lattice_filtration_equations/block_inverse.py) | [Syzygies and terminal reach](../../tests/test_block_inverse.py) |
| `additive_rewrites` | [Guarded parallel execution](../../src/lattice_filtration_equations/additive_rewrites.py) | [Residue closure and restart](../../tests/test_additive_rewrites.py) |

The [swap solver](../../src/lattice_filtration_equations/stream_swaps.py)
runs in DSP III with [independent state tests](../../tests/test_stream_swaps.py).
The [section order solver](../../src/lattice_filtration_equations/section_order.py)
runs in the chapter doctests and has [permutation checks](../../tests/test_section_order.py).

| Object | What varies | Question answered in DSP I |
| --- | --- | --- |
| Sampling times | Clock spacing | What index does decimation give? |
| Output records | Integer input amplitudes | When does projection lose discreteness? |
| Admissible input records | Pole and record length | How many residue classes can the last reading detect? |
| Integral port pairs | Reflection coefficient and energy metric | When is the fixed line a canonical stage? |

## Next experiments

1. **DSP VI — Minimum arithmetic state.** Combine the essential pole
   obstruction with boundary costs. Determine when the two lower
   bounds account for all registers.
2. **Change the sampling clock.** Formalize the changing-pole
   index recurrence in DSP I. Compare one input held for two ticks with
   independent inputs observed every second tick. Check whether the
   residual of an internal hold is observable.
3. **Nested rewrites.** Minimize the cost of a derivation subject to
   input, update, filtration and metric requirements.
4. **Quantized state.** Fix a rounding rule with ties, find the smallest
   failure of additivity and test whether a periodic family of cosets
   describes the accepted inputs.

These are proposed experiments. The [main research sequence](../lean-lattice-coverage.md#what-to-process-next)
continues independently.
