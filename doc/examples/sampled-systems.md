# Sampled systems and digital filters

[Library application examples](../../README.md#library-application-examples) · [Research directions](../../README.md#research-directions) · [Primary sources](../../neighbors.md#sampled-systems-and-digital-filters)

This parallel direction asks which discrete groups survive sampling,
filtering and projection. Specify the clock, amplitude units, initial
state, observation and metric before computing a canonical filtration.

## Worked chapter

1. [DSP I — When does a digital filter produce a lattice?](../sampled-filter.md)
   Follow an RC circuit through an exact one-stage digital realization.
   Test whether one reading certifies a whole record, then find the
   sampling interval at which a canonical line appears.
   Run `python -m lattice_filtration_equations.sampled_filter`.
   [Python](../../src/lattice_filtration_equations/sampled_filter.py) · [Tests](../../tests/test_sampled_filter.py) · [Lean](../../lean/README.md#dsp-i--sampled-filters)

| Object | What varies | Question answered in DSP I |
| --- | --- | --- |
| Sampling times | Clock spacing | What index does decimation give? |
| Output records | Integer input amplitudes | When does projection lose discreteness? |
| Admissible input records | Pole and record length | How many residue classes can the last reading detect? |
| Integral port pairs | Reflection coefficient and energy metric | When is the fixed line a canonical stage? |

## Next experiments

1. **Two state variables.** Cascade two rational first-order sections.
   Compare the lattice of words with integral final state to the one
   with an integral state at every time. First prove a denominator-cleared
   condition in Lean for one backward step. Check short words by
   enumerating fractional states independently and compute invariant
   factors of the two quotients. Include a repeated pole and two
   different poles. A scalar output can hide part of the state.
2. **Change the sampling clock.** Formalize the changing-pole index
   recurrence in DSP I. Compare holding one input for two ticks with
   allowing two independent inputs and observing every second output.
   Give both experiments the same clock at the output. Determine which
   index detects the difference.
3. **Quantized state.** Fix an exact rounding rule, including ties,
   and exhibit the smallest failure of additivity. Test whether a
   periodic family of cosets describes the accepted inputs. State
   separately any result requiring infinite amplitude range.

These are proposed experiments. The [main research sequence](../lean-lattice-coverage.md#what-to-process-next)
continues independently.
