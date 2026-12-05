# Selective four-paper geometry salvage — 2026-12-05

[Research neighbors](../neighbors.md) · [Continuation](continuation-prompt.md)

Today list prepared 5 December 2026. The four-paper collection is
dated 30 November 2026 in the supplied bibliography. The existing
source pin is
[6bb031d7ecd6f25331359cd20e5d4333f389da9b](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices).
The pinned overview, file inventory and printed-number index
were checked; the PDF bodies, formal proof build and rendered
Markdown were not independently inspected here. Items below are
candidate mathematical reading and implementation tasks, not
claims of reproduced paper results.

## Today's priorities

- [x] Record all four papers and the formalization index in neighbors.
- [ ] Finish CVII CI and inspect the five-way toy benchmark, including
  construction, additional verification, exactness and allocation peaks.
- [ ] Audit existing definitions before adding anything: CII successive
  minima, CIII windows, XCIII levels, XCV reciprocal density,
  XCVII–CV certificates. Reuse implementations rather than duplicate them.
- [ ] Paper 2: compare the definition of minima filtration with the
  existing successive-minimum and canonical degree objects. Record the
  distinctions using diagonal and tied-minimum toy examples.
  Source locator: Definition 1.2,
  [PaperDefs/Common/Lattices.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean).
- [ ] Paper 2: inspect only the mathematical basis/quotient facts and
  orthogonal smoothing examples (Lemma 2.2, Example 3.5).
  Compare with the existing saturated projected quotient and Gaussian
  density chapters. Add narrowly scoped arithmetic checks only if missing.
- [ ] Paper 3: map the reused minima-filtration definition (1.4) and
  quotient-basis lemma (1.2) to Paper 2 and the existing implementation.
  Audit primal/dual notation and standalone Gaussian/covolume identities;
  do not infer a new equivalence or reproduce an attack.
- [ ] Paper 4: audit the mathematical normalized-determinant definition
  (Definition 1.1) and duality/orthogonal quotient identities (Lemma 3.4
  source locator), comparing with the existing normalized-covolume,
  reciprocal and derived-certificate chapters. Mark overlap explicitly.
- [ ] Paper 1: leave the completed selective salvage closed; use it as
  a baseline for definitions of exact metrics, integral forms, levels,
  exterior powers and filtrations. Reopen only for a documented gap.
- [ ] For each newly accepted item, record its pinned declaration,
  precise assumptions, tiny independent reference example, unit test,
  and proof scope. Separate source statements, Python verification and
  actual local Lean theorems.

## Scope and evidence

All four titles and public source links are bibliographic entries.
Salvage is limited to reusable classical geometry, rational linear
algebra and non-operational mathematical definitions. No cryptographic
instance generation, attack implementation, oracle/reduction pipeline,
quantum program or parameter-strength claim is part of this checklist.
Use the [printed-number index](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/INDEX.md)
to locate declarations before implementation; do not treat index
entries as proof bodies. Check upstream
[departures](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/departures.md)
before identifying any formalized result with a printed statement.
