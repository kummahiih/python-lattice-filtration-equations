import Persistence.AmbientTests
import Persistence.WordCount

/-! CCXXIX §5.1. The probability space is the set of geometric index-p
walks. Internal flags and the deletion word are observations of a walk. -/
noncomputable section
namespace Persistence.Profile

open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (Blocks rankList joint point Schedule Intermediate History ChainTuple Count)
open Split (Walk multiple)
set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {d p : ℕ}
    (z : Profile M d)

open PrimeFlags (flags multinomial)
open scoped Classical
variable [Fact p.Prime]

def fiber (c : Chart M z.Domain) (w : List ℕ) (L : ChainTuple p z.width)
    (ns : List (Submodule ℤ E)) :=
  ∃ zs, joint w (point (prime p) L) zs ∧ zs.map (realize (flat c)) = ns

theorem coverage (c : Chart M z.Domain) (p : ℕ) [Fact p.Prime] (ns) :
    Walk M p (multiple p M) ns ↔ ∃ w, Schedule (rankList z.width) w ∧
      ∃ L : ChainTuple p z.width, z.fiber c w L ns := by
  rw [all_walks c (Fact.out : p.Prime).pos]
  constructor
  · rintro ⟨zs,valid,rfl⟩
    obtain ⟨w,hw,L,h⟩ := (PrimeFlags.point_coverage (prime p) zs).mp valid
    exact ⟨w,hw,L,zs,h,rfl⟩
  · rintro ⟨w,hw,L,zs,h,rfl⟩
    exact ⟨zs,(PrimeFlags.point_coverage (prime p) zs).mpr ⟨w,hw,L,h⟩,rfl⟩

theorem unique (c : Chart M z.Domain) {u v} {L K : ChainTuple p z.width} {ns}
    (hu : Schedule (rankList z.width) u) (hv : Schedule (rankList z.width) v)
    (a : z.fiber c u L ns) (b : z.fiber c v K ns) : L = K ∧ u = v := by
  obtain ⟨zs,h,rfl⟩ := a
  obtain ⟨ys,g,eq⟩ := b
  have e : ys = zs := List.map_injective_iff.mpr (realize_injective c) eq
  subst ys
  exact PrimeFlags.point_unique (prime p) hu hv h g

theorem projected (B : z.Bases) (c : Chart M z.Domain) (rep : z.Represents B p c)
    {w} {L : ChainTuple p z.width} {ns} (hw : Schedule (rankList z.width) w)
    (a : z.fiber c w L ns) (t : ℕ) (i : Fin d) :
    onBlock (ns.reverse[t]?.getD (multiple p M)) (z.F i.castSucc) (z.F i.succ) =
      realize (shapeMap (B i)) (state ((w.reverse.take t).count i.val) (L i).val) := by
  obtain ⟨zs,h,rfl⟩ := a
  rw [← joint_state (prime p) hw h t i,← rep,← List.map_reverse,List.getElem?_map,
    ← realize_bottom c]
  change onBlock _ _ _ = onBlock (realize (flat c)
    (zs.reverse[t]?.getD (PrimeFlags.bottom p z.Domain))) _ _
  cases zs.reverse[t]? <;> rfl

theorem point_law (c : Chart M z.Domain) {w} (L : ChainTuple p z.width)
    (hw : Schedule (rankList z.width) w) :
    Count (z.fiber c w L) (p ^ increasingPairs w.reverse) ∧
      (p : ℚ) ^ increasingPairs w.reverse / flags p (finrank ℝ E) =
        (1 / (∏ i, flags p (z.width i) : ℕ) : ℚ) *
          ((p : ℚ) ^ increasingPairs w.reverse / multinomial p (rankList z.width)) := by
  have cnt : Count (joint w (point (prime p) L)) (p ^ increasingPairs w.reverse) := by
    simpa only [PrimeFlags.point_count,Nat.one_mul,pairs_reverse] using
      (PrimeFlags.joint_law (prime p) (point (prime p) L) hw).card
  refine ⟨(transport_iff c _ _).mpr cnt,?_⟩
  simpa only [Nat.cast_pow,z.dimension] using point_probability (prime p) L hw cnt

theorem survival_average (B : z.Bases) (p : ℕ) [Fact p.Prime] :
    ∃ n, Count (z.retained p) n ∧
      (n : ℚ) / flags p (finrank ℝ E) =
        (∑ L ∈ tuples (prime p) z.width,
          ∑ w ∈ schedules (rankList z.width) with z.passes B p w L,
            (p : ℚ) ^ increasingPairs w.reverse / multinomial p (rankList z.width)) /
              (∏ i, flags p (z.width i) : ℕ) := by
  have h := count_words (prime p) (z.passes B p)
  refine ⟨_,(z.count_retained B p _).mpr h,?_⟩
  simpa only [z.dimension,tuple_product] using word_probability (prime p) (z.passes B p) h

end Persistence.Profile
