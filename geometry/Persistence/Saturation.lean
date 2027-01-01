import Persistence.Geometry
import Persistence.Adaptation

/-!
CCXXIX §8 and CCXXX §5. Quantify the index part of the section-volume
defect in a real Euclidean lattice. Derive exact integral sums from
the one-bit cutoff before applying the simultaneous basis criterion.
-/

noncomputable section
namespace Persistence.Adaptation
open Submodule Module MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M N : Submodule ℤ E} {U V : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem rational_iff : RationalSection M U ↔ Full M U := by
  have he : (inside M U).map M.subtype = sect M U := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  unfold RationalSection Full
  rw [he]

variable [MeasurableSpace E] [BorelSpace E]
local instance (S : Submodule ℝ E) : MeasureSpace S := measureSpaceOfInnerProductSpace

theorem cost_restrict (hn : N ≤ M) (hu : sect M U ≤ N) (h : Full M U) :
    Full N U ∧ cost N U = cost M U := by
  have he : sect N U = sect M U :=
    le_antisymm (inf_le_inf hn le_rfl) (le_inf hu inf_le_right)
  have he' : slice N U = slice M U := by
    ext x
    exact ⟨fun hx => hn hx, fun hx => hu ⟨hx, x.2⟩⟩
  unfold Full cost vol
  rw [he, he']
  exact ⟨h, rfl⟩

/-- On every rational slice, the log cost difference for an inclusion is
the logarithm of its actual integer index. -/
theorem cost_index [DiscreteTopology M] (hn : N ≤ M) (h : Full M U) (k : Full N U) :
    cost N U - cost M U =
      Real.logb 2 ((slice N U).toAddSubgroup.relIndex (slice M U).toAddSubgroup) := by
  have : DiscreteTopology N := discrete_sub hn
  have := h.lattice
  have := k.lattice
  have le : slice N U ≤ slice M U := fun _ hx => hn hx
  unfold cost
  rw [← Real.logb_div k.vol_pos.ne' h.vol_pos.ne',
    ← ZLattice.covolume_div_covolume_eq_relIndex' _ _ le]
  rfl

theorem equal_of_lt_one [DiscreteTopology M] (hn : N ≤ M) (h : Full M U) (k : Full N U)
    (bound : cost N U - cost M U < 1) : sect M U ≤ N := by
  have : DiscreteTopology N := discrete_sub hn
  have := h.lattice
  have := k.lattice
  have le : slice N U ≤ slice M U := fun _ hx => hn hx
  let d := (slice N U).toAddSubgroup.relIndex (slice M U).toAddSubgroup
  have pd : 0 < (d : ℝ) := by
    unfold d
    rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ le]
    exact div_pos k.vol_pos h.vol_pos
  rw [cost_index hn h k] at bound
  have small : (d : ℝ) < 2 := by
    rw [← Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) pd (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
    exact bound
  have pos : 0 < d := by exact_mod_cast pd
  have lt : d < 2 := by exact_mod_cast small
  have eq : d = 1 := by omega
  intro x hx
  exact AddSubgroup.relIndex_eq_one.mp eq (show (⟨x,hx.2⟩ : U) ∈ (slice M U).toAddSubgroup from hx.1)

/-- The generated sum before saturation. -/
def generated (M : Submodule ℤ E) (U V : Submodule ℝ E) := sect M U ⊔ sect M V

theorem generated_bound [DiscreteTopology M] (hu : Full M U) (hv : Full M V) :
    Full (generated M U V) (U ⊔ V) ∧
    cost (generated M U V) (U ⊔ V) + cost M (U ⊓ V) ≤ cost M U + cost M V := by
  have le : generated M U V ≤ M := sup_le inf_le_left inf_le_left
  have : DiscreteTopology (generated M U V) := discrete_sub le
  obtain ⟨a, ha⟩ := cost_restrict le le_sup_left hu
  obtain ⟨b, hb⟩ := cost_restrict le le_sup_right hv
  have sub : sect M (U ⊓ V) ≤ generated M U V :=
    fun _ hx => (le_sup_left : sect M U ≤ generated M U V) ⟨hx.1,hx.2.1⟩
  have hc := (cost_restrict le sub (hu.inf hv)).2
  have step := submodular a b
  rw [ha,hb,hc] at step
  exact ⟨a.sup b, by linarith⟩

/-- The submodular defect dominates log₂ of the integral sum index.
The remaining nonnegative term is the projection loss. -/
theorem defect_index [DiscreteTopology M] (hu : Full M U) (hv : Full M V) :
    Real.logb 2 ((slice (generated M U V) (U ⊔ V)).toAddSubgroup.relIndex
        (slice M (U ⊔ V)).toAddSubgroup) ≤
      cost M U + cost M V - cost M (U ⊓ V) - cost M (U ⊔ V) := by
  have le : generated M U V ≤ M := sup_le inf_le_left inf_le_left
  obtain ⟨h, bound⟩ := generated_bound hu hv
  rw [← cost_index le (hu.sup hv) h]
  linarith

theorem exact_join [DiscreteTopology M] (hu : Full M U) (hv : Full M V)
    (small : cost M U + cost M V - cost M (U ⊓ V) - cost M (U ⊔ V) < 1) :
    inside M (U ⊔ V) = inside M U ⊔ inside M V := by
  have hn : generated M U V ≤ M := sup_le inf_le_left inf_le_left
  obtain ⟨h, bound⟩ := generated_bound hu hv
  have sub := equal_of_lt_one hn (hu.sup hv) h (by linarith)
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu', v, hv', hsum⟩ := mem_sup.mp (sub (show x.val ∈ sect M (U ⊔ V) from ⟨x.2,hx⟩))
    exact mem_sup.mpr ⟨⟨u,hu'.1⟩,hu'.2,⟨v,hv'.1⟩,hv'.2,Subtype.ext hsum⟩
  · intro hx
    obtain ⟨u, hu', v, hv', rfl⟩ := mem_sup.mp hx
    exact mem_sup.mpr ⟨u,hu',v,hv',rfl⟩

theorem bot_cost [DiscreteTopology M] : Full M ⊥ ∧ cost M ⊥ = 0 := by
  have hb : Full M ⊥ := le_antisymm sect_span_le bot_le
  have hs : Subsingleton (sect M ⊥) := by
    have e : sect M ⊥ = ⊥ := by ext; simp [sect]
    rw [e]
    infer_instance
  have hg := gram_vol hb (Basis.empty (ι := Empty) (R := ℤ) (sect M ⊥))
  rw [Matrix.det_isEmpty] at hg
  have h : vol M ⊥ = 1 := by nlinarith [hb.vol_pos]
  exact ⟨hb, by rw [cost, h, Real.logb_one]⟩

/-- Volume one and semistability, in log section conventions. -/
structure Normalized (M : Submodule ℤ E) : Prop where
  unit : cost M ⊤ = 0
  nonneg : ∀ {U}, Full M U → 0 ≤ cost M U

variable {ι : Type} [Finite ι] [DiscreteTopology M]
    {F : ι → Submodule ℝ E} {τ : ℝ}

theorem meet_bound [IsZLattice ℝ M] (h : Normalized M)
    (full : ∀ i, Full M (F i)) (cheap : ∀ i, cost M (F i) ≤ τ) (C : Set ι) :
    Full M (meet F C) ∧ cost M (meet F C) ≤ C.ncard * τ := by
  induction C, Set.toFinite C using Set.Finite.induction_on with
  | empty =>
    have ht : Full M ⊤ := by simpa [Full, sect] using (IsZLattice.span_top (K := ℝ) (L := M))
    simpa [meet, h.unit] using ht
  | @insert i C hi _ ih =>
    rw [meet_insert, Set.ncard_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact ⟨ih.1.inf (full i), by
      linarith [submodular ih.1 (full i), h.nonneg (ih.1.sup (full i)), ih.2, cheap i]⟩

/-- A finite sum with total cost below one bit is the full integral
section. Every partial sum remains within the same budget. -/
theorem join_bound (h : Normalized M) (full : ∀ i, Full M (F i))
    (cheap : ∀ i, cost M (F i) ≤ τ) (pos : 0 ≤ τ) (J : Set ι)
    (small : J.ncard * τ < 1) :
    Full M (join F J) ∧ cost M (join F J) ≤ J.ncard * τ ∧
    inside M (join F J) = join (fun i => inside M (F i)) J := by
  induction J, Set.toFinite J using Set.Finite.induction_on with
  | empty =>
    have hb : inside M ⊥ = ⊥ := by ext; simp [inside]
    simp [join, hb, (bot_cost (M := M)).1, (bot_cost (M := M)).2]
  | @insert i J hi _ ih =>
    rw [Set.ncard_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at small
    obtain ⟨hJ, bJ, eJ⟩ := ih (by linarith)
    have h₁ := h.nonneg ((full i).inf hJ)
    have h₂ := h.nonneg ((full i).sup hJ)
    have add := exact_join (full i) hJ (by linarith [cheap i])
    simp only [join, iSup_insert, Set.ncard_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    refine ⟨(full i).sup hJ, ?_, ?_⟩
    · change cost M (F i ⊔ join F J) ≤ _
      linarith [submodular (full i) hJ, cheap i]
    · rw [eJ] at add
      exact add

theorem exact_sums_of_small [IsZLattice ℝ M] (h : Normalized M)
    (full : ∀ i, Full M (F i)) (cheap : ∀ i, cost M (F i) ≤ τ) (pos : 0 ≤ τ)
    (size : Nat.card ι ≤ 4) (small : 6 * τ < 1) : ExactSums M F := by
  intro C
  obtain ⟨hC, bC⟩ := meet_bound h full cheap C
  have budget : (Cᶜ.ncard : ℝ) * ((C.ncard + 1 : ℝ) * τ) < 1 := by
    have total := Set.ncard_add_ncard_compl C
    have bound : Cᶜ.ncard * (C.ncard + 1) ≤ 6 := by
      have lim : C.ncard ≤ 4 := by omega
      interval_cases hc : C.ncard <;> simp only [hc] at * <;> omega
    rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) pos) small
  have e := (join_bound h (fun i => hC.inf (full i)) (τ := (C.ncard + 1 : ℝ) * τ)
    (fun i => by linarith [submodular hC (full i), h.nonneg (hC.sup (full i)), cheap i])
    (by positivity) Cᶜ budget).2.2
  unfold overlap
  rw [← inside_meet]
  exact e

/-- For four or fewer spaces of cost at most τ with 6τ below one,
single-versus-family distribution on the primal and dual sides suffices.
All exact-sum, lifting and reduction obligations are discharged here. -/
theorem four_adapted [IsZLattice ℝ M] (h : Normalized M)
    (full : ∀ i, Full M (F i)) (cheap : ∀ i, cost M (F i) ≤ τ) (pos : 0 ≤ τ)
    (size : Nat.card ι ≤ 4) (small : 6 * τ < 1)
    (primal : ∀ i J, i ∉ J → F i ⊓ join F J = join (fun j => F i ⊓ F j) J)
    (dual : ∀ i C, i ∉ C → F i ⊔ meet F C = meet (fun j => F i ⊔ F j) C) :
    let A := fun i => inside M (F i)
    Adapted A ∧ ∀ p : ℕ, Adapted (fun i => (A i).baseChange (ZMod p)) := by
  have integral := (lattice_iff M F (fun i => rational_iff.mpr (full i))).mpr
    ⟨four_identities F size primal dual, exact_sums_of_small h full cheap pos size small⟩
  exact ⟨integral, fun p => adapted_mod p _ integral⟩

end Persistence.Adaptation
