import Persistence.Probability

/-! Stored replay and replay against supplied data are separate checks.
The geometric premise is an exact profile with the specified squared
covolumes. Neither check discovers that profile from a metric. -/
namespace Persistence.Replay
open Profile
variable {d : ℕ}

structure Certificate (d : ℕ) where
  p : ℕ
  widths : Fin d → ℕ
  squares : Fin d → ℚ
  result : Result

def validInput (r : Fin d → ℕ) (A : Fin d → ℚ) : Prop :=
  (∀ i, 0 < r i ∧ 0 < A i) ∧ ∀ i j : Fin d, j.val = i.val + 1 → 1 < cutRatio r A i j

instance (r : Fin d → ℕ) (A : Fin d → ℚ) : Decidable (validInput r A) := by
  unfold validInput
  infer_instance

def compute (p : ℕ) (r : Fin d → ℕ) (A : Fin d → ℚ) : Option Result :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    if validInput r A then some (run p r A) else none
  else none

def Certificate.verify (c : Certificate d) :=
  decide (compute c.p c.widths c.squares = some c.result)

def Certificate.verifyInput (c : Certificate d) (p : ℕ) (r : Fin d → ℕ) (A : Fin d → ℚ) :=
  decide (c.p = p ∧ c.widths = r ∧ c.squares = A) && c.verify

theorem Certificate.checked (c : Certificate d) :
    c.verify = true ↔ ∃ hp : c.p.Prime, validInput c.widths c.squares ∧
      letI : Fact c.p.Prime := ⟨hp⟩
      run c.p c.widths c.squares = c.result := by
  rw [Certificate.verify,decide_eq_true_eq,compute]
  by_cases hp : c.p.Prime <;> simp [hp]

theorem Certificate.bound (c : Certificate d) (p : ℕ) (r : Fin d → ℕ) (A : Fin d → ℚ) :
    c.verifyInput p r A = true ↔
      (c.p = p ∧ c.widths = r ∧ c.squares = A) ∧ c.verify = true := by
  simp [Certificate.verifyInput]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {A : Fin d → ℚ} (z : Profile M d) (h : z.Exact)

include h in
theorem complete (data : z.BoundInput A) (p : ℕ) [Fact p.Prime] :
    (Certificate.mk p z.width A (run p z.width A)).verifyInput p z.width A = true := by
  rw [Certificate.bound,Certificate.checked]
  refine ⟨⟨rfl,rfl,rfl⟩,Fact.out,⟨fun i => ⟨z.width_pos i,z.input_pos h data i⟩,?_⟩,rfl⟩
  intro i j adj
  obtain ⟨pos,eq⟩ := z.ratio_log h data i j adj
  rw [← Rat.cast_lt (K:=ℝ),Rat.cast_one,← Real.logb_lt_logb_iff
    (by norm_num : (1:ℝ) < 2) (by norm_num) pos,Real.logb_one,eq,z.gap_at i j adj]
  exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide)
    (z.width_pos i)) (z.width_pos j))) (sub_pos.mpr (z.increasing h (by omega)))

include h in
theorem verify_sound (data : z.BoundInput A) {p : ℕ} (c : Certificate d)
    (ok : c.verifyInput p z.width A = true) : p.Prime ∧ Sound z p A c.result := by
  obtain ⟨⟨ep,er,ea⟩,check⟩ := (c.bound _ _ _).mp ok
  obtain ⟨hp,_,eq⟩ := c.checked.mp check
  subst p
  let : Fact c.p.Prime := ⟨hp⟩
  change run c.p c.widths c.squares = c.result at eq
  rw [er,ea] at eq
  rw [← eq]
  exact ⟨hp,sound z h data c.p⟩

end Persistence.Replay
