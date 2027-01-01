import Persistence.Minimum

/-! CCXXX §6. Changing residue coordinates preserves the actual
modified lattices at all prefixes after a single bijection on matrix
representatives. Thus the original chain counts do not depend on the charts. -/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Pull the new coordinates back to the old ones before applying
the sampled matrix. Right translation is a permutation of GL. -/
def chartChange (e e' : Coord p n V) : Change (Mat p n) :=
  (matrix e' e).translate

theorem residual_chart (e e' : Coord p n V) (A : Mat p n) (k : ℕ) :
    residualSpace e (toFlag A) k =
      residualSpace e' (toFlag ((chartChange e e').run A)) k := by
  ext x
  rw [residual_mem,residual_mem]
  change residual A k (code e x) ↔ residual A k ((matrix e' e).act (code e' x))
  rw [matrix_apply]

variable {d : ℕ} {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (M : ∀ i, Submodule ℤ (E i))
    (e e' : ∀ i, Coord p (ranks E i) (ZMod p ⊗[ℤ] M i))
    (g : Fin d → ℝ) (selected : Fin d → Prop)

/-- One word-independent bijection works for all grades and local
counts. Neither the slope gaps nor the choice of cuts are restricted. -/
theorem separated_chart (X : Matrices (Fin p) (ranks E)) (i j : Fin d) (a b : ℕ) :
    separated M e g (forget X) i j a b ↔
      separated M e' g (forget ((productChange (fun k => chartChange (e k) (e' k))).run X)) i j a b := by
  unfold separated forget
  rw [residual_chart (e i) (e' i), residual_chart (e j) (e' j)]
  rfl

theorem survives_chart (w : List ℕ) (X : Matrices (Fin p) (ranks E)) :
    survives M e g selected w (forget X) ↔
      survives M e' g selected w (forget ((productChange (fun i => chartChange (e i) (e' i))).run X)) := by
  constructor
  · intro pass i j a b test hi hj
    exact (separated_chart M e e' g X i j a b).mp (pass i j a b test hi hj)
  · intro pass i j a b test hi hj
    exact (separated_chart M e e' g X i j a b).mpr (pass i j a b test hi hj)

theorem chart_noMore :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives M e g selected w.reverse (history (prime p) L)))
      (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives M e' g selected w.reverse (history (prime p) L))) :=
  compare_history (survives M e g selected) (survives M e' g selected)
    (productChange (fun i => chartChange (e' i) (e i)))
    (fun w X => (survives_chart M e' e g selected w X).mpr)

/-- Equality of counts in the original embedded-chain sample space,
including its interleaving multiplicities. -/
theorem chart_counts :
    ∃ a, PrimeFlags.Count (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives M e g selected w.reverse (history (prime p) L))) a ∧
      PrimeFlags.Count (PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
        (fun w L => survives M e' g selected w.reverse (history (prime p) L))) a := by
  obtain ⟨a,b,ha,hb,ab⟩ := chart_noMore M e e' g selected
  obtain ⟨c,f,hc,hf,cf⟩ := chart_noMore M e' e g selected
  have eq : a = b := le_antisymm ab ((hb.unique hc).le.trans (cf.trans (hf.unique ha).le))
  exact ⟨a,ha,eq.symm ▸ hb⟩

end Persistence.FiniteIncidence
