import Mathlib.Algebra.Field.ZMod
import Persistence.FiniteIncidence

/-! CCXXX §6.1. At the single exchange of two adjacent drops in the
reverse word, one original residual and one annihilator are lines.
Every coordinate line can occur on each side. -/
noncomputable section
namespace Persistence.FiniteIncidence
open Module Submodule LatticeFiltration AdaptiveFlags FlagRepresentatives

variable {p n : ℕ} [Fact p.Prime] {V D : Type} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup D] [Module (ZMod p) D]
    (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (F : Flag (Fin p) n)

theorem residual_zero : residualSpace e F 0 = ⊤ := by
  obtain ⟨A,rfl⟩ := toFlag_onto F
  change decode e (kernel A 0) = ⊤
  rw [kernel_full,← space_top e,decode_space]

theorem residual_last : residualSpace e F n = ⊥ := by
  obtain ⟨A,rfl⟩ := toFlag_onto F
  change decode e (kernel A n) = ⊥
  rw [kernel_empty A n le_rfl,← space_bot e,decode_space]

theorem dual_zero :
    (residualSpace e F 0).dualAnnihilator.comap d.toLinearMap = ⊥ := by
  rw [residual_zero,dualAnnihilator_top,comap_bot,LinearMap.ker_eq_bot.mpr d.injective]

/-- At each step the inverse image of the corresponding coordinate
vector is removed from the prefix kernel. -/
theorem residual_step {k : ℕ} (lt : k < n) :
    residualSpace e F (k+1) < residualSpace e F k := by
  obtain ⟨A,rfl⟩ := toFlag_onto F
  let i : Fin n := ⟨k,lt⟩
  refine lt_of_le_not_ge (fun _ hx j hj => hx j (Nat.lt_succ_of_lt hj)) ?_
  obtain ⟨x,hx⟩ := (code e).surjective (Ordering.col A i)
  intro sub
  have H := @sub x
  rw [residual_mem,residual_mem,hx] at H
  exact Ordering.col_outside (prime p) A i (H (Ordering.col_mem A i k le_rfl))

theorem residual_rank {k : ℕ} (bound : k ≤ n) :
    finrank (ZMod p) (residualSpace e F k) = n - k := by
  have : FiniteDimensional (ZMod p) V := Module.Finite.of_injective e.toLinearMap e.injective
  let a := fun i => finrank (ZMod p) (residualSpace e F i) + i
  have anti (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) : a j ≤ a i := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      have q := finrank_lt_finrank_of_lt (residual_step e F jn)
      have := ih (by omega)
      unfold a at *
      omega
  have size : finrank (ZMod p) V = n := by
    rw [e.finrank_eq,finrank_pi,Fintype.card_fin]
  have low := anti k n bound le_rfl
  have high := anti 0 k (Nat.zero_le k) bound
  unfold a at low high
  rw [residual_zero,finrank_top,size] at high
  omega

theorem dual_rank {k : ℕ} (bound : k ≤ n) :
    finrank (ZMod p) ((residualSpace e F k).dualAnnihilator.comap d.toLinearMap) = k := by
  have : FiniteDimensional (ZMod p) V := Module.Finite.of_injective e.toLinearMap e.injective
  let U := (residualSpace e F k).dualAnnihilator
  have eq := ((U.comap d.toLinearMap).equivMapOfInjective d.toLinearMap d.injective).finrank_eq
  rw [map_comap_eq_of_surjective d.surjective] at eq
  have size : finrank (ZMod p) V = n := by
    rw [e.finrank_eq,finrank_pi,Fintype.card_fin]
  have r := Subspace.finrank_add_finrank_dualAnnihilator_eq (residualSpace e F k)
  rw [size,residual_rank e F bound] at r
  exact eq.trans (by unfold U; omega)

theorem residual_one (pos : 0 < n) :
    finrank (ZMod p) (residualSpace e F (n-1)) = 1 := by
  rw [residual_rank e F (Nat.sub_le n 1)]
  omega

theorem dual_one (pos : 0 < n) :
    finrank (ZMod p) ((residualSpace e F 1).dualAnnihilator.comap d.toLinearMap) = 1 :=
  dual_rank e d F pos

/-- Swap the requested axis with the last input coordinate. -/
theorem axis_residual (i : Fin n) : ∃ A : Mat p n, residual A (n-1) (axis i) := by
  let j : Fin n := ⟨n-1,by have := i.isLt; omega⟩
  refine ⟨swapRows i j,?_⟩
  intro k hk
  change k.val < n-1 at hk
  change exchange i j (axis i : Vec (Fin p) n) k = 0
  have ne : k ≠ j := by intro eq; subst k; exact (lt_irrefl (n-1)) hk
  by_cases eq : k = i
  · subst k
    rw [exchange_left,axis,ite_eq_right ne.symm]
  simp [exchange,axpy,diff,axis,ne,eq]

/-- Reading the requested coordinate first puts the corresponding dual
axis into the first annihilator. -/
theorem axis_annihilator (i : Fin n) :
    ∃ B : Mat p n, AdaptiveFlags.annihilator (residual B 1) (axis i) := by
  let j : Fin n := ⟨0,by have := i.isLt; omega⟩
  refine ⟨swapRows i j,?_⟩
  intro x hx
  rw [dot_axis,← exchange_right i j x]
  exact hx j Nat.zero_lt_one

end Persistence.FiniteIncidence
