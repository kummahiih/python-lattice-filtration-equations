import Persistence.FlagBasis
import LatticeFiltration.PrimeFlags

/-! Integral coordinates for the recursive two-block split in PrimeFlags. -/
noncomputable section
namespace Persistence
open Module Submodule LatticeFiltration.PrimeFlags
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M : Submodule ℤ E} {U : Submodule ℝ E} {I J : Type} {p : ℕ}

structure Split (M : Submodule ℤ E) (U : Submodule ℝ E) (I J : Type) where
  e : ((I ⊕ J) → ℤ) ≃ₗ[ℤ] M
  cut : ∀ (x : Vec I) (y : Vec J), (e (pair x y) : E) ∈ U ↔ y = origin

theorem split_exists [DiscreteTopology M] [IsZLattice ℝ M] (hu : Full M U) :
    ∃ (I J : Type), Finite I ∧ Finite J ∧ Nonempty (Split M U I J) := by
  classical
  obtain ⟨K,b,fin,hb⟩ := flag_basis (fun _ : Unit => U) (fun _ => hu) (by intros; simp)
  let P (k : K) := (b k : E) ∈ U
  let I := {k // P k}
  let J := {k // ¬P k}
  let d : I ⊕ J ≃ K := Equiv.sumCompl P
  let c := b.reindex d.symm
  refine ⟨I,J,inferInstance,inferInstance,⟨⟨c.equivFun.symm,?_⟩⟩⟩
  intro x y
  let z := c.equivFun.symm (pair x y)
  have f (i : I ⊕ J) : b.repr z (d i) = pair x y i := by
    have eq := congrFun (c.equivFun.apply_symm_apply (pair x y)) i
    change c.repr z i = _ at eq
    simpa [c,Basis.repr_reindex_apply] using eq
  change z ∈ Adaptation.inside M U ↔ _
  rw [(hb ()).1,Basis.mem_span_image]
  constructor
  · intro sub
    funext j
    have k : b.repr z (d (.inr j)) = 0 := by
      by_contra h
      exact j.property (sub (Finsupp.mem_support_iff.mpr h))
    rw [f] at k
    exact k
  · rintro rfl k hk
    by_contra h
    let j : J := ⟨k,h⟩
    have a := f (.inr j)
    exact (Finsupp.mem_support_iff.mp hk) a


namespace Split
variable (s : Split M U I J)
def linMap := M.subtype.comp s.e.toLinearMap

def left : Vec I →ₗ[ℤ] E :=
  { toFun := fun x => s.linMap (pair x origin)
    map_add' := by
      intros
      rw [← map_add]
      congr 1
      funext i; cases i <;> simp [pair,origin]
    map_smul' := by
      intros
      rw [RingHom.id_apply,← map_smul]
      congr 1
      funext i; cases i <;> simp [pair,origin] }
def right : Vec J →ₗ[ℤ] E :=
  { toFun := fun y => proj U (s.linMap (pair origin y))
    map_add' := by
      intros
      rw [← map_add,← map_add]
      congr 2
      funext i; cases i <;> simp [pair,origin]
    map_smul' := by
      intros
      rw [RingHom.id_apply,← map_smul,← map_smul]
      congr 2
      funext i; cases i <;> simp [pair,origin] }

theorem right_eq (x : Vec I) (y : Vec J) :
    proj U (s.linMap (pair x y)) = s.right y := by
  have e : pair x y = pair x (origin : Vec J) + pair (origin : Vec I) y := by
    funext i; cases i <;> simp [pair,origin]
  rw [e,map_add,map_add,proj_zero.mpr (show s.linMap (pair x origin) ∈ U from (s.cut x origin).mpr rfl),zero_add]
  rfl

theorem inj : Function.Injective s.linMap := M.injective_subtype.comp s.e.injective

theorem left_inj : Function.Injective s.left := by
  intro x y h
  have e : pair x (origin : Vec J) = pair y origin := s.inj h
  exact funext fun i => congrFun e (.inl i)

theorem right_inj : Function.Injective s.right := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  exact (s.cut origin y).mp (proj_zero.mp h)


theorem span : ∀ z ∈ M, ∃ w, s.linMap w = z := by
  intro z hz
  exact ⟨s.e.symm ⟨z,hz⟩,congrArg Subtype.val (s.e.apply_symm_apply _)⟩

def encode {N : Submodule ℤ E} (d : Between M N p) : Mixed p I J where
  mem x := s.linMap x ∈ N
  closed := by
    intro x y hx hy k
    change s.linMap (x - k • y) ∈ N
    rw [map_sub,map_smul]
    exact N.sub_mem hx (N.smul_mem k hy)
  multiples := by
    intro x
    have e : mul (p : ℤ) x = p • x := by funext i; simp [LatticeFiltration.PrimeFlags.mul]
    rw [e,map_nsmul]
    exact d.lower _ (s.e x).property

end Split
end Persistence
