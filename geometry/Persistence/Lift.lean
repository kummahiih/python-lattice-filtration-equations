import Persistence.Quotient

/-! Full integral preimages in a projected block, including arbitrary
choices of lifts and arbitrary changes of local integral basis. -/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M : Submodule ℤ E} {U V T : Submodule ℝ E} {ι κ : Type}

theorem lift_rows
    (b : Basis κ ℤ (sect (quotient M U V) (block U T))) :
    ∃ x : κ → sect M V, ∀ i, proj U (x i) = (b i : E) := by
  have lift (i : κ) : ∃ z : sect M V, proj U z = (b i : E) := by
    obtain ⟨z,hz,h⟩ := quotient_mem.mp (b i).2.1
    exact ⟨⟨z,hz⟩,h⟩
  exact Classical.axiomOfChoice lift

/-- All the earlier rows and any integral lifts of a projected section
basis give an integral basis of the whole new section. -/
theorem lift_basis (ut : U ≤ T) (tv : T ≤ V)
    (a : Basis ι ℤ (sect M U)) (b : Basis κ ℤ (sect (quotient M U V) (block U T)))
    (x : κ → sect M V) (hx : ∀ i, proj U (x i) = (b i : E)) :
    ∃ c : Basis (ι ⊕ κ) ℤ (sect M T),
      (∀ i, (c (.inl i) : E) = (a i : E)) ∧ (∀ i, (c (.inr i) : E) = (x i : E)) := by
  let Q := sect (quotient M U V) (block U T)
  let L : Q →ₗ[ℤ] sect M V := b.constr ℤ x
  have right : (project M U V).comp L = Q.subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,show L (b i) = x i from b.constr_basis ℤ x i]
    exact hx i
  have projL (q : Q) : proj U (L q) = q.val := LinearMap.congr_fun right q
  have lm (q : Q) : (L q : E) ∈ sect M T :=
    ⟨(L q).2.1,(mem_block ut).mp (by rw [projL]; exact q.2.2)⟩
  let f : (sect M U × Q) →ₗ[ℤ] sect M T :=
    { toFun := fun p => ⟨p.1.val + (L p.2).val,
        (sect M T).add_mem ⟨p.1.2.1,ut p.1.2.2⟩ (lm p.2)⟩
      map_add' := by intros; ext; simp; abel
      map_smul' := by intros; ext; simp [smul_add] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,q⟩ e
    have z : v.val + (L q).val = 0 := congrArg Subtype.val e
    have eq := congrArg (proj U) z
    rw [map_add,proj_zero.mpr v.2.2,zero_add,projL,map_zero] at eq
    have eq' : q = 0 := Subtype.ext eq
    rw [eq',map_zero,coe_zero,add_zero] at z
    exact Prod.ext (Subtype.ext z) eq'
  have sur : Function.Surjective f := by
    intro z
    let q : Q := ⟨proj U z,quotient_mem.mpr ⟨z,⟨z.2.1,tv z.2.2⟩,rfl⟩,(mem_block ut).mpr z.2.2⟩
    have h : z.val - (L q).val ∈ U := by
      rw [← proj_zero,map_sub,projL]
      exact sub_self _
    refine ⟨(⟨z.val - (L q).val,M.sub_mem z.2.1 (L q).2.1,h⟩,q),Subtype.ext ?_⟩
    exact sub_add_cancel _ _
  let e := LinearEquiv.ofBijective f ⟨inj,sur⟩
  refine ⟨(a.prod b).map e,?_,?_⟩
  · intro i
    rw [Basis.map_apply,Basis.prod_apply,Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply]
    change (a i : E) + (L 0 : E) = _
    simp
  · intro i
    rw [Basis.map_apply,Basis.prod_apply,Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply]
    change (0 : E) + (L (b i) : E) = _
    rw [zero_add,show L (b i) = x i from b.constr_basis ℤ x i]

end Persistence
