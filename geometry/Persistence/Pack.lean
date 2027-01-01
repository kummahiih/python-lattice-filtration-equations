import Persistence.Survival

/-! Integral coordinates for successive projected blocks. Lifting a
prescribed basis of the tail preserves arbitrary skew at the cut. -/
noncomputable section
namespace Persistence.Packing
open Module Submodule LatticeFiltration.PrimeFlags
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U V W : Submodule ℝ E} {I J : Type} {p : ℕ}

theorem successive (M : Submodule ℤ E) (uv : U ≤ V) (vw : V ≤ W) :
    quotient (quotient M U ⊤) V W = quotient M V W := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := quotient_mem.mp hx
    obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hy.1
    rw [proj_comp uv]
    exact quotient_mem.mpr ⟨z,⟨hz.1,by
      simpa using W.add_mem hy.2 (uv.trans vw (U.starProjection_apply_mem z))⟩,rfl⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hx
    exact quotient_mem.mpr ⟨proj U z,⟨quotient_mem.mpr ⟨z,⟨hz.1,mem_top⟩,rfl⟩,
      ((mem_block (uv.trans vw)).mpr hz.2).1⟩,proj_comp uv _⟩

abbrev Chart (M : Submodule ℤ E) (I : Type) := (I → ℤ) ≃ₗ[ℤ] M

def flat (c : Chart M I) := M.subtype.comp c.toLinearMap

theorem onto (c : Chart M I) (x : E) (hx : x ∈ M) : ∃ w, flat c w = x :=
  ⟨c.symm ⟨x,hx⟩,congrArg Subtype.val (c.apply_symm_apply ⟨x,hx⟩)⟩

theorem flat_inj (c : Chart M I) : Function.Injective (flat c) :=
  M.injective_subtype.comp c.injective

theorem lift_right [Finite J] (b : Chart (quotient M U ⊤) J) :
    ∃ t : (J → ℤ) →ₗ[ℤ] M, ∀ y, proj U (t y) = flat b y := by
  let f : M →ₗ[ℤ] quotient M U ⊤ := ((proj U).comp M.subtype).codRestrict _ (fun x =>
    quotient_mem.mpr ⟨x.val,⟨x.2,mem_top⟩,rfl⟩)
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨x,hx,e⟩ := quotient_mem.mp z.2
    exact ⟨⟨x,hx.1⟩,Subtype.ext e⟩
  obtain ⟨t,e⟩ := Module.projective_lifting_property f b.toLinearMap onto
  exact ⟨t,fun y => congrArg Subtype.val (DFunLike.congr_fun e y)⟩


/-- Glue *prescribed* coordinates on both sides. No metric orthogonality
of the chosen lifts or unimodular splitting hypothesis is needed. -/
theorem glue [Finite J] (a : Chart (sect M U) I) (b : Chart (quotient M U ⊤) J) :
    ∃ s : Split M U I J, s.left = flat a ∧ s.right = flat b := by
  obtain ⟨t,ht⟩ := lift_right b
  let f : (I ⊕ J → ℤ) →ₗ[ℤ] E :=
    { toFun := fun w => flat a (w ∘ Sum.inl) + (t (w ∘ Sum.inr)).val
      map_add' := by
        intro x y
        change flat a (x ∘ Sum.inl + y ∘ Sum.inl) + (t (x ∘ Sum.inr + y ∘ Sum.inr)).val = _
        rw [map_add,map_add,Submodule.coe_add]
        abel
      map_smul' := by
        intro c x
        change flat a (c • (x ∘ Sum.inl)) + (t (c • (x ∘ Sum.inr))).val = _
        rw [map_smul,map_smul,Submodule.coe_smul,RingHom.id_apply,smul_add] }
  have eq (x : Vec I) (y : Vec J) : f (pair x y) = flat a x + (t y).val := rfl
  have cut (x : Vec I) (y : Vec J) : proj U (f (pair x y)) = flat b y := by
    rw [eq,map_add,proj_zero.mpr (show flat a x ∈ U from (a x).property.2),zero_add,ht]
  have sub (w) : f w ∈ M :=
    M.add_mem (a (w ∘ Sum.inl)).property.1 (t (w ∘ Sum.inr)).property
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w e
    obtain ⟨x,y,rfl⟩ := decompose w
    have z := cut x y
    rw [e,map_zero] at z
    have ty : y = 0 := flat_inj b (z.symm.trans (map_zero _).symm)
    subst y
    rw [eq,map_zero,coe_zero,add_zero] at e
    have tx : x = 0 := flat_inj a (e.trans (map_zero _).symm)
    subst x
    funext j
    cases j <;> rfl
  have onto' : Function.Surjective (f.codRestrict M sub) := by
    intro z
    obtain ⟨y,ey⟩ := onto b (proj U z) (quotient_mem.mpr ⟨z.val,⟨z.2,mem_top⟩,rfl⟩)
    have m : z.val - (t y).val ∈ sect M U :=
      ⟨M.sub_mem z.2 (t y).2,proj_zero.mp (by rw [map_sub,ht,ey,sub_self])⟩
    obtain ⟨x,ex⟩ := onto a _ m
    exact ⟨pair x y,Subtype.ext (show f (pair x y) = z.val by rw [eq,ex,sub_add_cancel])⟩
  let e := LinearEquiv.ofBijective (f.codRestrict M sub)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),onto'⟩
  have test (x : Vec I) (y : Vec J) : (e (pair x y) : E) ∈ U ↔ y = origin := by
    change f (pair x y) ∈ U ↔ y = 0
    rw [← proj_zero,cut]
    exact ⟨fun h => flat_inj b (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩
  let s : Split M U I J := ⟨e,test⟩
  refine ⟨s,LinearMap.ext fun x => ?_,LinearMap.ext fun y => cut origin y⟩
  change f (pair x 0) = flat a x
  rw [eq,map_zero,coe_zero,add_zero]


def change (c : Chart M I) (f : Coordinates I J) : Chart M J :=
  (({ toFun := fun y => y ∘ f.move
      invFun := fun x => x ∘ f.back
      left_inv := fun y => by funext j; simp [f.right]
      right_inv := fun x => by funext i; simp [f.left]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : (J → ℤ) ≃ₗ[ℤ] (I → ℤ))).trans c

theorem realize_change (c : Chart M I) (f : Coordinates I J) (S : Intermediate p J) :
    realize (flat (change c f)) S = realize (flat c) (reorder f.reverse S) := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    refine ⟨y ∘ f.move,?_,rfl⟩
    change S.mem (fun j => y (f.move (f.back j)))
    simpa only [f.right]
  · rintro ⟨z,h,rfl⟩
    refine ⟨z ∘ f.back,h,?_⟩
    change flat c (fun i => z (f.back (f.move i))) = flat c z
    simp [f.left]

theorem finite_blocks (ns : List ℕ) : Finite (Blocks ns) := by
  induction ns with
  | nil => exact inferInstanceAs (Finite Empty)
  | cons n ns ih =>
    let f := toCoord n
    have : Finite (LatticeFiltration.PrimeFlags.Coord n) :=
      Finite.of_surjective f.move (fun y => ⟨f.back y,f.right y⟩)
    exact inferInstanceAs (Finite (LatticeFiltration.PrimeFlags.Coord n ⊕ Blocks ns))


theorem restrict_tail (M : Submodule ℤ E) (uv : U ≤ V) :
    sect (quotient M U ⊤) V = quotient M U V := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hx.1
    exact quotient_mem.mpr ⟨z,⟨hz.1,by
      simpa using V.add_mem hx.2 (uv (U.starProjection_apply_mem z))⟩,rfl⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := quotient_mem.mp hx
    exact ⟨quotient_mem.mpr ⟨z,⟨hz.1,mem_top⟩,rfl⟩,((mem_block uv).mpr hz.2).1⟩

theorem front_section (c : Chart (quotient M U ⊤) I) (S : Intermediate p I) :
    quotient (realize (flat c) S) U V = sect (realize (flat c) S) V := by
  have fix (x) (hx : x ∈ realize (flat c) S) : proj U x = x := by
    obtain ⟨w,_,rfl⟩ := hx
    obtain ⟨z,_,e⟩ := quotient_mem.mp (c w).2
    change proj U z = flat c w at e
    rw [← e,proj_comp le_rfl]
  ext x
  rw [quotient_mem]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [fix z hz.1]
  · exact fun h => ⟨x,h,fix x h.1⟩

theorem attach [Finite J] (uv : U ≤ V)
    (a : Chart (quotient M U V) I) (b : Chart (quotient M V ⊤) J) :
    ∃ c : Chart (quotient M U ⊤) (I ⊕ J), ∀ S : Mixed p I J,
      quotient (realize (flat c) S) U V = realize (flat a) (first S) ∧
      quotient (realize (flat c) S) V ⊤ = realize (flat b) (second S) := by
  let l := a.trans (LinearEquiv.ofEq _ _ (restrict_tail M uv).symm)
  let r := b.trans (LinearEquiv.ofEq _ _ (successive M uv le_top).symm)
  obtain ⟨s,hL,hR⟩ := glue l r
  refine ⟨s.e,fun S => ⟨?_,?_⟩⟩
  · rw [front_section]
    exact (s.section_eq S).trans (congrArg (fun t => realize t (first S)) hL)
  · exact (s.projected_eq S).trans (congrArg (fun t => realize t (second S)) hR)

theorem final_chart (e : U = ⊤) : Nonempty (Chart (quotient M U ⊤) Empty) := by
  subst U
  have zero : quotient M ⊤ ⊤ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨z,_,rfl⟩ := quotient_mem.mp hx
    exact proj_zero.mpr mem_top
  rw [zero]
  exact ⟨LinearEquiv.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩

end Persistence.Packing
