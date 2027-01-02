import Persistence.Circuit

/-!
The integral coordinate-free volume bound of CCXXX §2, used at both
endpoints of the Gram deformation. The section need not be saturated.
-/
noncomputable section
namespace Persistence.Deformation
open Matrix Finset Polynomial
open scoped Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A : Matrix ι κ ℝ}

private def minor (A : Matrix ι κ ℝ) (s : Finset ι) :=
  ((A * Aᵀ).submatrix (Subtype.val : s → ι) Subtype.val).det

/-- Cauchy–Binet in the required rectangular form. -/
private theorem expansion (A : Matrix ι κ ℝ) (size : Fintype.card κ ≤ Fintype.card ι) :
    (Aᵀ * A).det = ∑ s ∈ univ.powersetCard (Fintype.card κ), minor A s := by
  have e := (A * Aᵀ).charpoly_coeff_eq_sum_minors _ size
  have c := coeff_X_pow_mul (Aᵀ * A).charpoly (Fintype.card ι - Fintype.card κ) 0
  rw [zero_add] at c
  rw [charpoly_mul_comm_of_le _ _ size,c] at e
  rw [det_eq_sign_charpoly_coeff,e,← mul_assoc,← sq,← pow_mul,mul_comm (Fintype.card κ) 2,
    pow_mul,neg_one_sq,one_pow,one_mul]
  rfl

omit [Fintype ι] in
private theorem minor_eq (A : Matrix ι κ ℝ) {s : Finset ι} (e : κ ≃ s) :
    minor A s = (A.submatrix (fun i => (e i).val) id).det ^ 2 := by
  unfold minor
  rw [← det_submatrix_equiv_self e,submatrix_submatrix,
    submatrix_mul _ _ _ id _ Function.bijective_id, ← transpose_submatrix,
    det_mul,det_transpose,sq]
  rfl

private theorem integral_minor (A : Matrix ι κ ℝ) (integral : ∀ i j, ∃ z : ℤ, (z:ℝ) = A i j)
    {s : Finset ι} (hs : s ∈ univ.powersetCard (Fintype.card κ)) :
    minor A s = 0 ∨ 1 ≤ minor A s := by
  let e := Fintype.equivOfCardEq (show Fintype.card κ = Fintype.card s by
    rw [Fintype.card_coe,(mem_powersetCard.mp hs).2])
  choose f hf using integral
  let D : Matrix κ κ ℤ := Matrix.of fun i j => f (e i).val j
  have ed : (Int.castRingHom ℝ) D.det = (A.submatrix (fun i => (e i).val) id).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => hf _ _)
  rw [minor_eq A e,← ed, Int.coe_castRingHom]
  by_cases z : D.det = 0
  · left; simp [z]
  right
  change (1:ℝ) ≤ (D.det:ℝ) ^ 2
  exact_mod_cast (show 1 ≤ D.det ^ 2 by
    have := sq_pos_of_ne_zero z
    omega)

private theorem pivot (A : Matrix ι κ ℝ) {s : Finset ι}
    (hs : s ∈ univ.powersetCard (Fintype.card κ)) :
    minor A s ≠ 0 ↔
      ∀ x y, (∀ i ∈ s, (A *ᵥ x) i = (A *ᵥ y) i) → x = y := by
  let e := Fintype.equivOfCardEq (show Fintype.card κ = Fintype.card s by
    rw [Fintype.card_coe,(mem_powersetCard.mp hs).2])
  rw [minor_eq A e, (pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)), ← isUnit_iff_ne_zero,
    ← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  refine ⟨fun h x y he => h (funext fun i => he _ (e i).property),?_⟩
  intro h x y he
  refine h x y (fun i hi => ?_)
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have q : (A *ᵥ x) (e j).val = (A *ᵥ y) (e j).val := congrFun he j
  rwa [hj] at q

private theorem exchange (no : ∀ i x, A *ᵥ x ≠ Pi.single i 1)
    {s : Finset ι} (hs : s ∈ univ.powersetCard (Fintype.card κ)) (nz : minor A s ≠ 0)
    (i : s) : ∃ t ∈ univ.powersetCard (Fintype.card κ), minor A t ≠ 0 ∧
      ∀ k : s, k.val ∈ t ↔ k ≠ i := by
  let e := Fintype.equivOfCardEq (show Fintype.card κ = Fintype.card s by
    rw [Fintype.card_coe,(mem_powersetCard.mp hs).2])
  let B := A.submatrix (fun k => (e k).val) id
  have un : IsUnit B.det := isUnit_iff_ne_zero.mpr ((pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (by change (A.submatrix (fun k => (e k).val) id).det ^ 2 ≠ 0; rwa [← minor_eq A e]))
  let u := B⁻¹ *ᵥ Pi.single (e.symm i) 1
  have hu : B *ᵥ u = Pi.single (e.symm i) 1 := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv B un,one_mulVec]
  have at_s (k : s) : (A *ᵥ u) k.val = if k = i then 1 else 0 := by
    have q : (A *ᵥ u) (e (e.symm k)).val = (Pi.single (e.symm i) 1 : κ → ℝ) (e.symm k) :=
      congrFun hu (e.symm k)
    simpa [Pi.single_apply] using q
  obtain ⟨j,hj,hj'⟩ : ∃ j ∉ s, (A *ᵥ u) j ≠ 0 := by
    by_contra! h
    apply no i.val u
    funext j
    rw [Pi.single_apply]
    by_cases hj : j ∈ s
    · simpa only [Subtype.ext_iff] using at_s ⟨j,hj⟩
    rw [h j hj,ite_eq_right (show j ≠ i.val from fun he => hj (he ▸ i.property))]
  let t := insert j (s.erase i.val)
  have st : t ∈ univ.powersetCard (Fintype.card κ) := by
    have h := (mem_powersetCard.mp hs).2
    have := card_pos.mpr (show s.Nonempty from ⟨_,i.property⟩)
    unfold t
    rw [mem_powersetCard,card_insert_of_notMem
      (fun h => hj (mem_erase.mp h).2),card_erase_of_mem i.property]
    exact ⟨subset_univ _,by omega⟩
  have char (k : s) : k.val ∈ t ↔ k ≠ i := by
    simp [t,show k.val ≠ j from fun he => hj (he ▸ k.property)]
  refine ⟨t,st,(pivot A st).mpr ?_,char⟩
  intro x y he
  let w := x - y
  have hw (k : ι) (hk : k ∈ t) : (A *ᵥ w) k = 0 := by
    unfold w
    rw [mulVec_sub,Pi.sub_apply,he _ hk,sub_self]
  let c := (A *ᵥ w) i.val
  have eq : w = c • u := by
    apply (pivot A hs).mp nz
    intro k hk
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,at_s ⟨k,hk⟩]
    split_ifs with h
    · rw [mul_one,show k = i.val from congrArg Subtype.val h]
    rw [mul_zero]
    exact hw k ((char ⟨k,hk⟩).mpr h)
  have h := hw j (mem_insert_self _ _)
  rw [eq,mulVec_smul,Pi.smul_apply,smul_eq_mul] at h
  have cz := (mul_eq_zero.mp h).resolve_right hj'
  exact sub_eq_zero.mp (eq.trans (by rw [cz,zero_smul]))

omit [DecidableEq ι] [DecidableEq κ] in
theorem frame_positive (inj : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self A inj

/-- An integral frame avoiding every coordinate axis has squared volume
at least its rank plus one. Each exchanged pivot gives a distinct term. -/
theorem coordinate_free (inj : Function.Injective A.mulVec)
    (integral : ∀ i j, ∃ z : ℤ, (z:ℝ) = A i j) (no : ∀ i x, A *ᵥ x ≠ Pi.single i 1) :
    (Fintype.card κ:ℝ) + 1 ≤ (Aᵀ * A).det := by
  have size := (mulVec_injective_iff.mp inj).fintype_card_le_finrank
  rw [Module.finrank_pi] at size
  have nz := (frame_positive inj).det_pos.ne'
  rw [expansion A size] at nz ⊢
  obtain ⟨s,hs,n⟩ := exists_ne_zero_of_sum_ne_zero nz
  choose t ht h using exchange no hs n
  have unique : Function.Injective t := by
    intro i j e
    by_contra ne
    have mem := (h j).2 i |>.mpr ne
    rw [← e,(h i).2] at mem
    exact mem rfl
  have add : s ∉ univ.image t := by
    intro bad
    obtain ⟨i,_,e⟩ := mem_image.mp bad
    exact (h i).2 i |>.mp (e.symm ▸ i.property) <| rfl
  let T := insert s (univ.image t)
  have good (x) (hx : x ∈ T) : x ∈ univ.powersetCard (Fintype.card κ) ∧ minor A x ≠ 0 := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨hs,n⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨ht i,(h i).1⟩
  calc
    _ = ∑ _x ∈ T, (1:ℝ) := by
      unfold T
      rw [sum_const,card_insert_of_notMem add,card_image_of_injective _ unique,card_univ,
        Fintype.card_coe,(mem_powersetCard.mp hs).2,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
    _ ≤ ∑ x ∈ T, minor A x := sum_le_sum (fun x hx =>
      (integral_minor A integral (good _ hx).1).resolve_left (good _ hx).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ hx => (good _ hx).1) (by
      intro i hi _
      rcases integral_minor A integral hi with hz|ho
      · exact hz.ge
      exact zero_le_one.trans ho)

end Persistence.Deformation
