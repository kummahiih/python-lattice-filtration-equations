import Persistence.Quotient

/-! Gluing projected canonical polygons without any global discovery oracle. -/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
variable {U V W T X : Submodule ℝ E} {s t : ℝ}

/-- Inverse-image version of support in a projected block. -/
structure Inside (M : Submodule ℤ E) (U V T : Submodule ℝ E) (s : ℝ) : Prop where
  full : Full M T
  lo : U ≤ T
  hi : T ≤ V
  best : ∀ X, Full M X → U ≤ X → X ≤ V → score M T s ≤ score M X s

theorem block_score (hu : Full M U) (ht : Full M T) (ut : U ≤ T) (tv : T ≤ V) (s : ℝ) :
    score (quotient M U V) (block U T) s = score M T s - score M U s := by
  have rank : dim (block U T) + dim U = dim T := by
    unfold dim
    exact_mod_cast block_rank ut
  unfold score
  rw [quotient_cost hu ht ut tv]
  linarith [congrArg (fun z : ℝ => s * z) rank]

theorem projected_support (hu : Full M U) (ut : U ≤ T) (tv : T ≤ V) :
    Inside M U V T s ↔ Supports (quotient M U V) (block U T) s := by
  constructor
  · intro b
    refine ⟨block_full ut tv b.full,fun Y hy => ?_⟩
    have y := projected_le (ut.trans tv) hy
    have yv := sup_le (ut.trans tv) (y.trans (show block U V ≤ V from inf_le_left))
    have z := block_score hu (full_lift hu hy) le_sup_left yv s
    rw [block_lift (y.trans (show block U V ≤ Uᗮ from inf_le_right))] at z
    rw [block_score hu b.full ut tv,z]
    exact sub_le_sub (b.best _ (full_lift hu hy) le_sup_left yv) le_rfl
  · intro b
    have ht := full_lift hu b.1
    rw [lift_block ut] at ht
    refine ⟨ht,ut,tv,fun Y hy uy yv => ?_⟩
    have z := b.2 _ (block_full uy yv hy)
    rw [block_score hu ht ut tv,block_score hu hy uy yv] at z
    linarith

theorem price_shift (h : score M U s ≤ score M V s)
    (lt : (t-s) * (dim V - dim U) ≤ 0) : score M U t ≤ score M V t := by
  unfold score at *
  linarith

theorem priced_submodular (hu : Full M U) (hv : Full M V) (t : ℝ) :
    score M (U ⊔ V) t + score M (U ⊓ V) t ≤ score M U t + score M V t := by
  have rank : dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V := by
    unfold dim
    exact_mod_cast U.finrank_sup_add_finrank_inf_eq V
  unfold score
  linarith [congrArg (fun z : ℝ => t * z) rank, submodular hu hv]

theorem nested (a : Supports M U s) (b : Supports M V t) (h : s < t) : U ≤ V := by
  by_contra bad
  have lt : U ⊓ V < U := lt_of_le_of_ne inf_le_left
    (fun e => bad (e.ge.trans inf_le_right))
  have p := mul_pos (sub_pos.mpr h) (sub_pos.mpr (dim_strict lt))
  have r := priced_submodular a.1 b.1 t
  have u := a.2 _ (a.1.inf b.1)
  have v := b.2 _ (a.1.sup b.1)
  unfold score at *
  linarith

theorem Vertex.chain (a : Vertex M U) (b : Vertex M V) : U ≤ V ∨ V ≤ U := by
  obtain ⟨s,t,st,l,r⟩ := a
  obtain ⟨i,j,ij,x,y⟩ := b
  rcases lt_or_ge s j with h|h
  · exact .inl (nested l y h)
  · exact .inr (nested x r ((ij.trans_le h).trans st))

theorem splice (u : Vertex M U) (v : Vertex M V) (ut : U ≤ T) (tv : T ≤ V) :
    Vertex M T ↔ Vertex (quotient M U V) (block U T) := by
  have hu := u.choose_spec.choose_spec.2.1.1
  simp only [Vertex,← projected_support hu ut tv]
  constructor
  · rintro ⟨a,b,ab,l,r⟩
    exact ⟨a,b,ab,⟨l.1,ut,tv,fun X hx _ _ => l.2 X hx⟩,
      ⟨r.1,ut,tv,fun X hx _ _ => r.2 X hx⟩⟩
  · rintro ⟨a,b,ab,l,r⟩
    rcases ut.eq_or_lt with e|ul
    · exact e ▸ u
    rcases tv.eq_or_lt with e|vl
    · exact e.symm ▸ v
    obtain ⟨i,_,_,p,_⟩ := u
    obtain ⟨j,_,_,q,_⟩ := v
    have extend : ∀ z, Inside M U V T z → Supports M T z := by
      intro z c
      have iz : i ≤ z := by
        have h := p.2 T c.full
        have k := c.best U p.1 le_rfl (ut.trans tv)
        by_contra! h'
        unfold score at *
        linarith [mul_pos (sub_pos.mpr h') (sub_pos.mpr (dim_strict ul))]
      have zj : z ≤ j := by
        have h := q.2 T c.full
        have k := c.best V q.1 (ut.trans tv) le_rfl
        by_contra! h'
        unfold score at *
        linarith [mul_pos (sub_pos.mpr h') (sub_pos.mpr (dim_strict vl))]
      refine ⟨c.full,fun X hx => ?_⟩
      have f := hu.sup hx
      have lo := price_shift (p.2 _ (hu.inf hx)) (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr iz) (sub_nonpos.mpr (dim_mono inf_le_left)))
      have hi := price_shift (q.2 _ (q.1.sup f)) (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr zj) (sub_nonneg.mpr (dim_mono le_sup_left)))
      have mid := c.best _ (q.1.inf f) (le_inf (ut.trans tv) le_sup_left) inf_le_left
      linarith [priced_submodular hu hx z,priced_submodular q.1 f z]
    exact ⟨a,b,ab,extend a l,extend b r⟩
end Persistence
