import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
CCXXX §5. Simultaneous adaptation over a PID, including ℤ and fields.
The ambient module can be the lattice itself. Joins are then actual
integral sums. The hypothesis on saturation is needed for lifting
bases and must be proved geometrically in the application.
-/

open Module Submodule
namespace Persistence.Adaptation

variable {R M ι : Type} [CommRing R]
  [AddCommGroup M] [Module R M]

/-- One basis of the ambient module, with a set of indices for each generator. -/
def Adapted (A : ι → Submodule R M) : Prop :=
  ∃ (κ : Type) (b : Basis κ R M) (S : ι → Set κ),
    ∀ i, A i = span R (b '' S i)

def Saturated (L : Submodule R M) : Prop :=
  ∀ (r : R), r ≠ 0 → ∀ x : M, r • x ∈ L → x ∈ L

noncomputable def meet (A : ι → Submodule R M) (C : Set ι) :=
  ⨅ i ∈ C, A i

noncomputable def join (A : ι → Submodule R M) (J : Set ι) :=
  ⨆ i ∈ J, A i

noncomputable def overlap (A : ι → Submodule R M) (C : Set ι) :=
  ⨆ i ∉ C, meet A C ⊓ A i

/-- A saturated submodule has a complement, obtained by lifting a basis
of the torsion-free quotient. -/
theorem complement [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] {L : Submodule R M} (hs : Saturated L) :
    ∃ K : Submodule R M, IsCompl L K := by
  have : Module.Free R (M ⧸ L) := by
    rw [Module.free_iff_isTorsionFree, Module.isTorsionFree_iff_smul_eq_zero]
    intro r y h
    obtain ⟨x, rfl⟩ := L.mkQ_surjective y
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    rw [← map_smul] at h
    exact (Quotient.mk_eq_zero L).mpr (hs r hr x ((Quotient.mk_eq_zero L).mp h))
  obtain ⟨g, hg⟩ := L.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.mkQ_surjective)
  have he (y : M ⧸ L) : L.mkQ (g y) = y := LinearMap.congr_fun hg y
  refine ⟨LinearMap.range g, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ hx ⟨y, rfl⟩
    have hz : y = 0 := (he y).symm.trans ((Quotient.mk_eq_zero L).mpr hx)
    simp [hz]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr ⟨x - g (L.mkQ x), ?_, _, ⟨L.mkQ x, rfl⟩, sub_add_cancel _ _⟩
    apply (Quotient.mk_eq_zero L).mp
    change L.mkQ _ = 0
    rw [map_sub, he, sub_self]

variable (A : ι → Submodule R M)

theorem meet_le {C : Set ι} {i : ι} (hi : i ∈ C) : meet A C ≤ A i :=
  iInf₂_le i hi

theorem le_join {C : Set ι} {i : ι} (hi : i ∈ C) : A i ≤ join A C :=
  le_iSup₂ (f := fun i (_ : i ∈ C) => A i) i hi

theorem meet_insert (C : Set ι) (i : ι) :
    meet A (insert i C) = meet A C ⊓ A i := by
  ext x
  simp [meet, and_comm]

theorem overlap_le (C : Set ι) : overlap A C ≤ meet A C :=
  iSup₂_le fun _ _ => inf_le_left

/-- A summand chosen in one intersection is disjoint from all summands
whose label has an index outside that intersection. Peel off a minimal
label to obtain independence of the whole family. -/
theorem independent [Finite ι] (W : Set ι → Submodule R M)
    (below : ∀ C, W C ≤ meet A C)
    (apart : ∀ C, Disjoint (W C) (join A Cᶜ)) :
    iSupIndep W := by
  classical
  let := Fintype.ofFinite ι
  rw [iSupIndep_iff_supIndep_univ]
  suffices ∀ s : Finset (Set ι), s.SupIndep W from this _
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · exact h ▸ Finset.supIndep_empty _
    obtain ⟨C, hC, hmin⟩ := Finset.exists_minimal h
    have hd : (s.erase C).sup W ≤ join A Cᶜ := by
      apply Finset.sup_le
      intro B hB
      obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hB
      have hn : ¬B ⊆ C := fun hbc => hne (le_antisymm hbc (hmin hb hbc))
      obtain ⟨i, hi, ho⟩ := Set.not_subset.mp hn
      exact (below B).trans ((meet_le A hi).trans (le_join A (Set.mem_compl ho)))
    have hh := (ih _ (Finset.erase_ssubset hC)).insert ((apart C).mono_right hd)
    rwa [Finset.insert_erase hC] at hh

/-- Expand intersections by repeated substitution of the quotient lifts.
No dimension subtraction or freeness of a sum is used here. -/
theorem expansion [Finite ι] (W : Set ι → Submodule R M)
    (split : ∀ C, meet A C = W C ⊔ overlap A C) (C : Set ι) :
    meet A C ≤ ⨆ B : Set ι, ⨆ _ : C ⊆ B, W B := by
  induction C using WellFoundedGT.induction with
  | ind C ih =>
    rw [split C]
    refine sup_le (le_iSup₂ (f := fun B (_ : C ⊆ B) => W B) C (Set.Subset.refl _)) ?_
    apply iSup₂_le
    intro i hi
    rw [← meet_insert]
    refine (ih _ (Set.ssubset_insert hi)).trans ?_
    exact iSup₂_le fun B hB => le_iSup₂ (f := fun B (_ : C ⊆ B) => W B) B ((Set.subset_insert i C).trans hB)

/-- Lift a basis at each incidence pattern. The only sums that must
be known to be saturated are the sums inside those intersections.
Even the distribution test need only be imposed on complementary
pairs of index sets. -/
theorem adapted_of_test [Finite ι] [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R M] [Module.Free R M]
    (dist : ∀ C, meet A C ⊓ join A Cᶜ ≤ overlap A C)
    (sat : ∀ C, Saturated (overlap A C)) : Adapted A := by
  classical
  choose K hK using fun C => complement (sat C)
  let W := fun C => meet A C ⊓ K C
  have below (C) : W C ≤ meet A C := inf_le_left
  have split (C) : meet A C = W C ⊔ overlap A C := by
    unfold W
    rw [inf_sup_assoc_of_le _ (overlap_le A C), (hK C).symm.sup_eq_top, inf_top_eq]
  have apart (C) : Disjoint (W C) (join A Cᶜ) := by
    rw [disjoint_iff_inf_le]
    exact le_trans (le_inf (inf_le_left.trans inf_le_right)
        ((inf_le_inf (below C) le_rfl).trans (dist C)))
      (hK C).symm.disjoint.le_bot
  have all : iSup W = ⊤ := by
    apply top_unique
    have h := expansion A W split ∅
    simpa [meet] using h
  have internal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mpr
    ⟨independent A W below apart, all⟩
  let b := fun C => (Submodule.basisOfPid (Module.Free.chooseBasis R M) (W C)).2
  let B := internal.collectedBasis b
  refine ⟨_, B, fun i => {k | i ∈ k.1}, fun i => le_antisymm ?_ ?_⟩
  · have hi : meet A {i} = A i := by simp [meet]
    refine (hi ▸ expansion A W split {i} : A i ≤ _).trans ?_
    apply iSup₂_le
    intro C hC
    have eq : span R ((W C).subtype '' Set.range (b C)) = W C := by
      rw [Submodule.span_image, (b C).span_eq, Submodule.map_top, range_subtype]
    refine eq.ge.trans (span_mono ?_)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨⟨C, k⟩, hC (Set.mem_singleton i), by simp [B, internal.collectedBasis_coe]⟩
  · refine span_le.mpr ?_
    rintro _ ⟨⟨C, k⟩, hi, rfl⟩
    have hm : B ⟨C, k⟩ ∈ W C := by
      simp only [B, internal.collectedBasis_coe]
      exact (b C k).property
    exact meet_le A hi (below C hm)

section Coordinate
variable {κ : Type} (b : Basis κ R M)

theorem coordinate_meet (S : ι → Set κ) (C : Set ι) :
    meet (fun i => span R (b '' S i)) C = span R (b '' {t | ∀ i ∈ C, t ∈ S i}) := by
  ext x
  simp only [meet, Submodule.mem_iInf, b.mem_span_image, Set.subset_def, Set.mem_ofPred_eq]
  grind

theorem coordinate_join (S : ι → Set κ) (J : Set ι) :
    join (fun i => span R (b '' S i)) J = span R (b '' {t | ∃ i ∈ J, t ∈ S i}) := by
  have he : {t | ∃ i ∈ J, t ∈ S i} = ⋃ i ∈ J, S i := by ext; simp
  simp only [he, Set.image_iUnion, Submodule.span_iUnion, join]

theorem coordinate_inf (s t : Set κ) :
    span R (b '' s) ⊓ span R (b '' t) = span R (b '' (s ∩ t)) := by
  ext x
  simp only [Submodule.mem_inf, b.mem_span_image, Set.subset_inter_iff]

theorem coordinate_saturated [IsDomain R] (s : Set κ) : Saturated (span R (b '' s)) := by
  intro r hr x h
  rw [b.mem_span_image, map_smul] at h
  rw [b.mem_span_image]
  intro t ht
  apply h
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at ht ⊢
  exact mul_ne_zero hr ht
end Coordinate

/-- All pairs of index sets satisfy the identity for an adapted family.
No disjointness restriction is needed in this direction. -/
theorem identities [IsDomain R] (adapt : Adapted A) (C J : Set ι) :
    meet A C ⊓ join A J = join (fun i => meet A C ⊓ A i) J ∧
    Saturated (join (fun i => meet A C ⊓ A i) J) := by
  obtain ⟨κ, b, S, hS⟩ := adapt
  rw [show A = fun i => span R (b '' S i) from funext hS]
  simp_rw [coordinate_meet, coordinate_join, coordinate_inf]
  rw [coordinate_join]
  refine ⟨?_, coordinate_saturated _ _⟩
  congr 2
  ext t
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  grind

/-- Integral simultaneous adaptation over a PID, including ℤ. -/
theorem adapted_iff [Finite ι] [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R M] [Module.Free R M] :
    Adapted A ↔ ∀ C, meet A C ⊓ join A Cᶜ = overlap A C ∧ Saturated (overlap A C) := by
  constructor
  · intro h C
    exact identities A h C Cᶜ
  · intro h
    exact adapted_of_test A (fun C => (h C).1.le) (fun C => (h C).2)

/-- The vector-space form of the criterion in §5. -/
theorem field_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Finite ι] [Module.Finite K V] (F : ι → Submodule K V) :
    Adapted F ↔ ∀ C J, Disjoint C J →
      meet F C ⊓ join F J = join (fun i => meet F C ⊓ F i) J := by
  constructor
  · exact fun h C J _ => (identities F h C J).1
  · intro h
    apply adapted_of_test F
    · exact fun C => (h C Cᶜ disjoint_compl_right).le
    · intro C r hr x hx
      simpa only [inv_smul_smul₀ hr] using (overlap F C).smul_mem r⁻¹ hx

/-- The two-against-two identity follows from distributing a single
sum over intersections. This is the dual test in the proof of §5.1. -/
theorem distribute_pair
    (dual : ∀ i C, i ∉ C → A i ⊔ meet A C = meet (fun j => A i ⊔ A j) C)
    (C : Set ι) (i j : ι) (hi : i ∉ C) (hne : i ≠ j) :
    meet A C ⊓ (A i ⊔ A j) = (meet A C ⊓ A i) ⊔ (meet A C ⊓ A j) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left)
    (inf_le_inf_left _ le_sup_right))
  rw [inf_sup_assoc_of_le _ inf_le_left]
  refine le_inf inf_le_left ?_
  rw [← meet_insert, dual i _ (by simp [hne, hi]), meet_insert]
  refine le_inf (le_iInf₂ ?_) inf_le_right
  exact fun k hk => inf_le_left.trans ((meet_le A hk).trans le_sup_right)

/-- For at most four spaces the single-against-many tests on both
sides suffice for every disjoint pair of index sets. -/
theorem four_identities [Finite ι] (size : Nat.card ι ≤ 4)
    (primal : ∀ i J, i ∉ J → A i ⊓ join A J = join (fun j => A i ⊓ A j) J)
    (dual : ∀ i C, i ∉ C → A i ⊔ meet A C = meet (fun j => A i ⊔ A j) C)
    (C J : Set ι) (d : Disjoint C J) :
    meet A C ⊓ join A J = join (fun i => meet A C ⊓ A i) J := by
  have bound : C.ncard + J.ncard ≤ 4 := by
    rw [← Set.ncard_union_eq d]
    exact (Set.ncard_le_card _).trans size
  have cases : C.ncard = 0 ∨ C.ncard = 1 ∨ J.ncard = 0 ∨ J.ncard = 1 ∨ J.ncard = 2 := by omega
  rcases cases with h | h | h | h | h
  · have := (Set.ncard_eq_zero (s := C)).mp h
    subst C
    simp [meet, join]
  · obtain ⟨i, rfl⟩ := Set.ncard_eq_one.mp h
    simpa [meet] using primal i J (by simpa using d)
  · have := (Set.ncard_eq_zero (s := J)).mp h
    subst J
    simp [join]
  · obtain ⟨i, rfl⟩ := Set.ncard_eq_one.mp h
    simp [join]
  · obtain ⟨i, j, hne, rfl⟩ := Set.ncard_eq_two.mp h
    have hi : i ∉ C := fun h => Set.disjoint_left.mp d h (Set.mem_insert _ _)
    simpa only [join, iSup_insert, iSup_singleton] using distribute_pair A dual C i j hi hne

section Lattice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E)

/-- The integral section expressed in the lattice itself. -/
noncomputable def inside (U : Submodule ℝ E) : Submodule ℤ L :=
  (U.restrictScalars ℤ).comap L.subtype

/-- Rationality of a subspace with respect to L. -/
def RationalSection (U : Submodule ℝ E) : Prop :=
  span ℝ ((inside L U).map L.subtype : Set E) = U

theorem inside_saturated (U : Submodule ℝ E) : Saturated (inside L U) := by
  intro r hr x h
  change r • (x : E) ∈ U at h
  rw [← Int.cast_smul_eq_zsmul ℝ] at h
  have nr : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  change (x : E) ∈ U
  simpa only [inv_smul_smul₀ nr] using U.smul_mem (r : ℝ)⁻¹ h

variable (F : ι → Submodule ℝ E)

theorem inside_meet (C : Set ι) :
    inside L (meet F C) = meet (fun i => inside L (F i)) C := by
  ext x
  change (x : E) ∈ meet F C ↔ _
  simp only [meet, Submodule.mem_iInf]
  rfl

theorem join_inside_le (J : Set ι) :
    join (fun i => inside L (F i)) J ≤ inside L (join F J) := by
  exact iSup₂_le fun i hi x hx => le_join F hi (show (x : E) ∈ F i from hx)

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

theorem inside_coordinate {κ : Type} (b : Basis κ ℤ L) (S : Set κ) :
    inside L (span ℝ ((b.ofZLatticeBasis ℝ L) '' S)) = span ℤ (b '' S) := by
  ext x
  change (x : E) ∈ span ℝ (_ '' S) ↔ _
  simp only [Basis.mem_span_image, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    Basis.ofZLatticeBasis_repr_apply, Ne, Int.cast_eq_zero]

/-- The arithmetic condition is equality of an integral sum with
the entire section in its real span. It cannot be replaced by real
dimension equality. -/
def ExactSums : Prop := ∀ C : Set ι,
  inside L (join (fun i => meet F C ⊓ F i) Cᶜ) =
    overlap (fun i => inside L (F i)) C

/-- Euclidean lattice form of the simultaneous basis criterion. -/
theorem lattice_iff [Finite ι] (full : ∀ i, RationalSection L (F i)) :
    Adapted (fun i => inside L (F i)) ↔
      (∀ C J, Disjoint C J → meet F C ⊓ join F J = join (fun i => meet F C ⊓ F i) J) ∧
      ExactSums L F := by
  constructor
  · rintro ⟨κ, b, S, h⟩
    change ∀ i, inside L (F i) = span ℤ (b '' S i) at h
    have hr (i) : F i = span ℝ (b.ofZLatticeBasis ℝ L '' S i) := by
      calc
        F i = span ℝ ((inside L (F i)).map L.subtype : Set E) := (full i).symm
        _ = _ := by
          rw [h, map_span, span_span_of_tower, Set.image_image]
          congr 2
          exact funext fun j => (b.ofZLatticeBasis_apply ℝ L j).symm
    refine ⟨(field_iff F).mp ⟨κ, _, S, hr⟩, ?_⟩
    intro C
    unfold overlap
    rw [show (fun i => inside L (F i)) = fun i => span ℤ (b '' S i) from funext h]
    rw [show F = fun i => span ℝ (b.ofZLatticeBasis ℝ L '' S i) from funext hr]
    simp_rw [coordinate_meet, coordinate_inf, coordinate_join, inside_coordinate]
    exact (coordinate_join b (fun i => {t | ∀ j ∈ C, t ∈ S j} ∩ S i) Cᶜ).symm
  · rintro ⟨hd, hs⟩
    apply adapted_of_test
    · intro C
      rw [← hs C, ← hd C Cᶜ disjoint_compl_right, ← inside_meet]
      exact inf_le_inf le_rfl (join_inside_le L F Cᶜ)
    · intro C
      rw [← hs C]
      exact inside_saturated _ _

end Lattice
section Reduction
open scoped TensorProduct

/-- Reduction in the scalar extension model. The next three lemmas prove
that this really gives the quotient by pM and the actual image of each
section, including when that image drops rank. -/
noncomputable def reduce (p : ℕ) : M →ₗ[ℤ] ZMod p ⊗[ℤ] M :=
  TensorProduct.mk ℤ (ZMod p) M 1

theorem reduce_apply (p : ℕ) (x : M) :
    reduce p x = (1 : ZMod p) ⊗ₜ[ℤ] x := rfl

theorem reduce_surjective (p : ℕ) : Function.Surjective (reduce (M := M) p) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨z • x, ?_⟩
    rw [reduce_apply, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
  | add s t hs ht =>
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨y, rfl⟩ := ht
    exact ⟨x + y, map_add _ _ _⟩

theorem reduce_zero_iff [Module.Finite ℤ M] [Module.Free ℤ M] (p : ℕ) (x : M) :
    reduce p x = 0 ↔ ∃ y : M, x = (p : ℤ) • y := by
  classical
  constructor
  · intro hx
    let b := Module.Free.chooseBasis ℤ M
    have div (i) : (p : ℤ) ∣ b.repr x i := by
      have h := congrArg (fun z => (b.baseChange (ZMod p)).repr z i) hx
      simp only [reduce_apply, Basis.baseChange_repr_tmul, zsmul_eq_mul,
        mul_one, map_zero, Finsupp.zero_apply] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    choose c hc using div
    refine ⟨b.equivFun.symm c, b.equivFun.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact funext hc
  · rintro ⟨y, rfl⟩
    rw [reduce_apply, ← TensorProduct.smul_tmul, zsmul_eq_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, TensorProduct.zero_tmul]

theorem reduce_image (p : ℕ) (U : Submodule ℤ M) :
    (U.baseChange (ZMod p) : Set (ZMod p ⊗[ℤ] M)) = reduce p '' (U : Set M) := by
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨x, rfl⟩ := reduce_surjective p u
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem _ hx

/-- A common integral basis reduces to a common basis at every prime.
In fact no primality hypothesis is needed for base change. -/
theorem adapted_mod (p : ℕ) (U : ι → Submodule ℤ M) (h : Adapted U) :
    Adapted (fun i => (U i).baseChange (ZMod p)) := by
  obtain ⟨κ, b, S, hb⟩ := h
  refine ⟨κ, b.baseChange (ZMod p), S, fun i => ?_⟩
  dsimp only
  rw [hb, Submodule.baseChange_span, Set.image_image]
  congr 2
  exact funext fun j => (b.baseChange_apply (ZMod p) j).symm

end Reduction
end Persistence.Adaptation
