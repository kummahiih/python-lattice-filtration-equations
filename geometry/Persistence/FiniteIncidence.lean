import Persistence.PartialSums
import LatticeFiltration.FlagRepresentatives

/-!
CCXXX §6. Transport the Mathlib incidence hypothesis to the prime-chain
comparison. All primal and dual coordinates come from one basis and the
given perfect pairing. Each quadruple may then choose its own adapted basis.
-/
noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule LatticeFiltration AdaptiveFlags FlagRepresentatives

variable {p n : ℕ} [Fact p.Prime] {V D : Type} [AddCommGroup V] [Module (ZMod p) V]
  [AddCommGroup D] [Module (ZMod p) D]

theorem prime (p : ℕ) [Fact p.Prime] : PrimeFlags.Prime p :=
  ⟨(Fact.out : p.Prime).one_lt, (Fact.out : p.Prime).eq_one_or_self_of_dvd⟩

abbrev Coord (p n : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod p) V] :=
  V ≃ₗ[ZMod p] (Fin n → ZMod p)

/-- The residue vectors used in the chain enumeration, with the
canonical ring equivalence applied in every coordinate. -/
def code (e : Coord p n V) : V ≃ Vec (Fin p) n :=
  e.toEquiv.trans (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv p).symm.toEquiv)

theorem code_apply (e : Coord p n V) (x : V) (i : Fin n) :
    code e x i = (ZMod.finEquiv p).symm (e x i) := rfl

theorem code_zero (e : Coord p n V) : code e 0 = 0 := by
  ext i
  simp [code_apply]

theorem code_lin (e : Coord p n V) (x y : V) (k : Fin p) :
    code e (x - (ZMod.finEquiv p k) • y) = (fun i => code e x i - k * code e y i) := by
  funext i
  simp [code_apply, Pi.smul_apply, smul_eq_mul]

theorem code_axpy (e : Coord p n V) (x y : V) (a : ZMod p) :
    code e (x + a • y) = axpy (code e x) ((ZMod.finEquiv p).symm a) (code e y) := by
  funext i
  simp [code_apply, axpy, Pi.smul_apply, smul_eq_mul]

def dualCoord (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V) : Coord p n D :=
  (d.trans e.symm.dualMap).trans (Pi.basisFun (ZMod p) (Fin n)).dualBasis.equivFun

/-- Identify the explicit dot product of the chain matrices as the
linear functional with the specified values on the standard basis. -/
def functional (y : Vec (Fin p) n) : Module.Dual (ZMod p) (Fin n → ZMod p) where
  toFun x := ZMod.finEquiv p (dot (code (LinearEquiv.refl (ZMod p) _) x) y)
  map_add' x z := by
    have h := code_axpy (LinearEquiv.refl (ZMod p) (Fin n → ZMod p)) x z 1
    rw [one_smul, map_one] at h
    rw [h,dot_axpy,one_mul,map_add]
  map_smul' a x := by
    let e := LinearEquiv.refl (ZMod p) (Fin n → ZMod p)
    have h := code_axpy e 0 x a
    rw [zero_add,code_zero] at h
    have z : dot (0 : Vec (Fin p) n) y = 0 := by
      have eq := dot_diff y y y
      rwa [show diff y y = 0 by funext i; simp [diff], sub_self] at eq
    rw [h,dot_axpy,z,zero_add,map_mul,RingEquiv.apply_symm_apply,smul_eq_mul,RingHom.id_apply]

theorem functional_axes (y : Vec (Fin p) n) (i : Fin n) :
    functional y (Pi.basisFun (ZMod p) (Fin n) i) = ZMod.finEquiv p (y i) := by
  have eq : code (LinearEquiv.refl (ZMod p) _) (Pi.basisFun (ZMod p) (Fin n) i) = axis i := by
    funext j
    by_cases h : j = i <;> simp [h,code_apply,axis,Pi.basisFun_apply]
  change ZMod.finEquiv p (dot _ _) = _
  rw [eq,axis_dot]

theorem pairing (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (x : V) (y : D) :
    ZMod.finEquiv p (dot (code e x) (code (dualCoord e d) y)) = d y x := by
  have eq : functional (code (dualCoord e d) y) = e.symm.dualMap (d y) := by
    apply (Pi.basisFun (ZMod p) (Fin n)).ext
    intro i
    rw [functional_axes,code_apply,RingEquiv.apply_symm_apply]
    exact (Pi.basisFun (ZMod p) (Fin n)).dualBasis_repr _ i
  change functional (code (dualCoord e d) y) (e x) = _
  rw [eq,LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]

variable {ι κ : Type}

def space (e : Coord p n V) (U : Submodule (ZMod p) V) : Space p n where
  mem x := (code e).symm x ∈ U
  zero := by
    change (code e).symm 0 ∈ U
    rw [← code_zero e,Equiv.symm_apply_apply]
    exact U.zero_mem
  closed := by
    intro x y hx hy k
    obtain ⟨x,rfl⟩ := (code e).surjective x
    obtain ⟨y,rfl⟩ := (code e).surjective y
    rw [← code_lin]
    simp only [Equiv.symm_apply_apply] at hx hy ⊢
    exact U.sub_mem hx (U.smul_mem _ hy)

theorem mem_space (e : Coord p n V) (U : Submodule (ZMod p) V) (x : V) :
    (space e U).mem (code e x) ↔ x ∈ U := by
  change (code e).symm (code e x) ∈ U ↔ _
  rw [Equiv.symm_apply_apply]

def decode (e : Coord p n V) (H : Space p n) : Submodule (ZMod p) V where
  carrier := {x | H.mem (code e x)}
  zero_mem' := by
    change H.mem (code e 0)
    rw [code_zero]
    exact H.zero
  add_mem' {x y} hx hy := by
    have mem := H.closed hx hy (-1)
    rw [← code_lin, map_neg, map_one, neg_smul, one_smul, sub_neg_eq_add] at mem
    exact mem
  smul_mem' a x hx := by
    have mem := H.closed (x := code e 0) (by rw [code_zero]; exact H.zero) hx
      ((ZMod.finEquiv p).symm (-a))
    rw [← code_lin, RingEquiv.apply_symm_apply, neg_smul, sub_neg_eq_add, zero_add] at mem
    exact mem

theorem decode_space (e : Coord p n V) (U : Submodule (ZMod p) V) :
    decode e (space e U) = U := by
  ext x
  exact mem_space e U x

theorem space_decode (e : Coord p n V) (H : Space p n) : space e (decode e H) = H := by
  apply PrimeFlags.space_ext
  intro x
  change H.mem (code e ((code e).symm x)) ↔ _
  rw [Equiv.apply_symm_apply]

theorem space_bot (e : Coord p n V) : space e ⊥ = PrimeFlags.trivialSpace p (Fin n) := by
  apply PrimeFlags.space_ext
  intro x
  obtain ⟨x,rfl⟩ := (code e).surjective x
  rw [mem_space,mem_bot]
  change x = 0 ↔ code e x = 0
  rw [← code_zero e, Equiv.apply_eq_iff_eq]

theorem space_top (e : Coord p n V) : space e ⊤ = PrimeFlags.full p (Fin n) := by
  apply PrimeFlags.space_ext
  exact fun _ => ⟨fun _ => trivial,fun _ => trivial⟩

theorem space_sup (e : Coord p n V) (U W : Submodule (ZMod p) V) :
    space e (U ⊔ W) = Ordering.join (space e U) (space e W) := by
  apply PrimeFlags.space_ext
  intro x
  obtain ⟨x,rfl⟩ := (code e).surjective x
  rw [mem_space]
  have sub (x y : V) : diff (code e x) (code e y) = code e (x - y) := by
    funext i
    simp [diff,code_apply]
  constructor
  · intro hx
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp hx
    refine ⟨code e w,(mem_space _ _ _).mpr hw,?_⟩
    rwa [sub, add_sub_cancel_right, mem_space]
  · rintro ⟨y,hy,hx⟩
    obtain ⟨y,rfl⟩ := (code e).surjective y
    rw [sub,mem_space] at hx
    exact mem_sup.mpr ⟨_,hx,_,(mem_space _ _ _).mp hy,sub_add_cancel x y⟩

/-- Annihilators of dual sums are computed in the original primal space. -/
theorem space_coann (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (Q : Submodule (ZMod p) D) :
    space e (Q.map d.toLinearMap).dualCoannihilator =
      Ordering.orth (space (dualCoord e d) Q) := by
  apply PrimeFlags.space_ext
  intro x
  obtain ⟨x,rfl⟩ := (code e).surjective x
  rw [mem_space,mem_dualCoannihilator]
  constructor
  · intro h y hy
    obtain ⟨y,rfl⟩ := (code (dualCoord e d)).surjective y
    apply (ZMod.finEquiv p).injective
    rw [pairing,map_zero]
    exact h _ ⟨y,(mem_space _ _ _).mp hy,rfl⟩
  · rintro h _ ⟨y,hy,rfl⟩
    change d y x = 0
    rw [← pairing e d x y, h _ ((mem_space _ _ _).mpr hy),map_zero]

theorem space_ann (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (U : Submodule (ZMod p) V) :
    space (dualCoord e d) (U.dualAnnihilator.comap d.toLinearMap) =
      Ordering.orth (space e U) := by
  apply PrimeFlags.space_ext
  intro y
  obtain ⟨y,rfl⟩ := (code (dualCoord e d)).surjective y
  rw [mem_space,mem_comap,mem_dualAnnihilator]
  constructor
  · intro h x hx
    obtain ⟨x,rfl⟩ := (code e).surjective x
    apply (ZMod.finEquiv p).injective
    rw [dot_symm,pairing,map_zero]
    exact h _ ((mem_space _ _ _).mp hx)
  · intro h x hx
    change d y x = 0
    rw [← pairing e d x y,dot_symm,h _ ((mem_space _ _ _).mpr hx),map_zero]

def family (e : Coord p n V) (P : ι → Submodule (ZMod p) V) (H : Space p n) : Prop :=
  ∃ i, H = space e (P i)

theorem nonzero (e : Coord p n V) (P : ι → Submodule (ZMod p) V) (nz : ∀ i, ⊥ < P i) :
    Ordering.Nonzero (family e P) := by
  rintro _ ⟨i,rfl⟩ sub
  apply (nz i).not_ge
  intro x hx
  have eq : code e x = 0 := sub ((mem_space _ _ _).mpr hx)
  exact (mem_bot _).mpr ((code e).injective (eq.trans (code_zero e).symm))

/-- The actual matrix changing coordinates, with its contragredient
specified via the same two coordinate maps. -/
def matrix (e f : Coord p n V) : Mat p n :=
  let d := LinearEquiv.refl (ZMod p) (Module.Dual (ZMod p) V)
  let a := (code e).symm.trans (code f)
  let b := (code (dualCoord e d)).symm.trans (code (dualCoord f d))
  { act := a
    dual := b
    onto := a.surjective
    dualOnto := b.surjective
    isPair := by
      intro x y
      obtain ⟨x,rfl⟩ := (code e).surjective x
      obtain ⟨y,rfl⟩ := (code (dualCoord e d)).surjective y
      apply (ZMod.finEquiv p).injective
      simp only [a,b,Equiv.trans_apply,Equiv.symm_apply_apply,pairing] }

theorem matrix_apply (e f : Coord p n V) (x : V) :
    (matrix e f).act (code e x) = code f x := by
  change code f ((code e).symm (code e x)) = _
  rw [Equiv.symm_apply_apply]

/-- A common Mathlib basis gives the one invertible matrix and the
individual zero masks required by the finite-chain comparison. -/
theorem aligned (e : Coord p n V) (F : ι → Submodule (ZMod p) V) (h : Adaptation.Adapted F) :
    ∃ A : Mat p n, ∀ i, Ordering.Aligned A (space e (F i)) := by
  classical
  obtain ⟨τ,b,S,hb⟩ := h
  let j := b.indexEquiv ((Pi.basisFun (ZMod p) (Fin n)).map e.symm)
  let f := (b.reindex j).equivFun
  refine ⟨matrix e f, fun i => ⟨fun k => j.symm k ∉ S i, ?_⟩⟩
  intro x
  obtain ⟨x,rfl⟩ := (code e).surjective x
  rw [mem_space, hb, b.mem_span_image, matrix_apply]
  have zero (k : Fin n) : code f x k = 0 ↔ b.repr x (j.symm k) = 0 := by
    rw [code_apply, map_eq_zero_iff _ (ZMod.finEquiv p).symm.injective]
    exact (congrArg (· = 0) (b.repr_reindex_apply x j k)).to_iff
  constructor
  · intro sub k out
    apply (zero k).mpr
    exact of_not_not fun ne => out (sub (Finsupp.mem_support_iff.mpr ne))
  · intro masks a ha
    by_contra out
    have hz := (zero (j a)).mp (masks (j a) (by simpa using out))
    rw [Equiv.symm_apply_apply] at hz
    exact (Finsupp.mem_support_iff.mp ha) hz

/-- The family tested geometrically. The empty primal sum supplies zero
and the annihilator of the empty dual sum supplies the ambient space. -/
def Member (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (P : ι → Submodule (ZMod p) V) (Q : κ → Submodule (ZMod p) D)
    (X : Submodule (ZMod p) V) : Prop :=
  (∃ J, X = Adaptation.join P J) ∨
    ∃ J, X = ((Adaptation.join Q J).map d.toLinearMap).dualCoannihilator

theorem sumOf (e : Coord p n V) (P : ι → Submodule (ZMod p) V) {H : Space p n}
    (h : Ordering.SumOf (family e P) H) :
    ∃ J, H = space e (Adaptation.join P J) := by
  induction h with
  | start => exact ⟨∅,by simp [Adaptation.join,space_bot]⟩
  | add _ hu ih =>
    obtain ⟨J,rfl⟩ := ih
    obtain ⟨i,rfl⟩ := hu
    exact ⟨insert i J,by rw [← space_sup, sup_comm]; simp only [Adaptation.join,iSup_insert]⟩

theorem partial_sum (e : Coord p n V) (P : ι → Submodule (ZMod p) V) {H : Space p n}
    (h : Ordering.Partial (family e P) H) :
    (∃ J, H = space e (Adaptation.join P J)) ∨ H = space e ⊤ := by
  induction h with
  | start => exact .inl ⟨∅,by simp [Adaptation.join,space_bot]⟩
  | last => exact .inr (space_top e).symm
  | add _ hu ih =>
    obtain ⟨i,rfl⟩ := hu
    rcases ih with ⟨J,rfl⟩ | rfl
    · exact .inl ⟨insert i J,by rw [← space_sup, sup_comm]; simp only [Adaptation.join,iSup_insert]⟩
    · exact .inr (by rw [← space_sup, top_sup_eq])

theorem member (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (P : ι → Submodule (ZMod p) V) (Q : κ → Submodule (ZMod p) D) {H : Space p n}
    (h : Ordering.Member (family e P) (family (dualCoord e d) Q) H) :
    ∃ X, Member d P Q X ∧ H = space e X := by
  rcases h with hp | ⟨Y,hy,rfl⟩
  · rcases partial_sum e P hp with ⟨J,rfl⟩ | rfl
    · exact ⟨_,.inl ⟨J,rfl⟩,rfl⟩
    · refine ⟨⊤,.inr ⟨∅,?_⟩,rfl⟩
      ext x
      simp [Adaptation.join]
  · obtain ⟨J,rfl⟩ := sumOf _ _ hy
    exact ⟨_,.inr ⟨J,rfl⟩,(space_coann e d _).symm⟩

/-- Transport the four-space hypothesis to the actual paired
coordinate families tested by the adaptive matrix transformations. -/
theorem four (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (P : ι → Submodule (ZMod p) V) (Q : κ → Submodule (ZMod p) D)
    (h : ∀ F : Fin 4 → Submodule (ZMod p) V,
      (∀ i, Member d P Q (F i)) → Adaptation.Adapted F) :
    Ordering.Four (family e P) (family (dualCoord e d) Q) := by
  intro H hh U hu W hw Y hy
  obtain ⟨H,hH,rfl⟩ := member e d P Q hh
  obtain ⟨U,hU,rfl⟩ := member e d P Q hu
  obtain ⟨W,hW,rfl⟩ := member e d P Q hw
  obtain ⟨Y,hY,rfl⟩ := member e d P Q hy
  let F : Fin 4 → Submodule (ZMod p) V := ![H,U,W,Y]
  have ok : ∀ i, Member d P Q (F i) := by
    intro i
    fin_cases i
    · exact hH
    · exact hU
    · exact hW
    · exact hY
  obtain ⟨A,hA⟩ := aligned e F (h F ok)
  exact ⟨A,hA 0,hA 1,hA 2,hA 3⟩

/-- The submodule observed at a prefix in the original coordinates.
This uses the flag itself, so no matrix representative is chosen. -/
def flagSpace (F : Flag (Fin p) n) (h : ℕ) : Space p n where
  mem := F.val h
  zero := by
    obtain ⟨A,rfl⟩ := toFlag_onto F
    exact (kernel A h).zero
  closed := by
    obtain ⟨A,rfl⟩ := toFlag_onto F
    exact (kernel A h).closed

def residualSpace (e : Coord p n V) (F : Flag (Fin p) n) (h : ℕ) :
    Submodule (ZMod p) V := decode e (flagSpace F h)

theorem residual_mem (e : Coord p n V) (F : Flag (Fin p) n) (h : ℕ) (x : V) :
    x ∈ residualSpace e F h ↔ F.val h (code e x) := Iff.rfl

theorem hit_space (e : Coord p n V) (P : ι → Submodule (ZMod p) V) (H : Space p n) :
    Hit (Ordering.raw (family e P)) H.mem ↔ ∃ i, P i ≤ decode e H := by
  constructor
  · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,incl⟩
    exact ⟨i,fun x hx => incl _ ((mem_space _ _ _).mpr hx)⟩
  · rintro ⟨i,hi⟩
    refine ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,?_⟩
    intro x hx
    obtain ⟨x,rfl⟩ := (code e).surjective x
    exact hi ((mem_space _ _ _).mp hx)

theorem hit (e : Coord p n V) (P : ι → Submodule (ZMod p) V) (F : Flag (Fin p) n) (h : ℕ) :
    Hit (Ordering.raw (family e P)) (F.val h) ↔ ∃ i, P i ≤ residualSpace e F h :=
  hit_space e P (flagSpace F h)

/-- The dual hit at the very same prefix uses the mathematical
annihilator pulled back by the perfect pairing. -/
theorem hit_dual (e : Coord p n V) (d : D ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (Q : κ → Submodule (ZMod p) D) (F : Flag (Fin p) n) (h : ℕ) :
    Hit (Ordering.raw (family (dualCoord e d) Q)) (AdaptiveFlags.annihilator (F.val h)) ↔
      ∃ j, Q j ≤ (residualSpace e F h).dualAnnihilator.comap d.toLinearMap := by
  have eq : AdaptiveFlags.annihilator (F.val h) = (Ordering.orth (flagSpace F h)).mem := by
    funext y
    apply propext
    change (∀ x, F.val h x → dot x y = 0) ↔ (∀ x, F.val h x → dot y x = 0)
    simp_rw [dot_symm y]
  rw [eq,hit_space]
  have sub := space_ann e d (residualSpace e F h)
  rw [residualSpace,space_decode] at sub
  rw [← sub, decode_space]
  rfl

section Sections

open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {δ : ℝ}

/-- Minimal sections at the given allowance, reduced in the ambient lattice. -/
def sections (M : Submodule ℤ E) (p : ℕ) (δ : ℝ)
    (i : {U // Adaptation.Minimal M δ U}) : Submodule (ZMod p) (ZMod p ⊗[ℤ] M) :=
  (Adaptation.inside M i.val).baseChange (ZMod p)

/-- The residual hit test is precisely the endpoint test on the
lifted prime modification, before choosing coordinates. -/
theorem sections_iff (h : Adaptation.Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    (∃ i, sections M p δ i ≤ W) ↔ outgoing (preimageGrade W) ⊥ ≤ δ := by
  rw [Adaptation.minimal_residual h Fact.out W rank pos cut]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩,fun ⟨U,hu,hit⟩ => ⟨⟨U,hu⟩,hit⟩⟩

omit [DiscreteTopology M] [IsZLattice ℝ M] in
/-- Each grade can choose an integral-coordinate chart reduced modulo p
whenever the lattice has full rank. -/
def latticeCoord (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (p : ℕ) [Fact p.Prime] : Coord p (finrank ℝ E) (ZMod p ⊗[ℤ] M) :=
  ((finBasisOfFinrankEq ℤ M (ZLattice.rank ℝ M)).baseChange (ZMod p)).equivFun

omit [IsZLattice ℝ M] in
theorem nonzero_sections (e : Coord p n (ZMod p ⊗[ℤ] M)) (δ : ℝ) :
    Ordering.Nonzero (family e (sections M p δ)) :=
  nonzero e _ (fun i => i.property.nonzero_reduction Fact.out)

theorem hit_sections (e : Coord p n (ZMod p ⊗[ℤ] M))
    (h : Adaptation.Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (F : Flag (Fin p) n) (k : ℕ) :
    Hit (Ordering.raw (family e (sections M p δ))) (F.val k) ↔
      outgoing (preimageGrade (residualSpace e F k)) ⊥ ≤ δ := by
  rw [hit, sections_iff h rank pos cut]

theorem hit_dual_sections (e : Coord p n V)
    (d : (ZMod p ⊗[ℤ] M) ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (h : Adaptation.Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (F : Flag (Fin p) n) (k : ℕ) :
    Hit (Ordering.raw (family (dualCoord e d) (sections M p δ))) (AdaptiveFlags.annihilator (F.val k)) ↔
      outgoing (preimageGrade ((residualSpace e F k).dualAnnihilator.comap d.toLinearMap)) ⊥ ≤ δ := by
  rw [hit_dual, sections_iff h rank pos cut]

end Sections

section Comparison

variable {m : ℕ} {r : Fin m → ℕ} {A B : Fin m → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Module (ZMod p) (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module (ZMod p) (B i)]
    {I J : Fin m → Type}

/-- The paired test is evaluated at the two local counts of the
same prefix, on the same pair of residual flags. -/
def passes (e : ∀ i, Coord p (r i) (A i))
    (d : ∀ i, B i ≃ₗ[ZMod p] Module.Dual (ZMod p) (A i))
    (P : ∀ i, I i → Submodule (ZMod p) (A i))
    (Q : ∀ i, J i → Submodule (ZMod p) (B i))
    (test : Fin m → Fin m → ℕ → ℕ → Prop) (F : Flags (Fin p) r) : Prop :=
  ∀ i j a b, test i j a b → a ≤ r i → b ≤ r j →
    ¬ ((∃ t, Q i t ≤ (residualSpace (e i) (F i) a).dualAnnihilator.comap (d i).toLinearMap) ∧
       (∃ t, P j t ≤ residualSpace (e j) (F j) b))

theorem passes_iff (e : ∀ i, Coord p (r i) (A i))
    (d : ∀ i, B i ≃ₗ[ZMod p] Module.Dual (ZMod p) (A i))
    (P : ∀ i, I i → Submodule (ZMod p) (A i))
    (Q : ∀ i, J i → Submodule (ZMod p) (B i))
    (test : Fin m → Fin m → ℕ → ℕ → Prop) (F : Flags (Fin p) r) :
    AdaptiveFlags.passes test (fun i => Ordering.raw (family (e i) (P i)))
      (fun i => Ordering.raw (family (dualCoord (e i) (d i)) (Q i))) F ↔
      passes e d P Q test F := by
  simp only [AdaptiveFlags.passes, passes, hit, hit_dual]

/-- Chain count comparison from the geometric incidence hypothesis, with
no hypotheses on ordering, matrix representatives or probability laws. -/
theorem prefix_comparison (selected : Fin m → Prop)
    (e : ∀ i, Coord p (r i) (A i))
    (d : ∀ i, B i ≃ₗ[ZMod p] Module.Dual (ZMod p) (A i))
    (P : ∀ i, I i → Submodule (ZMod p) (A i))
    (Q : ∀ i, J i → Submodule (ZMod p) (B i))
    (adapted : ∀ i, ∀ G : Fin 4 → Submodule (ZMod p) (A i),
      (∀ k, Member (d i) (P i) (Q i) (G k)) → Adaptation.Adapted G)
    (nz : ∀ i j, ⊥ < P i j) (nz' : ∀ i j, ⊥ < Q i j) :
    PrimeFlags.NoMore
      (PrimeFlags.AmbientEvent (prime p) (r:=r)
        (fun w L => cubicPass (Ordering.prefixTest selected w.reverse) (history (prime p) L)))
      (PrimeFlags.AmbientEvent (prime p) (r:=r)
        (fun w L => passes e d P Q (Ordering.prefixTest selected w.reverse) (history (prime p) L))) := by
  have cmp := Ordering.prefix_comparison (prime p) (r:=r) selected
    (fun i => family (e i) (P i)) (fun i => family (dualCoord (e i) (d i)) (Q i))
    (fun i => four (e i) (d i) (P i) (Q i) (adapted i))
    (fun i => nonzero _ _ (nz i)) (fun i => nonzero _ _ (nz' i))
  simpa only [passes_iff] using cmp

end Comparison

end Persistence.FiniteIncidence

namespace Persistence.FiniteIncidence

open Module Submodule LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct

variable {p n : ℕ} [Fact p.Prime] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] {δ ε : ℝ}

/-- The coordinates of the tensor reduction agree with the remainders
used by the actual integral-chain enumeration. -/
theorem code_reduce {L : Type} [AddCommGroup L] (b : Basis (Fin n) ℤ L) (x : L) (p : ℕ)
    [Fact p.Prime] :
    code (b.baseChange (ZMod p)).equivFun (Adaptation.reduce p x) =
      PrimeFlags.reduce p (b.equivFun x) := by
  have val (y : ZMod p) : ((ZMod.finEquiv p).symm y).val = y.val := by
    cases p with
    | zero => exact (Nat.not_prime_zero Fact.out).elim
    | succ p => rfl
  funext i
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [code_apply,val,Adaptation.reduce_apply,Basis.equivFun_apply,Basis.baseChange_repr_tmul,
    zsmul_eq_mul,mul_one,ZMod.val_intCast]
  exact (PrimeFlags.rem_val _).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- Lifting a prefix residual recovers exactly the lattice at that
index of the chain in the chosen integral basis. -/
theorem observed_preimage (b : Basis (Fin n) ℤ M) (L : Chain p n) (k : ℕ) (x : M) :
    (x : E) ∈ preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun
      (observe (prime p) L) k) ↔ (state k L.val).mem (b.equivFun x) := by
  let W := residualSpace (b.baseChange (ZMod p)).equivFun (observe (prime p) L) k
  have eq := (preimage_between (Fact.out : p.Prime) W).residual x
  rw [preimage_residual Fact.out] at eq
  refine eq.symm.trans ?_
  unfold W
  rw [residual_mem,code_reduce]
  exact PrimeFlags.reduce_mem _ _

omit [DiscreteTopology M] [Fact p.Prime] in
/-- Passing to the largest incident allowance may change the minimal
witness. A smaller section of the original hit still suffices. -/
theorem sections_mono (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (le : δ ≤ ε)
    (h : ∃ i, sections M p δ i ≤ W) : ∃ j, sections M p ε j ≤ W := by
  obtain ⟨⟨U,hu⟩,hit⟩ := h
  have cheap := hu.2.2.1.trans (mul_le_mul_of_nonneg_right le
    (by unfold dim; positivity : 0 ≤ dim U))
  obtain ⟨V,hv,vu⟩ := Adaptation.exists_minimal hu.1 hu.2.1 cheap
  have sub : Adaptation.inside M V ≤ Adaptation.inside M U :=
    fun x hx => vu (show (x : E) ∈ V from hx)
  exact ⟨⟨V,hv⟩,(Submodule.baseChange_mono _ sub).trans hit⟩

end Persistence.FiniteIncidence
