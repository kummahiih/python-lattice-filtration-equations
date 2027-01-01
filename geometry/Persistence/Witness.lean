import Persistence.Saturation
import Persistence.Finiteness

/-!
CCXXX §2. The first slope of a prime modification below the cutoff
is detected by containment of the reduction of a cheap section in
the residual space. All sections and slopes use the original metric.
-/
noncomputable section
namespace Persistence
open Module Submodule MeasureTheory Adaptation
open scoped TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U : Submodule ℝ E} {p : ℕ} {δ : ℝ}

local instance (S : Submodule ℝ E) : MeasureSpace S := measureSpaceOfInnerProductSpace

/-- A nontrivial section index costs at least log₂ p. Indeed every
vector has a positive multiple at most the index in the smaller lattice.
If this multiple is less than p, Bézout with p recovers the vector. -/
theorem Between.free_section [DiscreteTopology M] (d : Between M N p) (prime : p.Prime)
    (hu : Full M U) (low : cost N U - cost M U < Real.logb 2 p) :
    sect M U ≤ N := by
  have : DiscreteTopology N := discrete_sub d.upper
  have hv := d.full.mp hu
  have := hu.lattice
  have := hv.lattice
  have le : slice N U ≤ slice M U := fun _ hx => d.upper hx
  let k := (slice N U).toAddSubgroup.relIndex (slice M U).toAddSubgroup
  have pk : 0 < (k : ℝ) := by
    unfold k
    rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ le]
    exact div_pos hv.vol_pos hu.vol_pos
  rw [cost_index d.upper hu hv] at low
  have lim : k < p := by
    have e := (Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) pk
      (Nat.cast_pos.mpr prime.pos)).mp low
    exact_mod_cast e
  have nz : 0 < k := by exact_mod_cast pk
  intro x hx
  obtain ⟨n,pos,nn,mem⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero nz.ne'
    (show (⟨x,hx.2⟩ : U) ∈ (slice M U).toAddSubgroup from hx.1)
  have nx : n • x ∈ N := mem.1
  have cop := prime.coprime_iff_not_dvd.mpr (show ¬ p ∣ n from
    fun h => (nn.trans_lt lim).not_ge (Nat.le_of_dvd pos h))
  obtain ⟨a,b,e⟩ := cop.isCoprime
  have expr : a • (p • x) + b • (n • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ,
        ← mul_smul, ← mul_smul, ← add_smul, e, one_smul]
  exact expr ▸ N.add_mem (N.smul_mem a (d.lower x hx.1)) (N.smul_mem b nx)

variable [DiscreteTopology M]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pulling a modified lattice back from the residual space recovers
the lattice itself. Reduction is 1 ⊗ x, with kernel pM. -/
theorem Between.residual (d : Between M N p) (x : M) :
    reduce p x ∈ (N.comap M.subtype).baseChange (ZMod p) ↔ x.val ∈ N := by
  change reduce p x ∈ ((N.comap M.subtype).baseChange (ZMod p) :
    Set (ZMod p ⊗[ℤ] M)) ↔ _
  rw [reduce_image]
  constructor
  · rintro ⟨y,hy,eq⟩
    have h : reduce p (x - y) = 0 := by rw [map_sub,eq,sub_self]
    obtain ⟨z,hz⟩ := (reduce_zero_iff p _).mp h
    have sub : x.val - y.val = p • z.val := by
      rw [Nat.cast_smul_eq_nsmul] at hz
      exact congrArg Subtype.val hz
    have diff : x.val - y.val ∈ N := sub.symm ▸ d.lower z.val z.property
    simpa using N.add_mem diff (show y.val ∈ N from hy)
  exact fun h => ⟨x,h,rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem Between.reduce_section (d : Between M N p) :
    (inside M U).baseChange (ZMod p) ≤ (N.comap M.subtype).baseChange (ZMod p) ↔
      sect M U ≤ N := by
  constructor
  · intro test x hx
    apply (d.residual ⟨x,hx.1⟩).mp
    apply test
    exact Submodule.tmul_mem_baseChange_of_mem _ (show (⟨x,hx.1⟩ : M) ∈ inside M U from hx.2)
  · intro incl t ht
    change t ∈ ((inside M U).baseChange (ZMod p) : Set (ZMod p ⊗[ℤ] M)) at ht
    rw [reduce_image] at ht
    obtain ⟨x,hx,rfl⟩ := ht
    exact (d.residual x).mpr (incl ⟨x.2,hx⟩)

/-- At the strict cutoff every sufficiently cheap modified section
already had the same volume before the modification. -/
theorem cheap_unchanged (h : Normalized M) (d : Between M N p) (prime : p.Prime)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p)
    (hu : Full M U) (cheap : cost N U ≤ δ * dim U) :
    sect M U ≤ N ∧ cost N U = cost M U := by
  have rank : dim U ≤ finrank ℝ E := by unfold dim; exact_mod_cast U.finrank_le
  have sub := d.free_section prime hu (by
    linarith [h.nonneg hu,mul_le_mul_of_nonneg_right rank pos])
  exact ⟨sub,(cost_restrict d.upper sub hu).2⟩

variable [IsZLattice ℝ M]

/-- The nonzero grade assumption excludes the empty set of first secants. -/
theorem cheap_witness (h : Normalized M) (d : Between M N p) (prime : p.Prime)
    (rank : (⊥ : Submodule ℝ E) < ⊤) (pos : 0 ≤ δ)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    outgoing N ⊥ ≤ δ ↔ ∃ U, Full M U ∧ ⊥ < U ∧ cost M U ≤ δ * dim U ∧ sect M U ≤ N := by
  have := discrete_sub d.upper
  have := d.lattice
  obtain ⟨W,hw,lo,eq,minimal⟩ := outgoing_attained (M := N) rank
  have test (X : Submodule ℝ E) (lt : ⊥ < X) : slope N ⊥ X ≤ δ ↔ cost N X ≤ δ * dim X := by
    rw [slope,div_le_iff₀ (sub_pos.mpr (dim_strict lt)),cost_bot,
        show dim (⊥ : Submodule ℝ E) = 0 by simp [dim],sub_zero,sub_zero]
  constructor
  · intro small
    have cheap := (test W lo).mp (eq.le.trans small)
    have old := d.full.mpr hw
    obtain ⟨sub,costEq⟩ := cheap_unchanged h d prime pos cut old cheap
    exact ⟨W,old,lo,costEq ▸ cheap,sub⟩
  · rintro ⟨U,hu,lt,bound,sub⟩
    obtain ⟨new,unchanged⟩ := cost_restrict d.upper sub hu
    exact (minimal U new lt).trans ((test U lt).mpr (unchanged.le.trans bound))

/-- CCXXX §2, primal section test in the actual vector space modulo p. -/
theorem cheap_reduction (h : Normalized M) (d : Between M N p) (prime : p.Prime)
    (rank : (⊥ : Submodule ℝ E) < ⊤) (pos : 0 ≤ δ)
    (cut : finrank ℝ E * δ < Real.logb 2 p) :
    outgoing N ⊥ ≤ δ ↔ ∃ U, Full M U ∧ ⊥ < U ∧ cost M U ≤ δ * dim U ∧
      (inside M U).baseChange (ZMod p) ≤ (N.comap M.subtype).baseChange (ZMod p) := by
  simp only [d.reduce_section,cheap_witness h d prime rank pos cut]


/-- Lift an arbitrary residual space through actual reduction. -/
def preimageGrade (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :=
  ((W.restrictScalars ℤ).comap (reduce p)).map M.subtype

omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ M] in
theorem preimage_between (prime : p.Prime) (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    Between M (preimageGrade W) p := by
  refine ⟨prime.pos,?_,?_⟩
  · intro x hx
    refine ⟨p • (⟨x,hx⟩ : M),?_,rfl⟩
    change reduce p (p • (⟨x,hx⟩ : M)) ∈ W
    rw [(reduce_zero_iff p _).mpr ⟨⟨x,hx⟩,by rw [Nat.cast_smul_eq_nsmul]⟩]
    exact W.zero_mem
  · rintro _ ⟨x,hx,rfl⟩
    exact x.2

omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ M] in
theorem preimage_residual (prime : p.Prime) (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) :
    ((preimageGrade W).comap M.subtype).baseChange (ZMod p) = W := by
  ext t
  obtain ⟨x,rfl⟩ := reduce_surjective p t
  rw [(preimage_between prime W).residual]
  constructor
  · rintro ⟨y,hy,eq⟩
    have e : y = x := Subtype.ext eq
    exact e ▸ (show reduce p y ∈ W from hy)
  exact fun h => ⟨x,h,rfl⟩

/-- Primal witness test quantified directly over arbitrary residual spaces. -/
theorem cheap_residual (h : Normalized M) (prime : p.Prime)
    (W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (pos : 0 ≤ δ) (cut : finrank ℝ E * δ < Real.logb 2 p) :
    outgoing (preimageGrade W) ⊥ ≤ δ ↔ ∃ U, Full M U ∧ ⊥ < U ∧ cost M U ≤ δ * dim U ∧
      (inside M U).baseChange (ZMod p) ≤ W := by
  rw [cheap_reduction h (preimage_between prime W) prime rank pos cut,preimage_residual prime]

end Persistence
