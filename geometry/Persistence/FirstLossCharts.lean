import Persistence.FirstLossOvergroups
import Persistence.PairIsometry

/-!
CCXXX §8. Place each configuration of a given rank in a single Euclidean
space, preserving the normalized lattice, the lines and the missing
section by isometry. Pulling that lattice back along the displayed
frame gives just finitely many possible integral structures at bounded
price, even when the frame has index greater than one.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : Submodule ℤ E} {N : Submodule ℤ F}

private theorem map_primitive {e : E ≃ₗᵢ[ℝ] F} (h : Pair.Maps e M N) {x : M}
    (prim : inside M (ℝ ∙ (x : E)) = ℤ ∙ x) :
    inside N (ℝ ∙ (h.transport x : F)) = ℤ ∙ h.transport x := by
  refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr
    (mem_span_singleton_self (h.transport x : F)))
  intro y hy
  obtain ⟨z,rfl⟩ := h.transport.surjective y
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (show e z ∈ ℝ ∙ e x from hy)
  have hz : z ∈ inside M (ℝ ∙ (x : E)) :=
    mem_span_singleton.mpr ⟨a,e.injective (by rw [map_smul]; exact ha)⟩
  rw [prim] at hz
  obtain ⟨m,hm⟩ := mem_span_singleton.mp hz
  exact mem_span_singleton.mpr ⟨m,by rw [← map_smul,hm]⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology N]
    {k n : ℕ} {v : Fin k → M} {U : Submodule ℝ E} {δ : ℝ}

/-- The entire configuration is invariant under isometric transport. -/
theorem Config.isometry (c : Config n v U δ) {e : E ≃ₗᵢ[ℝ] F} (h : Pair.Maps e M N) :
    Config n (h.transport ∘ v) (U.map e.toLinearEquiv.toLinearMap) δ := by
  obtain ⟨full,cost_eq⟩ := h.cost_map c.full
  refine ⟨c.lower,c.upper,e.toLinearEquiv.finrank_eq.symm.trans c.rank,h.normalized c.normal,
    c.independent.map' _ e.toLinearEquiv.ker,fun i => map_primitive h (c.primitive i),?_,full,
    bot_lt_iff_ne_bot.mpr (Submodule.map_ne_bot_iff.mpr c.nonzero.ne'),?_,?_⟩
  · intro i
    change Real.logb 2 ‖e (v i)‖ ≤ δ
    rw [e.norm_map]
    exact c.short i
  · rintro i ⟨x,hx,eq⟩
    exact c.miss i (e.injective eq ▸ hx)
  have rank := (U.equivMapOfInjective e.toLinearEquiv.toLinearMap e.injective).finrank_eq
  rw [cost_eq,dim,← rank]
  exact c.price

abbrev ChartSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

def axes (k : ℕ) : Basis (Fin k) ℝ (ChartSpace k) :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis

omit [IsZLattice ℝ M] in
/-- In coordinates given by the displayed vectors the lattice sits
between the coordinate lattice and a fixed inverse dilation of it. -/
theorem Config.pullback {B : ℝ} (c : Config n v U δ) (le : δ ≤ B) (b : Basis (Fin k) ℝ E) :
    ∃ (L : Submodule ℤ E) (A : E ≃ₗ[ℝ] E),
      (span ℤ (Set.range b) ≤ L ∧ ∀ x ∈ L,
        (Nat.factorial ⌊((2 : ℝ)^B)^k⌋₊ : ℤ) • x ∈ span ℤ (Set.range b)) ∧
      (∀ x, x ∈ L ↔ A x ∈ M) ∧ (∀ j, A (b j) = (v j : E)) := by
  have top : span ℝ (Set.range fun i => (v i : E)) = ⊤ :=
    eq_top_of_finrank_eq (by rw [finrank_span_eq_card c.independent,Fintype.card_fin,c.rank])
  let A := b.equiv (Basis.mk c.independent top.ge) (Equiv.refl _)
  let f := A.toLinearMap.restrictScalars ℤ
  have eq (j) : A (b j) = (v j : E) := by
    rw [Basis.equiv_apply,Basis.coe_mk]
    rfl
  refine ⟨M.comap f,A,⟨span_le.mpr ?_,?_⟩,fun _ => Iff.rfl,eq⟩
  · rintro _ ⟨i,rfl⟩
    change A (b i) ∈ M
    rw [eq]
    exact (v i).property
  intro x hx
  have sub := c.factorial_smul le (f x) hx
  have img : (span ℤ (Set.range b)).map f = span ℤ (Set.range fun i => (v i : E)) := by
    rw [map_span,← Set.range_comp,show f ∘ b = (fun i => (v i : E)) from funext eq]
  rw [← img,← map_smul] at sub
  obtain ⟨y,hy,eq⟩ := sub
  exact A.injective eq ▸ hy

/-- A common finite collection of coordinate lattices for all
configurations at the given rank and price cutoff. The same change
of coordinates transports a second marked section without changing
its rank or identifying distinct sections. -/
theorem finite_charts (k n : ℕ) (B : ℝ) :
    ∃ S : Set (Submodule ℤ (ChartSpace k)), S.Finite ∧
      ∀ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (_ : FiniteDimensional ℝ F) (_ : MeasurableSpace F) (_ : BorelSpace F)
        (M : Submodule ℤ F) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
        (v : Fin k → M) (U : Submodule ℝ F) (δ : ℝ), Config n v U δ → δ ≤ B →
        ∃ L ∈ S, ∃ (M' : Submodule ℤ (ChartSpace k)) (_ : DiscreteTopology M')
          (_ : IsZLattice ℝ M') (v' : Fin k → M') (A : ChartSpace k ≃ₗ[ℝ] ChartSpace k)
          (V : Submodule ℝ (ChartSpace k)), (∀ x, x ∈ L ↔ A x ∈ M') ∧
          (∀ j, A (axes k j) = (v' j : ChartSpace k)) ∧ Config n v' (V.map A.toLinearMap) δ ∧
          ∀ W, Config n v W δ → ∃ Z : Submodule ℝ (ChartSpace k), Config n v' (Z.map A.toLinearMap) δ ∧
            finrank ℝ Z = finrank ℝ W ∧ (Z = V ↔ W = U) := by
  refine ⟨_,finite_overgroups (span ℤ (Set.range (axes k)))
    (Nat.factorial_pos ⌊((2 : ℝ)^B)^k⌋₊),?_⟩
  intro F ag ip fd ms bs M ds lat v U δ c le
  let e := ((stdOrthonormalBasis ℝ F).reindex (finCongr c.rank)).repr
  have h := Pair.maps_image e M
  have := h.discrete
  have := h.lattice
  have cfg := c.isometry h
  obtain ⟨L,A,mem,eq,vectors⟩ := cfg.pullback le (axes k)
  refine ⟨L,mem,Pair.image e M,h.discrete,h.lattice,h.transport ∘ v,A,
    (U.map e.toLinearEquiv.toLinearMap).comap A.toLinearMap,eq,vectors,?_,?_⟩
  · rw [map_comap_eq_of_surjective A.surjective]
    exact cfg
  intro W cw
  let f := e.toLinearEquiv.toLinearMap
  let Z := (W.map f).comap A.toLinearMap
  have back (X : Submodule ℝ (ChartSpace k)) :
      (X.comap A.toLinearMap).map A.toLinearMap = X :=
    map_comap_eq_of_surjective A.surjective _
  refine ⟨Z,?_,?_,?_⟩
  · unfold Z
    rw [back]
    exact cw.isometry h
  · rw [(Z.equivMapOfInjective A.toLinearMap A.injective).finrank_eq]
    unfold Z
    rw [back,← (W.equivMapOfInjective f e.injective).finrank_eq]
  · constructor
    · intro same
      apply map_injective_of_injective (f := f) e.injective
      have eq := congrArg (Submodule.map A.toLinearMap) same
      unfold Z at eq
      rwa [back,back] at eq
    · rintro rfl
      rfl

end Persistence.FirstLoss
