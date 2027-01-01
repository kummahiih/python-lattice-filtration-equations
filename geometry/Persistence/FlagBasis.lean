import Persistence.Boundary
import Persistence.Adaptation

/-! Simultaneous integral bases for rational flags, including all proposed cuts. -/

namespace Persistence
open Module Submodule

namespace Adaptation

/-- A chain of saturated submodules of a finite free module over a PID
has one adapted basis. A nonempty join is attained by its largest member. -/
theorem adapted_chain {R L ι : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L] [Finite ι]
    (A : ι → Submodule R L) (chain : ∀ i j, A i ≤ A j ∨ A j ≤ A i)
    (sat : ∀ i, Saturated (A i)) : Adapted A := by
  have test (C : Set ι) : meet A C ⊓ join A Cᶜ ≤ overlap A C ∧ Saturated (overlap A C) := by
    by_cases ne : (Cᶜ : Set ι).Nonempty
    · obtain ⟨i, hi, hi'⟩ := (Cᶜ : Set ι).toFinite.exists_maximalFor A _ ne
      have largest (j : ι) (hj : j ∉ C) : A j ≤ A i :=
        (chain j i).elim id (hi' hj)
      have eq : overlap A C = meet A C ⊓ A i :=
        le_antisymm (iSup₂_le fun j hj => inf_le_inf_left _ (largest j hj))
          (le_iSup₂ (f := fun j (_ : j ∉ C) => meet A C ⊓ A j) i hi)
      rw [eq]
      refine ⟨inf_le_inf_left _ (iSup₂_le largest), ?_⟩
      intro r hr x hx
      refine ⟨?_, sat i r hr x hx.2⟩
      change x ∈ meet A C
      simp only [meet, Submodule.mem_iInf]
      exact fun j hj => sat j r hr x (meet_le A hj hx.1)
    · have h : Cᶜ = (∅ : Set ι) := Set.not_nonempty_iff_eq_empty.mp ne
      have eq : overlap A C = ⊥ := by
        change join (fun j => meet A C ⊓ A j) Cᶜ = ⊥
        simp [h, join]
      rw [eq, h]
      refine ⟨by simp [join], ?_⟩
      intro r hr x hx
      exact (mem_bot R).mpr ((smul_eq_zero.mp ((mem_bot R).mp hx)).resolve_left hr)
  exact adapted_of_test A (fun C => (test C).1) (fun C => (test C).2)

end Adaptation

open Adaptation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]

/-- Every finite chain of rational subspaces has a single integral basis
whose vectors lying in each subspace span both the section over ℤ and
the subspace over ℝ. The index sets are nested by construction. -/
theorem flag_basis {ι : Type} [Finite ι] (F : ι → Submodule ℝ E)
    (full : ∀ i, Full M (F i)) (chain : ∀ i j, F i ≤ F j ∨ F j ≤ F i) :
    ∃ (κ : Type) (b : Basis κ ℤ M), Finite κ ∧ ∀ i,
      inside M (F i) = span ℤ (b '' {k | (b k : E) ∈ F i}) ∧
      F i = span ℝ (b.ofZLatticeBasis ℝ M '' {k | (b k : E) ∈ F i}) := by
  have le {U V : Submodule ℝ E} (h : U ≤ V) : inside M U ≤ inside M V :=
    fun x hx => h (show (x : E) ∈ U from hx)
  obtain ⟨κ, b, S, hb⟩ := adapted_chain (fun i => inside M (F i))
    (fun i j => (chain i j).imp le le) (fun i => inside_saturated M (F i))
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex (b.ofZLatticeBasis ℝ M)
  refine ⟨κ, b, inferInstance, fun i => ?_⟩
  have he : inside M (F i) = span ℤ (b '' S i) := hb i
  have hS : {k | (b k : E) ∈ F i} = S i := by
    ext k
    change b k ∈ inside M (F i) ↔ _
    rw [he, b.self_mem_span_image]
  rw [hS]
  have hm : (inside M (F i)).map M.subtype = sect M (F i) := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  have hr : F i = span ℝ (b.ofZLatticeBasis ℝ M '' S i) := by
    calc
      F i = span ℝ (sect M (F i) : Set E) := (full i).symm
      _ = _ := by
        rw [← hm, he, map_span, span_span_of_tower, Set.image_image]
        congr 2
        exact funext fun j => (b.ofZLatticeBasis_apply ℝ M j).symm
  exact ⟨he, hr⟩

variable {U V : Submodule ℝ E} {vs : List (Submodule ℝ E)}

omit [FiniteDimensional ℝ E] in
theorem Cuts.rational_chain (c : Cuts M U V vs) :
    (∀ X ∈ U :: V :: vs, Full M X ∧ U ≤ X) ∧
    (∀ X ∈ U :: V :: vs, ∀ Y ∈ U :: V :: vs, X ≤ Y ∨ Y ≤ X) := by
  induction c with
  | @last U hu uv =>
    have ht : Full M ⊤ := by
      have e : sect M ⊤ = M := by ext; simp [sect]
      rw [Full, e, IsZLattice.span_top]
    simp [hu, ht]
  | @next U V W tail hu uv c ih =>
    constructor
    · intro X hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hu, le_rfl⟩
      exact ⟨(ih.1 _ hx).1, uv.le.trans (ih.1 _ hx).2⟩
    · intro X hx Y hy
      rcases List.mem_cons.mp hx with rfl | hxt <;>
        rcases List.mem_cons.mp hy with rfl | hyt
      · exact Or.inl le_rfl
      · exact Or.inl (uv.le.trans (ih.1 _ hyt).2)
      · exact Or.inr (uv.le.trans (ih.1 _ hxt).2)
      · exact ih.2 _ hxt _ hyt

/-- All cuts, including both endpoints, can be represented in one integral
basis even before any of the boundary inequalities have been tested. -/
theorem Cuts.basis (c : Cuts M U V vs) :
    ∃ (κ : Type) (b : Basis κ ℤ M), Finite κ ∧ ∀ X ∈ U :: V :: vs,
      inside M X = span ℤ (b '' {k | (b k : E) ∈ X}) ∧
      X = span ℝ (b.ofZLatticeBasis ℝ M '' {k | (b k : E) ∈ X}) := by
  let I := {X | X ∈ U :: V :: vs}
  have : Finite I := Set.finite_coe_iff.mpr (List.finite_toSet _)
  obtain ⟨full, chain⟩ := c.rational_chain
  obtain ⟨κ, b, fin, hb⟩ := flag_basis (fun i : I => i.val)
    (fun i => (full _ i.property).1) (fun i j => chain _ i.property _ j.property)
  exact ⟨κ, b, fin, fun X hx => hb ⟨X, hx⟩⟩

end Persistence
