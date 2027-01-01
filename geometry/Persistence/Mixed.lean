import Persistence.SharpTriple
import Persistence.PartialSums
import Persistence.Duality

/-!
CCXXX §6. The numerical cutoff gives distributivity even for a
mixture of primal sums and annihilators of dual sums. The stronger
relative estimate supplied by minimality pays for the shared overlap.
-/
noncomputable section
namespace Persistence.Adaptation
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} {A B C : Submodule ℝ E} {δ ε : ℝ}

/-- The bound on the increase of cost from any rational base section. -/
def Gain (M : Submodule ℤ E) (δ : ℝ) (A : Submodule ℝ E) :=
  Full M A ∧ ∀ I, Full M I → I ≤ A → cost M A - cost M I ≤ δ * (dim A - dim I)

def Mixed (M : Submodule ℤ E) (δ : ℝ) (A : Submodule ℝ E) :=
  Gain M δ A ∨ Gain (dual M) δ Aᗮ

theorem Gain.mono (a : Gain M δ A) (le : δ ≤ ε) : Gain M ε A :=
  ⟨a.1,fun I hi sub => (a.2 I hi sub).trans
    (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr (dim_mono sub)))⟩

variable [DiscreteTopology M]

theorem Gain.upper (a : Gain M δ A) : cost M A ≤ δ * dim A := by
  simpa [(bot_cost (M := M)).2,dim] using a.2 ⊥ full_bot bot_le

omit [MeasurableSpace E] [BorelSpace E] in
private theorem dim_proper (prop : A < ⊤) : dim A ≤ (finrank ℝ E : ℝ) - 1 := by
  have t := finrank_lt_finrank_of_lt prop
  rw [finrank_top] at t
  rw [le_sub_iff_add_le,dim]
  exact_mod_cast Nat.succ_le_of_lt t

theorem Gain.bound (a : Gain M δ A) (h : Normalized M) (pos : 0 ≤ δ)
    (rank : 2 ≤ finrank ℝ E) : cost M A ≤ δ * (finrank ℝ E - 1) := by
  rcases (le_top : A ≤ ⊤).eq_or_lt with rfl | prop
  · rw [h.unit]
    apply mul_nonneg pos
    exact sub_nonneg.mpr (by exact_mod_cast le_trans (by decide : 1 ≤ 2) rank)
  exact a.upper.trans (mul_le_mul_of_nonneg_left (dim_proper prop) pos)

variable [IsZLattice ℝ M]

theorem Mixed.full (a : Mixed M δ A) : Full M A :=
  a.elim And.left (fun b => dual_full_iff.mp b.1)

theorem Mixed.opposite (a : Mixed M δ A) : Mixed (dual M) δ Aᗮ := by
  rcases a with b | b
  · right
    simpa only [dual_dual,orthogonal_orthogonal] using b
  exact Or.inl b

theorem Mixed.bound (a : Mixed M δ A) (h : Normalized M) (pos : 0 ≤ δ)
    (rank : 2 ≤ finrank ℝ E) : cost M A ≤ δ * (finrank ℝ E - 1) := by
  have ha := a.full
  rcases a with b | b
  · exact b.bound h pos rank
  rw [← normalized_dual_cost h ha]
  exact b.bound (normalized_dual h) pos rank

theorem Mixed.cost_lt (a : Mixed M δ A) (h : Normalized M) (pos : 0 ≤ δ)
    (rank : 2 ≤ finrank ℝ E) (cut : (5 * (finrank ℝ E : ℝ) - 4) * δ < 6 * cTwo) :
    cost M A < cThree := by
  linarith only [a.bound h pos rank, constants.2.1,cut,pos]

private theorem pair_bound (h : Normalized M) (pos : 0 ≤ δ)
    (rank : 2 ≤ finrank ℝ E) (cut : (5 * (finrank ℝ E : ℝ) - 4) * δ < 6 * cTwo)
    (a : Gain M δ A) (b : Gain M δ B) (c : Mixed M δ C) (pa : A < ⊤) (pb : B < ⊤)
    (pen : 3 * cTwo + cost M (A ⊓ B) / 2 ≤ cost M A + cost M B + cost M C) : False := by
  have inc := a.2 (A ⊓ B) (a.1.inf b.1) inf_le_left
  have modular : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
    unfold dim
    exact_mod_cast A.finrank_sup_add_finrank_inf_eq B
  have cap := dim_mono (le_top : A ⊔ B ≤ ⊤)
  rw [show dim (⊤ : Submodule ℝ E) = finrank ℝ E by rw [dim,finrank_top]] at cap
  have total : dim A + dim B + finrank ℝ E - 1 - dim (A ⊓ B)/2 ≤ (5 * finrank ℝ E - 4)/2 := by
    linarith only [modular,cap,dim_proper pa,dim_proper pb]
  linarith only [inc,a.upper,b.upper,c.bound h pos rank,pen,cut,
    mul_le_mul_of_nonneg_left total pos]

private def Majority (M : Submodule ℤ E) (δ : ℝ) (A B C : Submodule ℝ E) :=
  Gain M δ A ∧ Gain M δ B ∨ Gain M δ B ∧ Gain M δ C ∨ Gain M δ C ∧ Gain M δ A

private theorem primal_majority (h : Normalized M) (pos : 0 ≤ δ)
    (rank : 2 ≤ finrank ℝ E) (cut : (5 * (finrank ℝ E : ℝ) - 4) * δ < 6 * cTwo)
    (a : Mixed M δ A) (b : Mixed M δ B) (c : Mixed M δ C) (maj : Majority M δ A B C) :
    A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  rcases (le_top : A ≤ ⊤).eq_or_lt with rfl | pa
  · simp
  rcases (le_top : B ≤ ⊤).eq_or_lt with rfl | pb
  · simp
  rcases (le_top : C ≤ ⊤).eq_or_lt with rfl | pc
  · simp
  by_contra fail
  obtain ⟨ab,bc,ca⟩ := triple_penalty h a.full b.full c.full fail
  rcases maj with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact pair_bound h pos rank cut x y c pa pb ab
  · exact pair_bound h pos rank cut x y a pb pc (by linarith only [bc])
  · exact pair_bound h pos rank cut x y b pc pa (by linarith only [ca])

omit [MeasurableSpace E] [BorelSpace E] in
private theorem perp_meet (A B : Submodule ℝ E) : (A ⊓ B)ᗮ = Aᗮ ⊔ Bᗮ := by
  have e := congrArg Submodule.orthogonal (inf_orthogonal Aᗮ Bᗮ)
  simpa only [orthogonal_orthogonal] using e

theorem mixed_triple (h : Normalized M) (pos : 0 ≤ δ)
    (rank : 2 ≤ finrank ℝ E) (cut : (5 * (finrank ℝ E : ℝ) - 4) * δ < 6 * cTwo)
    (a : Mixed M δ A) (b : Mixed M δ B) (c : Mixed M δ C) :
    A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  have sides : Majority M δ A B C ∨ Majority (dual M) δ Bᗮ Aᗮ Cᗮ := by
    unfold Mixed at a b c
    unfold Majority
    tauto
  rcases sides with maj | maj
  · exact primal_majority h pos rank cut a b c maj
  have q := primal_majority (normalized_dual h) pos rank cut b.opposite a.opposite c.opposite maj
  have e := congrArg Submodule.orthogonal q
  simp only [perp_meet,← inf_orthogonal,orthogonal_orthogonal] at e
  rw [inf_sup_assoc_of_le B (show A ⊓ C ≤ A from inf_le_left), e, ← inf_assoc,
    inf_eq_left.mpr (show A ≤ B ⊔ A from le_sup_right)]

end Persistence.Adaptation
