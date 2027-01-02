import Persistence.SmithPresentation
import Persistence.PriceSandwich

/-! CCXXIX §4.2 from the two lattices. No supplied diagonal, profiles,
matching or price optimizers. The geometric matching uses the intrinsic
joint multiplicities of the two flags. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] {d m n : ℕ}

def Compared (t : Fin d → ℝ) (P : Profile M m) (Q : Profile N n) :=
  ∀ (a : Fin d → Fin m) (b : Fin d → Fin n), Labels P a → Labels Q b → Match P Q a b →
    (∑ k, (Q.mean (b k) - P.mean (a k))) = ∑ i, z t i ∧
    (∀ s : Finset (Fin d),
      let shift := ∑ k ∈ s, (Q.mean (b k) - P.mean (a k))
      smallest t s.card ≤ shift ∧ shift ≤ largest t s.card) ∧
    (Monotone a → Monotone b → ∀ j : Fin (d+1),
      let diff := (∑ k : Fin d with k.val < j.val, Q.mean (b k)) -
        (∑ k : Fin d with k.val < j.val, P.mean (a k))
      smallest t j ≤ diff ∧ diff ≤ largest t j)

theorem relative (size : finrank ℝ E = d)
    (mn : M.toAddSubgroup.IsFiniteRelIndex N.toAddSubgroup)
    (nm : N.toAddSubgroup.IsFiniteRelIndex M.toAddSubgroup) :
    ∃ t : Fin d → ℝ, Over M N t ∧ Factors t ∧ (∀ i, ∃ q : ℚ, 0 < q ∧ t i = q) ∧
      (∀ u, Over M N u → Factors u → t = u) ∧
      ∃ (m n : ℕ) (P : Profile M m) (Q : Profile N n),
        P.Exact ∧ Q.Exact ∧ Compared t P Q ∧
        (∃ (a : Fin d → Fin m) (b : Fin d → Fin n),
          Labels P a ∧ Labels Q b ∧ Monotone a ∧ Monotone b) ∧
        (∃ (a : Fin d → Fin m) (b : Fin d → Fin n),
          Labels P a ∧ Labels Q b ∧ Geometric P Q a b) := by
  obtain ⟨t,o,h,rat⟩ := presentation size (Escape.of_indices mn nm)
  obtain ⟨m,P,hp⟩ := Profile.exists_profile M
  obtain ⟨n,Q,hq⟩ := Profile.exists_profile N
  obtain ⟨a,la,ma⟩ := ordered P size
  obtain ⟨b,lb,mb⟩ := ordered Q size
  exact ⟨t,o,h,rat,fun _ => unique o h,m,n,P,Q,hp,hq,fun _ _ l r g =>
    ⟨total_change o h hp hq l r,majorization o h hp hq l r g,polygon o h hp hq l r⟩,
    ⟨a,b,la,lb,ma,mb⟩,geometric P Q size⟩

theorem relative_prices (size : finrank ℝ E = d+1) (rel : Escape.Related M N) :
    ∃ t : Fin (d+1) → ℝ, Over M N t ∧ Factors t ∧
      Escape.distance M N = z t (Fin.last d) - z t 0 ∧
      ∀ q, ∃ A B C, Greatest M (q - z t (Fin.last d)) A ∧ Greatest N q B ∧
        Greatest M (q - z t 0) C ∧ A ≤ B ∧ B ≤ C := by
  obtain ⟨t,o,h,_⟩ := presentation size rel
  refine ⟨t,o,h,Escape.smith_distance o h rel,fun q => ?_⟩
  obtain ⟨A,a⟩ := attained M (q - z t (Fin.last d))
  obtain ⟨B,b⟩ := attained N q
  obtain ⟨C,c⟩ := attained M (q - z t 0)
  exact ⟨A,B,C,a,b,c,price_sandwich o h a b c⟩

end Persistence.Smith
