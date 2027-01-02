import Persistence.SmithPrice

/-! CCXXIX §4.2. Relative majorization without exterior powers. At a
Smith pivot the common sublattice dominates the matched maximum. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {d m n : ℕ}

private theorem selected (x y : Fin d → ℝ) (s : Finset (Fin d)) :
    ∑ i ∈ s, (x i - y i) ≤ (∑ i, max (x i) (y i)) - ∑ i, y i := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, (max (x i) (y i) - y i) :=
      sum_le_sum (fun i _ => sub_le_sub (le_max_left _ _) le_rfl)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sub_nonneg.mpr (le_max_right _ _))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] {t : Fin d → ℝ}
    {P : Profile M m} {Q : Profile N n} {a : Fin d → Fin m} {b : Fin d → Fin n}
    (orbit : Over M N t) (h : Factors t) (hp : P.Exact) (hq : Q.Exact)
    (la : Labels P a) (lb : Labels Q b) (match' : Match P Q a b)

include orbit h hp hq la lb match'

theorem at_pivot (s : Finset (Fin d)) (i : Fin d) :
    let change := ∑ k ∈ s, (Q.mean (b k) - P.mean (a k))
    let step := s.card * z t i
    step - (∑ j, (max (z t j) (z t i) - z t j)) ≤ change ∧
    change ≤ step + ∑ j, (max (z t j) (z t i) - z t i) := by
  obtain ⟨L,disc,lat,ln,le,e,f⟩ := pivot orbit h i
  have cmp := sum_max hp hq la lb match' orbit.rank (h.pos i) le ln
  have up := selected (fun k => Q.mean (b k)) (fun k => P.mean (a k) + z t i) s
  have lo := selected (fun k => P.mean (a k) + z t i) (fun k => Q.mean (b k)) s
  have eq (k) : max (Q.mean (b k)) (P.mean (a k) + z t i) =
      max (P.mean (a k) + z t i) (Q.mean (b k)) := max_comm _ _
  rw [cost_dilate (h.pos i) full_top,dim,finrank_top,orbit.rank] at e
  simp only [eq] at up
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,la.sum hp,lb.sum hq,z] at up lo e f ⊢
  constructor <;> linarith only [lo,up,cmp,e,f]

/-- Every selection, including nonconsecutive pairs. -/
theorem majorization (s : Finset (Fin d)) :
    let change := ∑ k ∈ s, (Q.mean (b k) - P.mean (a k))
    smallest t s.card ≤ change ∧ change ≤ largest t s.card := by
  intro change
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [change,smallest,largest,show ∀ x : Fin d, ¬ d ≤ x.val from fun x => x.isLt.not_ge]
  have size := card_le_univ s
  rw [Fintype.card_fin] at size
  have pos := card_pos.mpr hs
  let i : Fin d := ⟨s.card-1,by omega⟩
  let j : Fin d := ⟨d-s.card,by omega⟩
  rw [lower_pivot h i (by dsimp [i]; omega),upper_pivot h j (by dsimp [j]; omega)]
  exact ⟨(at_pivot orbit h hp hq la lb match' s i).1,(at_pivot orbit h hp hq la lb match' s j).2⟩

omit match' in
theorem total_change :
    ∑ k, (Q.mean (b k) - P.mean (a k)) = ∑ i, z t i := by
  obtain ⟨B,hB,e⟩ := orbit
  rw [sum_sub_distrib,la.sum hp,lb.sum hq,← e,← hB,total B h.pos,add_sub_cancel_left]
  rfl

end Persistence.Smith
