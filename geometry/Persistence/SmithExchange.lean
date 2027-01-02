import Persistence.SmithPair
import Persistence.SmithOrder

/-! Sort an integral presentation by divisibility. Each exchange changes
the bases of both lattices while preserving the embedded pair. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : Submodule ℤ E} {d : ℕ}

omit [InnerProductSpace ℝ E] in
private theorem replace_le (b c : Fin d → E) (i j : Fin d)
    (same : ∀ k, k ≠ i → k ≠ j → b k = c k)
    (swap : span ℤ ({b i,b j} : Set E) = span ℤ ({c i,c j} : Set E)) :
    span ℤ (Set.range b) ≤ span ℤ (Set.range c) := by
  have incl : span ℤ ({b i,b j} : Set E) ≤ span ℤ (Set.range c) := by
    rw [swap]
    apply span_mono
    intro x hx
    rcases hx with rfl|hx
    · exact Set.mem_range_self i
    exact ⟨j,(Set.mem_singleton_iff.mp hx).symm⟩
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  by_cases a : k = i
  · exact incl (subset_span (by simp [a]))
  by_cases e : k = j
  · exact incl (subset_span (by simp [e]))
  rw [same _ a e]
  exact subset_span (Set.mem_range_self k)

omit [InnerProductSpace ℝ E] in
private theorem replace_span (b c : Fin d → E) (i j : Fin d)
    (same : ∀ k, k ≠ i → k ≠ j → b k = c k)
    (swap : span ℤ ({b i,b j} : Set E) = span ℤ ({c i,c j} : Set E)) :
    span ℤ (Set.range b) = span ℤ (Set.range c) :=
  le_antisymm (replace_le b c i j same swap)
    (replace_le c b i j (fun k a e => (same k a e).symm) swap.symm)

theorem sorted (seed : ∃ v : Fin d → ℕ, (∀ i, 0 < v i) ∧ Over M N (fun i => (v i : ℝ))) :
    ∃ v : Fin d → ℕ, (∀ i, 0 < v i) ∧ Over M N (fun i => (v i : ℝ)) ∧
      ∀ i j, i ≤ j → v i ∣ v j := by
  let P (v : Fin d → ℕ) := (∀ i, 0 < v i) ∧ Over M N (fun i => (v i : ℝ))
  suffices ∃ v, P v ∧ ∀ i j, i ≤ j → v i ∣ v j by
    obtain ⟨v,⟨pos,o⟩,dvd⟩ := this
    exact ⟨v,pos,o,dvd⟩
  apply ordered_exists P seed (fun _ hv => hv.1)
  rintro v ⟨pos,b,hb,hn⟩ i j lt
  have ne := lt.ne
  obtain ⟨x,y,old,new⟩ := pair (b i) (b j) (v i) (v j) (pos i) (pos j)
  let c (k : Fin d) := if k = i then x else if k = j then y else b k
  let w (k : Fin d) :=
    if k = i then Nat.gcd (v i) (v j) else if k = j then Nat.lcm (v i) (v j) else v k
  have e : span ℤ (Set.range c) = span ℤ (Set.range b) := by
    apply replace_span c b i j
    · intro k a f
      simp [c,a,f]
    simpa [c,ne.symm] using old
  have sp : ⊤ ≤ span ℝ (Set.range c) := by
    rw [← span_span_of_tower ℤ ℝ,e,span_span_of_tower,b.span_eq]
  let B := basisOfTopLeSpanOfCardEqFinrank c sp
    ((finrank_eq_card_basis b).symm)
  have he : ⇑B = c := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  change (∀ i, 0 < w i) ∧ Over M N (fun i => (w i : ℝ))
  refine ⟨?_,B,by rw [he,e,hb],?_⟩
  · intro k
    unfold w
    split_ifs
    · exact Nat.gcd_pos_of_pos_left _ (pos i)
    · exact Nat.lcm_pos (pos i) (pos j)
    exact pos k
  rw [← hn,lattice,lattice,he]
  apply replace_span _ _ i j
  · intro k a f
    simp [w,c,a,f]
  simpa [w,c,ne.symm,Nat.cast_smul_eq_nsmul] using new

end Persistence.Smith
