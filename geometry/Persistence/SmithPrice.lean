import Persistence.SmithLabels
import Persistence.Escape

/-! Price comparison via the common sublattice at one Smith pivot.
The argument uses only genuine supporting subspaces. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {d m n : ℕ}

theorem ranked_sum (x y : Fin d → ℝ)
    (bound : ∀ i, i.val + 1 ≤ (univ.filter fun k => x k ≤ y i).card) :
    ∑ i, x i ≤ ∑ i, y i := by
  rw [← Equiv.sum_comp (Tuple.sort x) x]
  apply sum_le_sum
  intro i _
  by_contra! h
  have le : (univ.filter fun k => x k ≤ y i).card ≤ (Iio i).card := by
    refine card_le_card_of_injOn (Tuple.sort x).symm ?_ (Tuple.sort x).symm.injective.injOn
    intro k hk
    apply mem_Iio.mpr
    by_contra! he
    have e : x (Tuple.sort x i) ≤ x (Tuple.sort x ((Tuple.sort x).symm k)) :=
      Tuple.monotone_sort x he
    rw [Equiv.apply_symm_apply] at e
    exact h.not_ge (e.trans (mem_filter.mp hk).2)
  rw [Fin.card_Iio] at le
  exact Nat.not_succ_le_self _ ((bound i).trans le)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N L : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] [DiscreteTopology L] [IsZLattice ℝ L]
    {U V : Submodule ℝ E} {s t : ℝ} {P : Profile M m} {Q : Profile N n}
    {a : Fin d → Fin m} {b : Fin d → Fin n}

theorem price_mono (le : L ≤ M) (l : Supports L U s) (r : Supports M V t) (lt : s < t) :
    U ≤ V := by
  obtain ⟨_,bd⟩ := between_of_le le
  have u := bd.full.mpr l.1
  have costle := (bd.bounds (u.inf r.1) u inf_le_left).1
  have own := l.2 _ (bd.full.mp (u.inf r.1))
  have opp := r.2 _ (u.sup r.1)
  have prices := priced_submodular u r.1 t
  by_contra ne
  have sub : U ⊓ V < U := lt_of_le_of_ne inf_le_left fun e => ne (e.ge.trans inf_le_right)
  have gap := mul_pos (sub_pos.mpr lt) (sub_pos.mpr (dim_strict sub))
  unfold score at *
  linarith only [own,opp,costle,prices,gap]

/-- At each supporting price, the new span lies under the old grades
whose entry prices are at most the translated price. -/
theorem cap (h : P.Exact) {u : ℝ} (pos : 0 < u) (le : L ≤ dilate u M)
    (sup : Supports L U s) :
    ∃ i, U ≤ P.F i ∧ ∀ j : Fin m, j.val < i.val → P.mean j + Real.logb 2 u ≤ s := by
  classical
  let S := univ.filter (fun i : Fin (m+1) => U ≤ P.F i)
  have ne : S.Nonempty := ⟨Fin.last m,mem_filter.mpr ⟨mem_univ _,by rw [P.last]; exact le_top⟩⟩
  let i := S.min' ne
  refine ⟨i,(mem_filter.mp (min'_mem S ne)).2,?_⟩
  intro j hj
  by_contra! strict
  have := dilate_lattice M pos
  have e := price_mono le sup ((Escape.support_scale pos _).mpr (P.grade_face h j).left) strict
  have pr : i ≤ j.castSucc := min'_le S j.castSucc (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact (not_le_of_gt hj) pr

def Match (P : Profile M m) (Q : Profile N n) (a : Fin d → Fin m) (b : Fin d → Fin n) :=
  (Monotone a ∧ Monotone b) ∨ Geometric P Q a b

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] in
theorem Match.dim (match' : Match P Q a b) (la : Labels P a) (lb : Labels Q b)
    (i j) (u : U ≤ P.F i) (v : U ≤ Q.F j) :
    finrank ℝ U ≤ (before a i ∩ before b j).card := by
  rcases match' with ⟨ma,mb⟩|geom
  · have cases : before a i ⊆ before b j ∨ before b j ⊆ before a i := by
      by_cases sub : before a i ⊆ before b j
      · exact Or.inl sub
      obtain ⟨x,hx,nx⟩ := not_subset.mp sub
      simp only [before,mem_filter,mem_univ,true_and] at hx nx ⊢
      right
      intro y hy
      have g := (mem_filter.mp hy).2
      have lo : y ≤ x := le_of_not_gt fun lt => nx (lt_of_le_of_lt (Fin.le_def.mp (mb lt.le)) g)
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Fin.le_def.mp (ma lo)) hx⟩
    rcases cases with c|c
    · rw [inter_eq_left.mpr c,la]
      exact finrank_mono u
    rw [inter_eq_right.mpr c,lb]
    exact finrank_mono v
  rw [geom]
  exact finrank_mono (le_inf u v)

/-- The maximum of the two entry prices, summed over either matching,
is bounded by the cost of any common sublattice. -/
theorem sum_max (hp : P.Exact) (hq : Q.Exact) (la : Labels P a) (lb : Labels Q b)
    (match' : Match P Q a b) (size : finrank ℝ E = d) {u : ℝ} (pos : 0 < u)
    (le : L ≤ dilate u M) (ln : L ≤ N) :
    ∑ k, max (P.mean (a k) + Real.logb 2 u) (Q.mean (b k)) ≤ cost L ⊤ := by
  obtain ⟨l,R,hr⟩ := Profile.exists_profile L
  obtain ⟨c,lc,mc⟩ := ordered R size
  have eq := lc.sum hr
  rw [← eq]
  apply ranked_sum
  intro i
  have sup := (R.grade_face hr (c i)).right
  obtain ⟨x,hx,ax⟩ := cap hp pos le sup
  obtain ⟨y,hy,by'⟩ := cap hq (by norm_num : (0:ℝ) < 1)
    (show L ≤ dilate 1 N by rw [Escape.one_dilate]; exact ln) sup
  have bound : i.val + 1 ≤ finrank ℝ (R.F (c i).succ) := by
    rw [← lc,← Fin.card_Iic]
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_le (mc (mem_Iic.mp hk))⟩
  apply (bound.trans (match'.dim la lb x y hx hy)).trans
  apply card_le_card
  intro k hk
  obtain ⟨l,r⟩ := mem_inter.mp hk
  exact mem_filter.mpr ⟨mem_univ _,max_le (ax _ (mem_filter.mp l).2)
    (by simpa using by' _ (mem_filter.mp r).2)⟩

end Persistence.Smith
