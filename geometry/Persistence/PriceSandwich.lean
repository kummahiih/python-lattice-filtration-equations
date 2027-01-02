import Persistence.GeometricMatching

/-! Localization of the entire maximizing flag and polygon bounds. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] {d m n : ℕ}

def Greatest (M : Submodule ℤ E) (q : ℝ) (U : Submodule ℝ E) :=
  Supports M U q ∧ ∀ V, Supports M V q → V ≤ U

theorem attained (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] (q : ℝ) :
    ∃ U, Greatest M q U := by
  obtain ⟨A,hA,best⟩ := Set.exists_min_image _ (fun U => score M U q) (finite_better (M:=M) ⊥ q)
    ⟨⊥,full_bot,le_rfl⟩
  have ha : Supports M A q := by
    refine ⟨hA.1,fun V hv => ?_⟩
    exact (le_total (score M V q) (score M ⊥ q)).elim
      (fun e => best V ⟨hv,e⟩) (fun e => hA.2.trans e)
  have fin : {U | Supports M U q}.Finite := (finite_better (M:=M) ⊥ q).subset
    (fun U h => ⟨h.1,h.2 _ full_bot⟩)
  obtain ⟨U,hu,top⟩ := Set.exists_max_image _ dim fin ⟨A,ha⟩
  change Supports M U q at hu
  refine ⟨U,hu,fun V hv => ?_⟩
  have good : Supports M (U ⊔ V) q := by
    refine ⟨hu.1.sup hv.1,fun X hx => ?_⟩
    linarith only [priced_submodular hu.1 hv.1 q,hu.2 X hx,hv.2 _ (hu.1.inf hv.1)]
  by_contra bad
  exact (dim_strict (lt_of_le_of_ne le_sup_left (fun e => bad (le_sup_right.trans e.ge))) :
    dim U < dim (U ⊔ V)).not_ge (top _ good)

theorem greatest_mono {q : ℝ} {U V : Submodule ℝ E} (le : N ≤ M)
    (u : Supports N U q) (v : Greatest M q V) : U ≤ V := by
  obtain ⟨_,bd⟩ := between_of_le le
  have f := bd.full.mpr u.1
  have g := v.1.1
  have e := (bd.bounds (f.inf g) f inf_le_left).1
  have a := u.2 _ (bd.full.mp (f.inf g))
  have b := priced_submodular f g q
  apply (le_sup_left : U ≤ U ⊔ V).trans
  apply v.2 (U ⊔ V)
  refine ⟨f.sup g,fun X hx => ?_⟩
  have c := v.1.2 X hx
  unfold score at *
  linarith only [a,b,c,e]

theorem price_sandwich {t : Fin (d+1) → ℝ} (orbit : Over M N t) (h : Factors t)
    {A B C : Submodule ℝ E} {q : ℝ}
    (old : Greatest M (q - z t (Fin.last d)) A) (new : Greatest N q B)
    (high : Greatest M (q - z t 0) C) : A ≤ B ∧ B ≤ C := by
  have scale {i : Fin (d+1)} {X : Submodule ℝ E} :
      Supports (dilate (t i) M) X q ↔ Supports M X (q - z t i) := by
    have e := Escape.support_scale (M:=M) (V:=X) (h.pos i) (q - z t i)
    rwa [z,sub_add_cancel] at e
  have lo : dilate (t (Fin.last d)) M ≤ N ∧ N ≤ dilate (t 0) M := by
    obtain ⟨b,hb,hn⟩ := orbit
    rw [← hb,← hn,← constant,← constant]
    exact ⟨lattice_le _ (fun i => h.divides _ _ (Fin.le_last i)),
      lattice_le _ (fun i => h.divides _ _ (Fin.zero_le i))⟩
  have := dilate_lattice M (h.pos 0)
  have := dilate_lattice M (h.pos (Fin.last d))
  exact ⟨greatest_mono lo.1 (scale.mpr old.1) new,
    greatest_mono lo.2 new.1 ⟨scale.mpr high.1,fun X incl => high.2 X (scale.mp incl)⟩⟩

theorem polygon {t : Fin d → ℝ} (orbit : Over M N t) (h : Factors t)
    {P : Profile M m} {Q : Profile N n} (hp : P.Exact) (hq : Q.Exact)
    {a : Fin d → Fin m} {b : Fin d → Fin n} (la : Labels P a) (lb : Labels Q b)
    (ma : Monotone a) (mb : Monotone b) (j : Fin (d+1)) :
    let diff := (∑ k : Fin d with k.val < j.val, Q.mean (b k)) -
      (∑ k : Fin d with k.val < j.val, P.mean (a k))
    smallest t j ≤ diff ∧ diff ≤ largest t j := by
  let s := univ.filter (fun k : Fin d => k.val < j.val)
  have card : s.card = j.val := by
    by_cases small : j.val < d
    · have eq : s = Iio (⟨j.val,small⟩ : Fin d) := by ext; simp [s,Fin.lt_def]
      rw [eq,Fin.card_Iio]
    have eq : s = univ := by ext k; simp only [s,mem_filter,mem_univ,true_and,iff_true]; omega
    rw [eq,card_univ,Fintype.card_fin]; omega
  have le := majorization orbit h hp hq la lb (Or.inl ⟨ma,mb⟩) s
  simpa only [card,sum_sub_distrib] using le

end Persistence.Smith
