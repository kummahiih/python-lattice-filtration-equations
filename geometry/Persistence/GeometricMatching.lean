import Persistence.Majorization

/-! The geometric matching always exists. Its joint counts are the
intrinsic mixed differences of the two flags' intersection ranks. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {d m n : ℕ}

private theorem increments (f : Fin m → ℕ) (g : Fin (m+1) → ℕ) (start : g 0 = 0)
    (step : ∀ i, g i.succ = g i.castSucc + f i) (j : Fin (m+1)) :
    ∑ i : Fin m with i.val < j.val, f i = g j := by
  induction j using Fin.induction with
  | zero => simp [start]
  | succ i ih =>
    have e : univ.filter (fun k : Fin m => k.val < i.succ.val) =
        insert i (univ.filter (fun k : Fin m => k.val < i.castSucc.val)) := by
      ext k; simp; omega
    rw [e,sum_insert (by simp),ih,step,add_comm]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M N : Submodule ℤ E} (P : Profile M m) (Q : Profile N n)

def grid (i : Fin (m+1)) (j : Fin (n+1)) :=
  finrank ℝ (P.F i ⊓ Q.F j : Submodule ℝ E)

def strip (i : Fin m) (j : Fin (n+1)) :=
  grid P Q i.succ j - grid P Q i.castSucc j

def mult (i : Fin m) (j : Fin n) :=
  strip P Q i j.succ - strip P Q i j.castSucc

theorem strip_mono (i : Fin m) : Monotone (strip P Q i) := by
  intro j k jk
  let X := P.F i.succ ⊓ Q.F j
  let Y := P.F i.castSucc ⊓ Q.F k
  have join : X ⊔ Y ≤ P.F i.succ ⊓ Q.F k := sup_le (inf_le_inf_left _ (Q.mono.monotone jk))
    (inf_le_inf_right (Q.F k) (P.mono (Fin.castSucc_lt_succ (i:=i))).le)
  have meet : X ⊓ Y ≤ P.F i.castSucc ⊓ Q.F j :=
    le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  have sum := X.finrank_sup_add_finrank_inf_eq Y
  have a := finrank_mono join
  have b := finrank_mono meet
  unfold strip grid
  unfold X Y at *
  omega

theorem grid_sum (I : Fin (m+1)) (J : Fin (n+1)) :
    ∑ i : Fin m with i.val < I.val, ∑ j : Fin n with j.val < J.val, mult P Q i j =
      grid P Q I J := by
  have inner (i) : ∑ j : Fin n with j.val < J.val, mult P Q i j = strip P Q i J := by
    refine increments (mult P Q i) (strip P Q i) (by unfold strip grid; rw [Q.first,inf_bot_eq,inf_bot_eq,Nat.sub_self]) ?_ J
    intro j
    exact (Nat.add_sub_of_le (strip_mono P Q i (Fin.castSucc_le_succ j))).symm
  simp_rw [inner]
  refine increments (fun i => strip P Q i J) (fun i => grid P Q i J) (by rw [grid,P.first,bot_inf_eq,finrank_bot]) ?_ I
  intro i
  exact (Nat.add_sub_of_le (finrank_mono (inf_le_inf_right (Q.F J) (P.mono (Fin.castSucc_lt_succ (i:=i))).le))).symm

theorem geometric (size : finrank ℝ E = d) :
    ∃ (a : Fin d → Fin m) (b : Fin d → Fin n), Labels P a ∧ Labels Q b ∧ Geometric P Q a b := by
  let T := Σ i : Fin m, Σ j : Fin n, Fin (mult P Q i j)
  have count : Fintype.card T = d := by
    have e := grid_sum P Q (Fin.last m) (Fin.last n)
    rw [grid,P.last,Q.last,inf_top_eq,finrank_top,size] at e
    simpa [T,Fintype.card_sigma] using e
  let e := (Fintype.equivFinOfCardEq count).symm
  let a := fun k => (e k).1
  let b := fun k => (e k).2.1
  have both : Geometric P Q a b := by
    intro I J
    have cnt := e.sum_comp (fun x : T => if x.1.val < I.val then
      if x.2.1.val < J.val then 1 else 0 else (0 : ℕ))
    rw [Fintype.sum_sigma] at cnt
    have ix : before a I ∩ before b J = univ.filter (fun k => (a k).val < I.val ∧ (b k).val < J.val) := by ext; simp [before]
    rw [ix,card_filter]
    refine Eq.trans ?_ (grid_sum P Q I J)
    simp only [a,b,ite_and]
    rw [cnt]
    simp only [sum_filter,Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val < I.val
    · simp only [h,↓reduceIte]
      apply sum_congr rfl
      intro j _
      by_cases hj : j.val < J.val <;> simp [hj]
    simp [h]
  have last {l : ℕ} (f : Fin d → Fin l) : before f (Fin.last l) = univ := by
    ext k; simp [before]
  refine ⟨a,b,?_,?_,both⟩
  · intro i
    have u := both i (Fin.last n)
    rwa [last,inter_univ,Q.last,inf_top_eq] at u
  intro j
  have u := both (Fin.last m) j
  rwa [last,univ_inter,P.last,top_inf_eq] at u

end Persistence.Smith
