import Persistence.Precedence

/-!
CCXXIX §6. Reach an arbitrary pair of deletion counts without making any
other adjacent test difficult. All schedules are still in insertion order.
-/
namespace Persistence.Profile

open LatticeFiltration PrimeFlags FiniteIncidence
variable {d : ℕ} {r : Fin d → ℕ} {w : List ℕ}

private theorem content (hw : Schedule (rankList r) w) (i : Fin d) :
    w.count i.val = r i :=
  (congrFun ((schedule_counts _ _).mp hw) i.val).trans (rank_entry _ _)

/-- A reverse word has no prefix with a deletion on the left but
an unfinished right grade. -/
theorem reverse_clean (r : Fin d → ℕ) (t : ℕ) (i j : Fin d) (lt : i < j) :
    let v := (reverseOrder (rankList r)).reverse.take t
    v.count i.val = 0 ∨ v.count j.val = r j := by
  let v := (reverseOrder (rankList r)).reverse
  have sort : v.Pairwise (fun a b => b ≤ a) :=
    List.pairwise_reverse.mpr (reverse_sorted _)
  have cut : (v.take t ++ v.drop t).Pairwise (fun a b => b ≤ a) := by
    rwa [List.take_append_drop]
  by_cases z : (v.take t).count i.val = 0
  · exact Or.inl z
  have mem := List.count_pos_iff.mp (Nat.pos_of_ne_zero z)
  have miss : j.val ∉ v.drop t := fun bad =>
    (not_le_of_gt (show i.val < j.val from lt)) ((List.pairwise_append.mp cut).2.2 _ mem _ bad)
  right
  change (v.take t).count j.val = _
  rw [← content (reverse_valid (rankList r)) j]
  conv_rhs => rw [← List.count_reverse]
  change _ = v.count j.val
  conv_rhs => rw [← List.take_append_drop t v,List.count_append,List.count_eq_zero_of_not_mem miss,
    add_zero]

private theorem through_state (h : Fin d → ℕ) (bd : ∀ i, h i ≤ r i) :
    ∃ w, Schedule (rankList r) w ∧
      (∃ t ≤ w.length, ∀ i : Fin d, (w.reverse.take t).count i.val = h i) ∧
      ∀ t (i j : Fin d), i < j →
        let u := w.reverse.take t
        u.count i.val = 0 ∨ u.count j.val = r j ∨
          u.count i.val ≤ h i ∧ h j ≤ u.count j.val := by
  let g := fun i => r i - h i
  let x := reverseOrder (rankList h)
  let y := reverseOrder (rankList g)
  have cx := content (reverse_valid (rankList h))
  have cy := content (reverse_valid (rankList g))
  refine ⟨y ++ x,?_,⟨x.reverse.length,by simp,?_⟩,?_⟩
  · rw [schedule_counts]
    funext a
    by_cases ha : a < d
    · let i : Fin d := ⟨a,ha⟩
      change (y ++ x).count i.val = rankAt (rankList r) i.val
      rw [List.count_append,cy,cx,rank_entry,Nat.sub_add_cancel (bd i)]
    have out (s : Fin d → ℕ) : rankAt (rankList s) a = 0 := by
      rw [rankAt,List.getElem?_eq_none (by rw [rankList_length]; omega)]
      rfl
    change (y ++ x).count a = _
    rw [List.count_append,← counts.eq_def,← counts.eq_def]
    rw [(schedule_counts _ _).mp (reverse_valid (rankList g)),
      (schedule_counts _ _).mp (reverse_valid (rankList h)),out,out,out]
  · intro i
    rw [List.reverse_append,List.take_left,List.count_reverse,cx]
  intro t i j lt
  rw [List.reverse_append]
  dsimp only
  rcases le_total t x.reverse.length with ht|ht
  · rw [List.take_append_of_le_length ht]
    rcases reverse_clean h t i j lt with z|e
    · exact Or.inl z
    exact Or.inr (Or.inr ⟨prefix_bound (reverse_valid _) i t,e.ge⟩)
  rw [List.take_append,List.take_of_length_le ht,List.count_append,List.count_append,
    List.count_reverse,List.count_reverse,cx,cx]
  rcases reverse_clean g (t - x.reverse.length) i j lt with z|e
  · exact Or.inr (Or.inr ⟨by rw [z,add_zero],Nat.le_add_right _ _⟩)
  exact Or.inr (Or.inl (by rw [e,Nat.add_sub_of_le (bd j)]))

/-- The deletion word reaches the prescribed pair. Every nontrivial
test in it is at the same boundary and weakly easier. -/
theorem through_pair (i j : Fin d) (adj : j.val = i.val + 1)
    {a b : ℕ} (ha : a ≤ r i) (hb : b ≤ r j) :
    ∃ w, Schedule (rankList r) w ∧
      (∃ t ≤ w.length, (w.reverse.take t).count i.val = a ∧
        (w.reverse.take t).count j.val = b) ∧
      ∀ t (u v : Fin d), v.val = u.val + 1 →
        let z := w.reverse.take t
        z.count u.val = 0 ∨ z.count v.val = r v ∨
          u = i ∧ v = j ∧ z.count u.val ≤ a ∧ b ≤ z.count v.val := by
  let h := fun k : Fin d => if k < i then 0 else if k = i then a else if k = j then b else r k
  have bd (k : Fin d) : h k ≤ r k := by
    unfold h
    split
    · exact Nat.zero_le _
    split
    · next eq => rwa [eq]
    split
    · next eq => rwa [eq]
    exact le_rfl
  have hi : h i = a := by simp [h]
  have hj : h j = b := by simp [h,show ¬ j < i by omega,show j ≠ i by omega]
  obtain ⟨w,hw,⟨t,ht,hit⟩,all⟩ := through_state h bd
  refine ⟨w,hw,⟨t,ht,(hit i).trans hi,(hit j).trans hj⟩,?_⟩
  intro s u v uv
  rcases all s u v (by omega) with z|e|⟨lo,up⟩
  · exact Or.inl z
  · exact Or.inr (Or.inl e)
  rcases lt_trichotomy u i with lt|eq|gt
  · exact Or.inl (Nat.eq_zero_of_le_zero (by simpa [h,lt] using lo))
  · have eq' : v = j := by omega
    rw [eq,hi] at lo
    rw [eq',hj] at up
    exact Or.inr (Or.inr ⟨eq,eq',by rwa [eq],by rwa [eq']⟩)
  have hv : h v = r v := by
    simp [h,show ¬ v < i by omega,show v ≠ i by omega,show v ≠ j by omega]
  exact Or.inr (Or.inl (le_antisymm (prefix_bound hw v s) (hv ▸ up)))

/-- Conversely, if widths are positive, the same condition on adjacent
pairs characterizes the reverse word. -/
theorem reverse_only (hw : Schedule (rankList r) w) (pos : ∀ i, 0 < r i)
    (clean : ∀ t ≤ w.length, ∀ i j : Fin d, j.val = i.val + 1 →
      (w.reverse.take t).count i.val = 0 ∨ (w.reverse.take t).count j.val = r j) :
    w = reverseOrder (rankList r) := by
  have far (t : ℕ) (ht : t ≤ w.length) (i j : Fin d) (lt : i < j)
      (mem : i.val ∈ w.reverse.take t) : (w.reverse.take t).count j.val = r j := by
    have next (n : ℕ) (hn : i.val + n < d) :
        0 < (w.reverse.take t).count (i.val + n) ∧
        (0 < n → (w.reverse.take t).count (i.val + n) = r ⟨i.val+n,hn⟩) := by
      induction n with
      | zero => exact ⟨List.count_pos_iff.mpr mem,fun hn => by omega⟩
      | succ n ih =>
        have e := (clean t ht ⟨i.val+n,by omega⟩ ⟨i.val+n+1,hn⟩ rfl).resolve_left
          (ih (by omega)).1.ne'
        exact ⟨(pos _).trans_eq e.symm,fun _ => e⟩
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val by omega)
    have h := (next n (by omega)).2 (by omega)
    rw [show (⟨i.val + n,by omega⟩ : Fin d) = j from Fin.ext e.symm,← e] at h
    exact h
  have sorted : w.reverse.Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb lt
    by_contra! bad
    have bound (m) (hm : m < w.reverse.length) : w.reverse[m] < d := by
      have l := scheduled_bound hw (List.mem_reverse.mp (List.getElem_mem hm))
      rwa [rankList_length] at l
    let i : Fin d := ⟨w.reverse[a],bound a ha⟩
    let j : Fin d := ⟨w.reverse[b],bound b hb⟩
    have start : i.val ∈ w.reverse.take b := by
      have h := List.getElem_mem (show a < (w.reverse.take b).length by rw [List.length_take]; omega)
      rwa [List.getElem_take] at h
    have finish : j.val ∈ w.reverse.drop b := by
      have h := List.getElem_mem (show 0 < (w.reverse.drop b).length by rw [List.length_drop]; omega)
      rwa [List.getElem_drop] at h
    have e := far b (by simpa using hb.le) i j bad start
    have h := content hw j
    conv_lhs at h => rw [← List.count_reverse,← List.take_append_drop b w.reverse,
      List.count_append,e]
    have := List.count_pos_iff.mpr finish
    omega
  apply List.Perm.eq_of_pairwise' (List.pairwise_reverse.mp sorted) (reverse_sorted _)
  rw [List.perm_iff_count]
  exact fun a => congrFun (((schedule_counts _ _).mp hw).trans
    ((schedule_counts _ _).mp (reverse_valid _)).symm) a

end Persistence.Profile
