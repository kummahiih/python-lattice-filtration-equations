import LatticeFiltration.FlagRepresentatives

/-! A schedule isolating a single selected adjacent cut. -/

namespace Persistence.FiniteIncidence

open LatticeFiltration PrimeFlags FlagRepresentatives

private theorem rank_at_entry {d : Nat} (r : Fin d → Nat) (i : Fin d) :
    rankAt (rankList r) i.val = r i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      unfold rankAt
      rw [rankList, Fin.val_succ, List.getElem?_cons_succ]
      exact ih (fun i => r i.succ) i

private theorem adjacent_blocks {i j : Nat} {w : List Nat} (adj : j = i + 1)
    (sorted : w.Pairwise (· ≥ ·)) (hi : i ∈ w) (hj : j ∈ w) :
    ∃ L R, w = L ++ j :: i :: R := by
  induction w with
  | nil => simp at hi
  | cons x w ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
    have it : i ∈ w := by
      rcases List.mem_cons.mp hi with eq | mem
      · have jt := (List.mem_cons.mp hj).resolve_left (by omega)
        have := le _ jt
        omega
      · exact mem
    by_cases jt : j ∈ w
    · obtain ⟨L,R,eq⟩ := ih tail it jt
      exact ⟨x :: L,R,by rw [eq,List.cons_append]⟩
    have xj := (List.mem_cons.mp hj).resolve_right jt
    cases w with
    | nil => simp at it
    | cons y w =>
      have yx := le y (by simp)
      have yi : y ≥ i := by
        rcases List.mem_cons.mp it with eq | mem
        · omega
        · exact (List.pairwise_cons.mp tail).1 _ mem
      have yj : y ≠ j := fun eq => jt (by simp [eq])
      exact ⟨[],w,by rw [xj,show i = y by omega]; rfl⟩

/-- Only the prefix between the two transposed letters changes its counts. -/
private theorem swap_counts (L R : List Nat) (i j t k : Nat) (ne : t ≠ L.length + 1) :
    ((L ++ i :: j :: R).take t).count k = ((L ++ j :: i :: R).take t).count k := by
  by_cases le : t ≤ L.length
  · rw [List.take_append_of_le_length le, List.take_append_of_le_length le]
  let u := t - L.length - 2
  rw [show t = L.length + (u + 2) by unfold u; omega,
    List.take_length_add_append, List.take_length_add_append]
  exact ((List.Perm.swap j i (R.take u)).append_left L).count_eq k

/-- Swap the last deletion of grade `j` and the first deletion of grade `i` in
descending order. Only at that cut, and only for that one prefix, does a
selected adjacent test have both nonzero left count and incomplete right count. -/
theorem swap_word {d : Nat} (r : Fin d → Nat) (pos : ∀ i, 0 < r i)
    {selected : Fin d → Prop} (i j : Fin d) (adj : j.val = i.val + 1) (sel : selected i) :
    ∃ w, Schedule (rankList r) w ∧ Ordering.prefixTest selected w.reverse i j 1 (r j - 1) ∧
      ∀ k l a b, Ordering.prefixTest selected w.reverse k l a b →
        a = 0 ∨ b = r l ∨ (k = i ∧ l = j ∧ a = 1 ∧ b = r j - 1) := by
  let D := (reverseOrder (rankList r)).reverse
  have sort : D.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (reverse_sorted _)
  have count (k : Nat) : D.count k = rankAt (rankList r) k := by
    unfold D
    rw [List.count_reverse]
    exact congrFun ((schedule_counts _ _).mp (reverse_valid _)) k
  have mem (k : Fin d) : k.val ∈ D := by
    apply List.count_pos_iff.mp
    rw [count,rank_at_entry]
    exact pos k
  obtain ⟨L,R,eq⟩ := adjacent_blocks adj sort (mem i) (mem j)
  rw [eq] at sort
  let A := L ++ j.val :: i.val :: R
  let B := L ++ i.val :: j.val :: R
  have perm : B.Perm A := (List.Perm.swap j.val i.val R).append_left L
  have total (k : Fin d) : A.count k.val = r k := by
    rw [← rank_at_entry r k, ← count,eq]
  have left (k : Nat) (hk : k ∈ L) : j.val ≤ k :=
    (List.pairwise_append.mp sort).2.2 _ hk _ (by simp)
  have right (k : Nat) (hk : k ∈ R) : k ≤ i.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_append.mp sort).2.1).2).1 k hk
  have il : i.val ∉ L := fun h => by have := left _ h; omega
  have jr : j.val ∉ R := fun h => by have := right _ h; omega
  have ci : (L ++ [i.val]).count i.val = 1 := by
    simp [List.count_append,List.count_eq_zero_of_not_mem il]
  have cj : (L ++ [i.val]).count j.val = r j - 1 := by
    have ne : i.val ≠ j.val := by omega
    rw [← total j]
    simp [A,List.count_append,List.count_cons_of_ne ne,List.count_eq_zero_of_not_mem jr]
  have mid : B.take (L.length + 1) = L ++ [i.val] := by
    rw [show B = L ++ i.val :: j.val :: R from rfl, List.take_length_add_append]
    rfl
  refine ⟨B.reverse,?_,?_⟩
  · apply (schedule_counts _ _).mpr
    funext k
    unfold counts
    rw [List.count_reverse,perm.count_eq]
    rw [← count,eq]
  rw [List.reverse_reverse]
  refine ⟨⟨sel,adj,L.length + 1,by simp [B],mid ▸ ci,mid ▸ cj⟩,?_⟩
  rintro k l a b ⟨_,kl,t,_,hk,hl⟩
  by_cases zero : a = 0
  · exact Or.inl zero
  by_cases full : b = r l
  · exact Or.inr (Or.inl full)
  have inversion (u v : List Nat) (all : (u ++ v).count l.val = r l)
      (ha : u.count k.val = a) (hb : u.count l.val = b) : k.val ∈ u ∧ l.val ∈ v := by
    rw [List.count_append] at all
    exact ⟨List.count_pos_iff.mp (by omega),List.count_pos_iff.mp (by omega)⟩
  by_cases atMid : t = L.length + 1
  · rw [atMid,mid] at hk hl
    have all : ((L ++ [i.val]) ++ (j.val :: R)).count l.val = r l := by
      rw [List.append_assoc,List.singleton_append]
      exact (perm.count_eq _).trans (total l)
    obtain ⟨kin,lin⟩ := inversion _ _ all hk hl
    have lo : i.val ≤ k.val := by
      rcases List.mem_append.mp kin with h | h
      · have := left _ h
        omega
      · simp at h
        omega
    have hi : l.val ≤ j.val := by
      rcases List.mem_cons.mp lin with h | h
      · omega
      · have := right _ h
        omega
    have ki : k = i := Fin.ext (by omega)
    have lj : l = j := Fin.ext (by omega)
    subst k l
    exact Or.inr (Or.inr ⟨rfl,rfl,hk.symm.trans ci,hl.symm.trans cj⟩)
  · have all : (A.take t ++ A.drop t).count l.val = r l := by
      rw [List.take_append_drop,total]
    obtain ⟨kin,lin⟩ := inversion _ _ all
      ((swap_counts L R i.val j.val t _ atMid).symm.trans hk)
      ((swap_counts L R i.val j.val t _ atMid).symm.trans hl)
    have s : (A.take t ++ A.drop t).Pairwise (· ≥ ·) := by
      rw [List.take_append_drop]
      exact sort
    have := (List.pairwise_append.mp s).2.2 _ kin _ lin
    omega

end Persistence.FiniteIncidence
