import Persistence.MeanBounds

/-!
CCXXIX §6. The exact mass of all deletions on one grade before
any on the next. Merge the two labels, preserving the position of
every other deletion, and compute the change in inversion number.
-/
noncomputable section
namespace Persistence.Packing
open LatticeFiltration PrimeFlags FiniteIncidence
open scoped Classical

variable {p d : ℕ} {r : Fin d → ℕ} {w : List ℕ}

/-- Insertion orders put every right letter before every left letter. -/
def separated (i : ℕ) (w : List ℕ) : Prop :=
  ∃ x y, w = x ++ y ∧ i ∉ x ∧ i+1 ∉ y

private theorem sep_cons (i a : ℕ) (w : List ℕ) :
    separated i (a::w) ↔ separated i w ∧ (a = i → i+1 ∉ w) := by
  constructor
  · rintro ⟨x,y,e,hx,hy⟩
    cases x with
    | nil =>
      simp only [List.nil_append] at e
      subst y
      have out : i+1 ∉ w := fun bad => hy (List.mem_cons_of_mem _ bad)
      exact ⟨⟨[],w,rfl,by simp,out⟩,fun _ => out⟩
    | cons b x =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      simp only [List.mem_cons,not_or] at hx
      exact ⟨⟨x,y,rfl,hx.2,hy⟩,fun eq => (hx.1 eq.symm).elim⟩
  rintro ⟨⟨x,y,rfl,hx,hy⟩,out⟩
  by_cases eq : a = i
  · exact ⟨[],_,rfl,by simp,by simpa [eq] using out eq⟩
  exact ⟨a::x,y,rfl,by simp [Ne.symm eq,hx],hy⟩

private def collapse (i a : ℕ) := if a = i+1 then i else a

private theorem collapse_count (i k : ℕ) (w : List ℕ) :
    (w.map (collapse i)).count k =
      if k = i then w.count i + w.count (i+1) else if k = i+1 then 0 else w.count k := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,collapse]
    split_ifs <;> omega

private theorem collapse_pairs (i : ℕ) (h : separated i w) :
    pairs w = pairs (w.map (collapse i)) + w.count i * w.count (i+1) := by
  induction w with
  | nil => simp [pairs]
  | cons a w ih =>
    obtain ⟨tail,out⟩ := (sep_cons i a w).mp h
    have e : w.countP (fun n => decide (n < a)) =
        (w.map (collapse i)).countP (fun n => decide (n < collapse i a)) +
          if a = i+1 then w.count i else 0 := by
      clear out tail ih h
      induction w with
      | nil => simp
      | cons b w ih =>
        simp only [List.map_cons,List.countP_cons,List.count_cons,ih,beq_iff_eq,
          decide_eq_true_eq]
        unfold collapse
        split_ifs <;> omega
    rw [pairs,List.map_cons,pairs,e,ih tail,List.count_cons,List.count_cons]
    simp only [beq_iff_eq]
    by_cases same : a = i
    · simp [same,List.count_eq_zero_of_not_mem (out same)]
    by_cases next : a = i+1
    · rw [ite_eq_left next,ite_eq_left next,ite_eq_right same,add_zero,Nat.mul_add,Nat.mul_one]
      omega
    simp [same,next,add_assoc]

private theorem collapse_unique (i : ℕ) {x y : List ℕ} (a : separated i x) (b : separated i y)
    (cnt : x.count (i+1) = y.count (i+1)) (e : x.map (collapse i) = y.map (collapse i)) : x = y := by
  induction x generalizing y with
  | nil => simpa using e.symm
  | cons k x ih =>
    cases y with
    | nil => simp at e
    | cons l y =>
      obtain ⟨hx,ex⟩ := (sep_cons _ _ _).mp a
      obtain ⟨hy,ey⟩ := (sep_cons _ _ _).mp b
      obtain ⟨head,tail⟩ := List.cons.inj e
      simp only [List.count_cons,beq_iff_eq] at cnt
      have same : k = l := by
        have lx := fun eq => List.count_eq_zero_of_not_mem (ex eq)
        have ly := fun eq => List.count_eq_zero_of_not_mem (ey eq)
        unfold collapse at head
        split_ifs at head <;> grind
      subst l
      rw [ih hx hy (Nat.add_right_cancel cnt) tail]

private theorem collapse_onto (i b : ℕ) (miss : i+1 ∉ w) (le : b ≤ w.count i) :
    ∃ x, separated i x ∧ x.count (i+1) = b ∧ x.map (collapse i) = w := by
  induction w generalizing b with
  | nil =>
    simp only [List.count_nil,Nat.le_zero] at le
    exact ⟨[],⟨[],[],rfl,by simp,by simp⟩,le.symm,rfl⟩
  | cons k w ih =>
    simp only [List.mem_cons,not_or] at miss
    simp only [List.count_cons,beq_iff_eq] at le
    by_cases zero : b = 0
    · refine ⟨k::w,⟨[],_,rfl,by simp,by simp [miss]⟩,?_,?_⟩
      · rw [zero,List.count_eq_zero]; simp [miss]
      conv_rhs => rw [← List.map_id (l := k::w)]
      exact List.map_congr_left (fun a ha => ite_eq_right (by
        intro e
        subst a
        simp [miss] at ha))
    by_cases eq : k = i
    · subst k
      obtain ⟨x,s,c,e⟩ := ih (b-1) miss.2 (by simp at le; omega)
      exact ⟨(i+1)::x,(sep_cons _ _ _).mpr ⟨s,by simp⟩,by simp [c]; omega,
        by rw [List.map_cons,e]; simp [collapse]⟩
    obtain ⟨x,s,c,e⟩ := ih b miss.2 (by simpa [eq] using le)
    exact ⟨k::x,(sep_cons _ _ _).mpr ⟨s,fun bad => (eq bad).elim⟩,
      by simp [c,Ne.symm miss.1],by rw [List.map_cons,e]; simp [collapse,Ne.symm miss.1]⟩

private def fused (r : Fin d → ℕ) (i j k : Fin d) : ℕ :=
  if k = i then r i + r j else if k = j then 0 else r k

private theorem fused_entry (r : Fin d → ℕ) (i j : Fin d) (k : ℕ) :
    rankAt (rankList (fused r i j)) k =
      if k = i.val then r i + r j else if k = j.val then 0 else rankAt (rankList r) k := by
  by_cases hk : k < d
  · have eq (s : Fin d → ℕ) : rankAt (rankList s) k = s ⟨k,hk⟩ := rank_entry s ⟨k,hk⟩
    rw [eq,eq]
    simp [fused,Fin.ext_iff]
  have out (s : Fin d → ℕ) : rankAt (rankList s) k = 0 := by
    rw [rankAt,List.getElem?_eq_none (by rw [Profile.rankList_length]; omega)]
    rfl
  rw [out,out]
  simp [show k ≠ i.val by omega]

private theorem collapse_schedule (r : Fin d → ℕ) (i j : Fin d)
    (adj : j.val = i.val+1) (w : List ℕ) :
    Schedule (rankList r) w ↔
      Schedule (rankList (fused r i j)) (w.map (collapse i.val)) ∧ w.count j.val = r j := by
  have info (hw : Schedule (rankList r) w) (a : Fin d) :
      w.count a.val = r a :=
    (congrFun ((schedule_counts _ _).mp hw) a.val).trans (rank_entry _ _)
  constructor
  · intro hw
    refine ⟨(schedule_counts _ _).mpr ?_,info hw j⟩
    funext k
    rw [counts,collapse_count,← adj,info hw i,info hw j,fused_entry]
    exact congrArg (fun z => if k = i.val then r i + r j else if k = j.val then 0 else z)
      (congrFun ((schedule_counts _ _).mp hw) k)
  rintro ⟨hw,c⟩
  apply (schedule_counts _ _).mpr
  funext k
  have eq := congrFun ((schedule_counts _ _).mp hw) k
  rw [counts,collapse_count,← adj,c,fused_entry] at eq
  by_cases ki : k = i.val
  · subst k
    rw [counts,rank_entry]
    simpa using eq
  by_cases kj : k = j.val
  · subst k
    rw [counts,rank_entry,c]
  simpa only [counts,ki,kj,ite_false] using eq

private theorem sep_mass (hp : PrimeFlags.Prime p) (r : Fin d → ℕ) (i j : Fin d)
    (adj : j.val = i.val+1) :
    scheduleMass p (rankList r) (separated i.val) =
      multinomial p (rankList (fused r i j)) * p ^ (r i * r j) := by
  rw [scheduleMass,← word_normalization hp,Finset.sum_mul]
  refine Finset.sum_bij (fun w _ => w.map (collapse i.val)) ?_ ?_ ?_ ?_
  · intro w hw
    exact mem_schedules.mpr ((collapse_schedule r i j adj w).mp
      (mem_schedules.mp (Finset.mem_filter.mp hw).1)).1
  · intro x hx y hy eq
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    obtain ⟨c,d⟩ := Finset.mem_filter.mp hy
    refine collapse_unique _ b d ?_ eq
    rw [← adj,((collapse_schedule r i j adj x).mp (mem_schedules.mp a)).2,
      ((collapse_schedule r i j adj y).mp (mem_schedules.mp c)).2]
  · intro w hw
    have cnt (k : Fin d) : w.count k.val = fused r i j k :=
      (congrFun ((schedule_counts _ _).mp (mem_schedules.mp hw)) k.val).trans (rank_entry _ _)
    have miss : i.val+1 ∉ w := by
      rw [← adj,← List.count_eq_zero,cnt]
      simp [fused,show j ≠ i by omega]
    obtain ⟨x,hx,c,e⟩ := collapse_onto i.val (r j) miss (by rw [cnt]; simp [fused])
    exact ⟨x,Finset.mem_filter.mpr ⟨mem_schedules.mpr ((collapse_schedule r i j adj x).mpr
      ⟨by rw [e]; exact mem_schedules.mp hw,by rw [adj,c]⟩),hx⟩,e⟩
  intro w hw
  obtain ⟨hw,s⟩ := Finset.mem_filter.mp hw
  have cnt (k : Fin d) : w.count k.val = r k :=
    (congrFun ((schedule_counts _ _).mp (mem_schedules.mp hw)) k.val).trans (rank_entry _ _)
  rw [← pairs_reverse,collapse_pairs _ s,← adj,cnt,cnt,pow_add]

private theorem fuse_mass (hp : PrimeFlags.Prime p) (r : Fin d → ℕ) (i j : Fin d)
    (ne : j ≠ i) :
    multinomial p (rankList r) = multinomial p (rankList (fused r i j)) * gauss p (r i) (r j) := by
  let s := (Finset.univ.erase i).erase j
  have mi : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  have mj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have same (k) (hk : k ∈ s) : fused r i j k = r k := by
    obtain ⟨nj,n⟩ := Finset.mem_erase.mp hk
    simp [fused,nj,(Finset.mem_erase.mp n).1]
  have sum (u : Fin d → ℕ) : (rankList u).sum = ∑ k, u k := by
    clear mi mj same s r ne i j
    induction d with
    | zero => simp [rankList]
    | succ d ih => rw [rankList,List.sum_cons,Fin.sum_univ_succ,ih]
  have e : (rankList (fused r i j)).sum = (rankList r).sum := by
    have eq : ∑ k ∈ s, fused r i j k = ∑ k ∈ s, r k := Finset.sum_congr rfl same
    rw [sum,sum,← Finset.add_sum_erase _ _ mi,← Finset.add_sum_erase _ _ mj,eq]
    conv_rhs => rw [← Finset.add_sum_erase _ _ mi,← Finset.add_sum_erase _ _ mj]
    simp [fused,ne,add_assoc,s]
  have prod (u : Fin d → ℕ) :
      internal p (rankList u) = flags p (u i) * (flags p (u j) * ∏ k ∈ s, flags p (u k)) := by
    rw [← tuple_card hp,tuple_product hp,← Finset.mul_prod_erase _ _ mi,
      ← Finset.mul_prod_erase _ _ mj]
  have e' : internal p (rankList (fused r i j)) =
      gauss p (r i) (r j) * internal p (rankList r) := by
    have eq : ∏ k ∈ s, flags p (fused r i j k) = ∏ k ∈ s, flags p (r k) :=
      Finset.prod_congr rfl (fun k hk => by rw [same k hk])
    rw [prod,prod,eq]
    simp only [fused,ne,ite_true,ite_false,show flags p 0 = 1 from rfl,one_mul]
    rw [← gaussian_normalization hp]
    ring
  have pos : 0 < internal p (rankList r) := Nat.pos_of_mul_pos_right
    ((multinomial_normalization hp _).symm ▸ flags_positive hp (rankList r).sum)
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [multinomial_normalization hp,← e,← multinomial_normalization hp,e']
  ring

/-- This is the single-pair exclusion mass, for arbitrary other grades. -/
theorem separated_probability (hp : PrimeFlags.Prime p) (r : Fin d → ℕ) (i j : Fin d)
    (adj : j.val = i.val+1) :
    scheduleProbability p (rankList r) (separated i.val) =
      (p:ℚ) ^ (r i * r j) / gauss p (r i) (r j) := by
  have pos : 0 < multinomial p (rankList (fused r i j)) := by
    have h := flags_positive hp (rankList (fused r i j)).sum
    rw [← multinomial_normalization hp] at h
    exact Nat.pos_of_mul_pos_left h
  rw [scheduleProbability,sep_mass hp r i j adj,fuse_mass hp r i j (by omega),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  exact mul_div_mul_left _ _ (by exact_mod_cast pos.ne')

theorem separated_bound (hp : PrimeFlags.Prime p) (r : Fin d → ℕ) (i j : Fin d)
    (adj : j.val = i.val+1) (Q : List ℕ → Prop)
    (ex : ∀ w, Schedule (rankList r) w → Q w → ¬ separated i.val w) :
    scheduleProbability p (rankList r) Q ≤ 1 - (p:ℚ) ^ (r i * r j) / gauss p (r i) (r j) := by
  let ns := rankList r
  let S := schedules ns
  let P := separated i.val
  have pos : 0 < (multinomial p ns : ℚ) := by
    have h := flags_positive hp ns.sum
    rw [← multinomial_normalization hp] at h
    exact_mod_cast Nat.pos_of_mul_pos_left h
  have le : scheduleMass p ns Q + scheduleMass p ns P ≤ multinomial p ns := by
    have sub : S.filter Q ⊆ S.filter (fun w => ¬ P w) := by
      intro w hw
      obtain ⟨mem,ok⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨mem,ex w (mem_schedules.mp mem) ok⟩
    rw [scheduleMass,scheduleMass,← word_normalization hp,add_comm]
    simp only [← pairs_reverse]
    exact (Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset sub : (∑ w ∈ S.filter Q, p ^ pairs w) ≤
        ∑ w ∈ S with ¬ P w, p ^ pairs w) _).trans_eq
      (Finset.sum_filter_add_sum_filter_not S P _)
  rw [← separated_probability hp r i j adj,le_sub_iff_add_le,scheduleProbability,
    scheduleProbability,← add_div,div_le_iff₀ pos,one_mul]
  exact_mod_cast le

end Persistence.Packing
