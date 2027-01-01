import Persistence.HistoryTransport

/-! CCXXIX §5. A sum over all tuples of internal chains and all passing
words. Each term counts a disjoint fiber of actual ambient histories. -/
noncomputable section
namespace Persistence.Packing

open LatticeFiltration PrimeFlags
open scoped Classical

variable {p d : ℕ} {r : Fin d → ℕ} {ns w : List ℕ}

/-- Enumerate insertion words with the prescribed content. -/
def schedules (ns : List ℕ) : Finset (List ℕ) :=
  (Finset.univ.image (fun f : Fin ns.sum → Fin ns.length =>
    List.ofFn (fun i => (f i).val))).filter (Schedule ns)

@[simp] theorem mem_schedules : w ∈ schedules ns ↔ Schedule ns w := by
  rw [schedules,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro hw
  have eq := schedule_length hw
  refine Finset.mem_image.mpr ⟨fun i =>
    ⟨w.get (Fin.cast eq.symm i),scheduled_bound hw (w.get_mem _)⟩,Finset.mem_univ _,?_⟩
  exact (List.ofFn_congr eq w.get).symm.trans (List.ofFn_get w)

private theorem finite_chains (hp : PrimeFlags.Prime p) (n : ℕ) :
    Finite (Chains p (Fin n)) := by
  obtain ⟨xs,_,all,_⟩ := (all_fin hp n).card
  exact (Set.finite_coe_iff (s := {x | Valid p (Fin n) x})).mpr
    (xs.finite_toSet.subset fun x h => (all x).mpr h)

/-- The entire product of the internal chain spaces, with no membership
or compatibility restriction between different factors. -/
def tuples (hp : PrimeFlags.Prime p) (r : Fin d → ℕ) : Finset (ChainTuple p r) :=
  letI : ∀ i, Finite (Chains p (Fin (r i))) := fun i => finite_chains hp (r i)
  letI := Fintype.ofFinite (ChainTuple p r)
  Finset.univ

@[simp] theorem mem_tuples (hp : PrimeFlags.Prime p) (L : ChainTuple p r) :
    L ∈ tuples hp r := by
  simp [tuples]

/-- Count increasing pairs from left to right, in deletion order. -/
def increasingPairs : List ℕ → ℕ
  | [] => 0
  | k :: w => w.countP (fun j => k < j) + increasingPairs w

theorem pairs_reverse (w : List ℕ) : pairs w = increasingPairs w.reverse := by
  have snoc (v : List ℕ) (k : ℕ) :
      increasingPairs (v ++ [k]) = v.countP (fun j => j < k) + increasingPairs v := by
    induction v with
    | nil => simp [increasingPairs]
    | cons j v ih =>
      rw [List.cons_append,increasingPairs,increasingPairs,ih,List.countP_append,
        List.countP_singleton,List.countP_cons]
      omega
  induction w with
  | nil => rfl
  | cons k w ih => rw [pairs,List.reverse_cons,snoc,List.countP_reverse,ih]

private theorem disjoint_sum {A B : Type} (s : Finset A) (Q : A → B → Prop) (n : A → ℕ)
    (card : ∀ a ∈ s, Count (Q a) (n a))
    (unique : ∀ a ∈ s, ∀ b ∈ s, ∀ x, Q a x → Q b x → a = b) :
    Count (fun x => ∃ a ∈ s, Q a x) (∑ a ∈ s, n a) := by
  induction s using Finset.induction_on with
  | empty => simpa using Count.empty B
  | @insert a s ne ih =>
    rw [Finset.sum_insert ne]
    have sub : s ⊆ insert a s := Finset.subset_insert _ _
    have rest := ih (fun b hb => card _ (sub hb))
      (fun b hb c hc => unique _ (sub hb) _ (sub hc))
    have top := Finset.mem_insert_self a s
    apply ((card a top).disjoint rest ?_).congr
    · intro x
      simp only [Finset.exists_mem_insert]
    · rintro x ha ⟨b,hb,hx⟩
      exact ne ((unique a top b (sub hb) x ha hx).symm ▸ hb)

/-- Normalization by counting the exhaustive, disjoint word fibers. -/
theorem word_normalization (hp : PrimeFlags.Prime p) (ns : List ℕ) :
    (∑ w ∈ schedules ns, p ^ pairs w) = multinomial p ns := by
  let s := unrestricted hp ns
  have u := disjoint_sum (schedules ns) (fun w => joint w s) (fun w => internal p ns * p ^ pairs w)
    (fun _ hw => word_count hp (mem_schedules.mp hw))
    (fun _ hu _ hv zs => word_unique hp s zs (mem_schedules.mp hu) (mem_schedules.mp hv))
  have eq := u.unique ((all_blocks hp ns).card.congr (by
    intro zs
    rw [← unrestricted_valid hp,word_coverage hp]
    simp only [s,mem_schedules]))
  rw [← Finset.mul_sum,← multinomial_normalization hp] at eq
  have pos : 0 < internal p ns := by
    clear s u eq
    induction ns with
    | nil => exact Nat.zero_lt_one
    | cons n ns ih => exact Nat.mul_pos (flags_positive hp n) ih
  exact Nat.eq_of_mul_eq_mul_left pos eq

/-- Here `w` is the insertion order of `AmbientEvent`. By `pairs_reverse`
the exponent is the number of increasing pairs in the deletion word. -/
def wordTotal (hp : PrimeFlags.Prime p) (P : List ℕ → ChainTuple p r → Prop) : ℕ :=
  ∑ L ∈ tuples hp r, ∑ w ∈ schedules (rankList r) with P w L, p ^ pairs w

/-- The asserted weight is proved by counting, with no hypothesis on
which words and internal histories pass the test. -/
theorem count_words (hp : PrimeFlags.Prime p) (P : List ℕ → ChainTuple p r → Prop) :
    Count (AmbientEvent hp P) (wordTotal hp P) := by
  let ws (L : ChainTuple p r) := (schedules (rankList r)).filter (fun w => P w L)
  let Q (L : ChainTuple p r) := fun zs => ∃ w ∈ ws L, joint w (point hp L) zs
  have hw {L : ChainTuple p r} {w} (h : w ∈ ws L) : Schedule (rankList r) w :=
    mem_schedules.mp (Finset.mem_filter.mp h).1
  have one (L : ChainTuple p r) : Count (Q L) (∑ w ∈ ws L, p ^ pairs w) := by
    refine disjoint_sum _ (fun w => joint w (point hp L)) _ ?_ ?_
    · intro w e
      simpa only [point_count,Nat.one_mul] using (joint_law hp (point hp L) (hw e)).card
    · intro u e v f zs
      exact word_unique hp _ zs (hw e) (hw f)
  have total := disjoint_sum (tuples hp r) Q (fun L => ∑ w ∈ ws L, p ^ pairs w)
    (fun L _ => one L) (by
      rintro L _ L' _ zs ⟨u,e,a⟩ ⟨v,f,b⟩
      exact (point_unique hp (hw e) (hw f) a b).1)
  apply total.congr
  intro zs
  constructor
  · rintro ⟨L,_,w,e,h⟩
    exact ⟨w,hw e,L,(Finset.mem_filter.mp e).2,h⟩
  · rintro ⟨w,e,L,pass,h⟩
    exact ⟨L,mem_tuples hp _,w,Finset.mem_filter.mpr ⟨mem_schedules.mpr e,pass⟩,h⟩

theorem tuple_card (hp : PrimeFlags.Prime p) (r : Fin d → ℕ) :
    (tuples hp r).card = internal p (rankList r) := by
  have h := count_words hp (r:=r) (fun _ _ => True)
  have eq := h.unique ((all_blocks hp (rankList r)).card.congr (by
    intro zs
    rw [point_coverage hp]
    simp only [AmbientEvent,TupleEvent,true_and]))
  simp only [wordTotal,Finset.filter_true,word_normalization hp,Finset.sum_const,
    smul_eq_mul] at eq
  have pos : 0 < multinomial p (rankList r) := Nat.pos_of_ne_zero (fun e => by
    have := multinomial_normalization hp (rankList r)
    rw [e,Nat.mul_zero] at this
    exact (flags_positive hp _).ne this)
  exact Nat.eq_of_mul_eq_mul_right pos (eq.trans (multinomial_normalization hp _).symm)

/-- The probability in the uniform ambient history experiment is the
average over the complete product of internal chains, with conditional
weight `p ^ increasingPairs w.reverse / G` per passing word. -/
theorem word_probability (hp : PrimeFlags.Prime p) (P : List ℕ → ChainTuple p r → Prop)
    {n : ℕ} (h : Count (AmbientEvent hp P) n) :
    (n : ℚ) / flags p (rankList r).sum =
      (∑ L ∈ tuples hp r, ∑ w ∈ schedules (rankList r) with P w L,
        (p : ℚ) ^ increasingPairs w.reverse / multinomial p (rankList r)) /
          (tuples hp r).card := by
  rw [h.unique (count_words hp P),← multinomial_normalization hp,tuple_card hp]
  simp only [wordTotal,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,pairs_reverse,← Finset.sum_div]
  rw [← div_mul_eq_div_div,mul_comm]

theorem tuple_product (hp : PrimeFlags.Prime p) (r : Fin d → ℕ) :
    (tuples hp r).card = ∏ i, flags p (r i) := by
  rw [tuple_card]
  induction d with
  | zero => simp [rankList,internal]
  | succ d ih =>
    rw [rankList,internal,Fin.prod_univ_succ,ih]

/-- Every single point of the joint experiment has probability equal to
the uniform internal factor times the independently weighted word factor. -/
theorem point_probability (hp : PrimeFlags.Prime p) (L : ChainTuple p r)
    (hw : Schedule (rankList r) w) {n : ℕ} (h : Count (joint w (point hp L)) n) :
    (n : ℚ) / flags p (rankList r).sum =
      (1 / (∏ i, flags p (r i) : ℕ) : ℚ) *
      ((p : ℚ) ^ increasingPairs w.reverse / multinomial p (rankList r)) := by
  rw [h.unique (joint_law hp (point hp L) hw).card,point_count,one_mul,pairs_reverse,
    ← multinomial_normalization hp,← tuple_product hp r,tuple_card hp]
  simp only [Nat.cast_mul,Nat.cast_pow,div_mul_div_comm,one_mul]

end Persistence.Packing
