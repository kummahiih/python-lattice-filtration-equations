import Persistence.FiniteIncidence

/-! Tracking section and quotient coordinates of a single ambient chain at
every deletion time, including the bottom lattice. -/
namespace Persistence.FiniteIncidence

open LatticeFiltration PrimeFlags FlagRepresentatives

variable {p d : Nat} {I J : Type}

/-- Project away all preceding blocks, then take the section in the selected
block. The output uses ordinary `Fin` coordinates in that block. -/
def onGrade : {d : Nat} → (r : Fin d → Nat) → Intermediate p (Blocks (rankList r)) →
    (i : Fin d) → Intermediate p (Fin (r i))
  | 0,_,_,i => Fin.elim0 i
  | d+1,r,S,i => Fin.cases (reorder (toCoord (r 0)).reverse (first S))
      (fun k => onGrade (fun j : Fin d => r j.succ) (second S) k) i

private def atDrop (t : Nat) (W : Intermediate p I) (zs : History p I) :=
  zs.reverse[t]?.getD W

/-- PrimeFlags lists start at the first superlattice of the bottom and
end at the whole lattice. Deletions traverse them backwards. -/
def ambientState (t : Nat) (zs : History p I) := atDrop t (bottom p I) zs

theorem mem_ambientState (zs : History p I) (S : Intermediate p I) :
    (∃ t ≤ zs.length, ambientState t zs = S) ↔ S = bottom p I ∨ S ∈ zs := by
  unfold ambientState atDrop
  constructor
  · rintro ⟨t,_,rfl⟩
    by_cases h : t < zs.reverse.length
    · rw [List.getElem?_eq_getElem h]
      exact Or.inr (List.mem_reverse.mp (List.getElem_mem h))
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
      exact Or.inl rfl
  · rintro (rfl | mem)
    · exact ⟨zs.length,Nat.le_refl _,by rw [List.getElem?_eq_none (by simp)]; rfl⟩
    obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr mem)
    refine ⟨t,by simpa using Nat.le_of_lt ht,?_⟩
    rw [List.getElem?_eq_getElem ht,eq]
    rfl

private theorem atDrop_end {t : Nat} {zs : History p I} (W : Intermediate p I)
    (h : zs.length ≤ t) : atDrop t W zs = W := by
  rw [atDrop,List.getElem?_eq_none (by simpa using h)]
  rfl

private theorem atDrop_cons {t : Nat} {zs : History p I} (W Z : Intermediate p I)
    (h : t ≤ zs.length) : atDrop t W (Z :: zs) = atDrop t Z zs := by
  unfold atDrop
  rw [List.reverse_cons]
  by_cases lt : t < zs.reverse.length
  · rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    rfl
  · have eq : t = zs.reverse.length := by rw [List.length_reverse] at *; omega
    rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_eq_none (Nat.le_refl _)]
    rfl

private theorem followsSize {W : Mixed p I J} {xs ys w zs}
    (sh : Shuffle xs.length ys.length w) (h : Follows W xs ys w zs) :
    zs.length = w.length := by
  rw [follows_length h,← sh.1,← sh.2]
  clear h sh
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp <;> omega

/-- For a two-block shuffle the local deletion counts in *one and the
same prefix* recover both induced subgroups. -/
private theorem followsDrops {W : Mixed p I J} {xs : History p I} {ys : History p J} {w zs}
    (sh : Shuffle xs.length ys.length w) (h : Follows W xs ys w zs) (t : Nat) :
    first (atDrop t W zs) = atDrop ((w.reverse.take t).count true) (first W) xs ∧
    second (atDrop t W zs) = atDrop ((w.reverse.take t).count false) (second W) ys := by
  induction zs generalizing W xs ys w with
  | nil =>
    cases w <;> cases xs <;> cases ys <;> simp [Follows,atDrop] at *
  | cons Z zs ih =>
    by_cases stop : w.length ≤ t
    · rw [atDrop_end W (by rw [followsSize sh h]; exact stop),
        List.take_of_length_le (by simpa using stop),
        List.count_reverse,List.count_reverse,sh.1,sh.2,
        atDrop_end _ (Nat.le_refl _),atDrop_end _ (Nat.le_refl _)]
      exact ⟨rfl,rfl⟩
    cases w with
    | nil => simp at stop
    | cons c w =>
      have le : t ≤ w.length := by simp at stop; omega
      have lz : t ≤ zs.length := by
        have := followsSize sh h
        simp at this
        omega
      have prefixLe (x : Bool) : (w.reverse.take t).count x ≤ w.count x := by
        simpa using (List.take_sublist t w.reverse).count_le x
      rw [atDrop_cons W Z lz,List.reverse_cons,
        List.take_append_of_le_length (by simpa using le)]
      cases c
      · cases ys with
        | nil => cases xs <;> simp [Follows] at h
        | cons B ys =>
          rw [Follows] at h
          have sh' : Shuffle xs.length ys.length w := by simpa [Shuffle] using sh
          rw [atDrop_cons (second W) B (by rw [← sh'.2]; exact prefixLe _)]
          simpa only [h.1.2.1,h.1.2.2] using ih sh' h.2
      · cases xs with
        | nil => cases ys <;> simp [Follows] at h
        | cons A xs =>
          rw [Follows] at h
          have sh' : Shuffle xs.length ys.length w := by simpa [Shuffle] using sh
          rw [atDrop_cons (first W) A (by rw [← sh'.1]; exact prefixLe _)]
          simpa only [h.1.2.1,h.1.2.2] using ih sh' h.2

theorem ambientState_eq_state {n : Nat} (t : Nat) (xs : History p (Fin n)) :
    ambientState t xs = state t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [state,ambientState,atDrop,List.reverse_cons,List.getElem?_append,List.length_reverse]
    by_cases h : xs.length = t
    · simp [h]
    rw [ite_eq_right h]
    by_cases lt : t < xs.length
    · rw [ite_eq_left lt]
      exact ih
    rw [ite_eq_right lt,List.getElem?_singleton,ite_eq_right (by omega),← ih,ambientState,
      atDrop_end _ (by omega)]
    rfl

private theorem reordered_state {n : Nat} (t : Nat) (xs : Chain p n) :
    reorder (toCoord n).reverse
      (ambientState t (renumber (toCoord n) xs).val) = state t xs.val := by
  rw [← ambientState_eq_state]
  unfold ambientState atDrop
  change reorder (toCoord n).reverse
    (((xs.val.map (reorder (toCoord n))).reverse[t]?).getD _) = _
  rw [← List.map_reverse,List.getElem?_map,← reorder_bottom (toCoord n),
    Option.getD_map,undo]

private theorem rest_reverse (w : List Nat) : rest w.reverse = (rest w).reverse := by
  have ap (v u : List Nat) : rest (v ++ u) = rest v ++ rest u := by
    induction v with
    | nil => rfl
    | cons x v ih => cases x <;> simp [rest,ih]
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> rw [List.reverse_cons,ap,ih] <;> simp [rest]

private theorem rest_take (w : List Nat) (t : Nat) :
    (rest w).take ((bits (w.take t)).count false) = rest (w.take t) := by
  induction w generalizing t with
  | nil => simp [rest]
  | cons x w ih =>
    cases t with
    | zero => simp [rest,bits]
    | succ t =>
      cases x <;> simp [rest,bits,-List.map_take] <;> exact ih t

private theorem prefix_counts (w : List Nat) (t : Nat) :
    ((bits w).reverse.take t).count true = (w.reverse.take t).count 0 ∧
    ∀ k, ((rest w).reverse.take (((bits w).reverse.take t).count false)).count k =
      (w.reverse.take t).count (k+1) := by
  have bit : (bits w).reverse.take t = bits (w.reverse.take t) := by
    rw [bits,← List.map_reverse,← List.map_take]
    rfl
  rw [bit,← rest_reverse,rest_take]
  generalize w.reverse.take t = v
  induction v with
  | nil => simp [bits,rest]
  | cons x v ih =>
    cases x <;> simp [bits,rest,List.count_cons] at *
    · exact ih
    · exact ⟨ih.1,fun k => by rw [ih.2]⟩

variable {r : Fin d → Nat} {w : List Nat} {L : ChainTuple p r}
    {zs : History p (Blocks (rankList r))}

theorem joint_length (hp : PrimeFlags.Prime p) (hw : Schedule (rankList r) w)
    (h : joint w (point hp L) zs) : zs.length = w.length :=
  ((joint_law hp _ hw).size _ h).trans (schedule_length hw).symm

/-- Each grade is the actual section of the projected ambient subgroup at
the internal chain index determined by the common deletion prefix. -/
theorem joint_state (hp : PrimeFlags.Prime p) (hw : Schedule (rankList r) w)
    (h : joint w (point hp L) zs) (t : Nat) (i : Fin d) :
    onGrade r (ambientState t zs) i = state ((w.reverse.take t).count i.val) (L i).val := by
  induction d generalizing w t with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [rankList,Schedule] at hw
    change Join (· = (renumber (toCoord (r 0)) (L 0)).val)
      (joint (rest w) (point hp (r:=fun j : Fin d => r j.succ) (fun j => L j.succ)))
      (· = bits w) zs at h
    obtain ⟨_,ys,_,rfl,hy,sh,rfl,f⟩ := h
    have e := followsDrops sh f t
    rw [first_bottom,second_bottom,(prefix_counts w t).1] at e
    cases i using Fin.cases with
    | zero =>
      change reorder (toCoord (r 0)).reverse (first (atDrop t _ _)) = _
      refine (congrArg (reorder (toCoord (r 0)).reverse) e.1).trans ?_
      exact reordered_state _ _
    | succ i =>
      change onGrade (fun j : Fin d => r j.succ) (second (atDrop t _ _)) i = _
      refine (congrArg (fun S => onGrade (fun j : Fin d => r j.succ) S i) e.2).trans ?_
      have ht := ih hw.2 hy (((bits w).reverse.take t).count false) i
      rw [(prefix_counts w t).2] at ht
      exact ht

theorem onGrade_zero (r : Fin (d+1) → Nat) (S : Intermediate p (Blocks (rankList r))) :
    onGrade r S 0 = reorder (toCoord (r 0)).reverse
      (first (J:=Blocks (rankList (fun j : Fin d => r j.succ))) S) := rfl

theorem onGrade_succ (r : Fin (d+1) → Nat) (S : Intermediate p (Blocks (rankList r)))
    (i : Fin d) : onGrade r S i.succ =
      onGrade (fun j : Fin d => r j.succ) (second (I:=PrimeFlags.Coord (r 0)) S) i := rfl

open Module

/-- In a chosen integral basis, lifting the observed residual group is
equivalent to membership in the projected section of the ambient subgroup. -/
theorem joint_preimage [Fact p.Prime] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Submodule ℤ E} [DiscreteTopology M]
    (hw : Schedule (rankList r) w) (h : joint w (point (prime p) L) zs)
    (t : Nat) (i : Fin d) (b : Basis (Fin (r i)) ℤ M) (x : M) :
    (x : E) ∈ preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun
      (history (prime p) L i) ((w.reverse.take t).count i.val)) ↔
      (onGrade r (ambientState t zs) i).mem (b.equivFun x) := by
  rw [joint_state (prime p) hw h]
  exact observed_preimage _ _ _ _

end Persistence.FiniteIncidence
