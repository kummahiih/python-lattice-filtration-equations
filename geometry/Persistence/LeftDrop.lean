import Persistence.PairTest
import Persistence.Endpoints

/-! CCXXX §§4 and 7. A rank-one left grade has a unique deletion.
On each actual right flag, its first slope can only rise thereafter. -/
noncomputable section
namespace Persistence.Pair
open Module Submodule FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Schedule)
variable {k p h : ℕ} {w : List ℕ}

/-- Deletion order of a two-grade word with h steps on the right first. -/
def deletion (k h : ℕ) : List ℕ :=
  List.replicate h 1 ++ 0 :: List.replicate (k-h) 1

theorem form (hw : Schedule [1,k] w) : ∃ h ≤ k, w.reverse = deletion k h := by
  have count : w.reverse.count 0 = 1 := by
    rw [List.count_reverse]
    exact congrFun ((PrimeFlags.schedule_counts _ _).mp hw) 0
  have len : w.reverse.length = 1 + k := by
    rw [List.length_reverse,PrimeFlags.schedule_length hw]; simp
  obtain ⟨l,r,eq⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < w.reverse.count 0))
  rw [eq,List.count_append,List.count_cons_self] at count
  rw [eq,List.length_append,List.length_cons] at len
  have ones (j : ℕ) (hj : j ∈ l ∨ j ∈ r) : j = 1 := by
    have mem : j ∈ w := by
      rw [← List.mem_reverse,eq,List.mem_append,List.mem_cons]
      tauto
    have bound : j < 2 := PrimeFlags.scheduled_bound hw mem
    by_contra ne
    have zero : j = 0 := by omega
    subst j
    rcases hj with hj|hj <;> have := List.count_pos_iff.mpr hj <;> omega
  refine ⟨l.length,by omega,?_⟩
  rw [eq,deletion,← List.eq_replicate_of_mem (l:=l) (fun j hj => ones j (.inl hj)),
    show k - l.length = r.length by omega,
    ← List.eq_replicate_of_mem (l:=r) (fun j hj => ones j (.inr hj))]

theorem left_time (k h : ℕ) :
    (deletion k h).take (h+1) = List.replicate h 1 ++ [0] := by
  unfold deletion
  rw [show h+1 = (List.replicate h (1:ℕ)).length + 1 by simp, List.take_length_add_append]
  rfl

theorem first_left (k h : ℕ) :
    deletion k h = 1 :: 0 :: List.replicate (k-1) 1 ↔ h = 1 := by
  constructor
  · intro eq
    cases h with
    | zero => simp [deletion] at eq
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => simp [deletion,List.replicate_succ] at eq
  rintro rfl
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Submodule ℤ E} [DiscreteTopology S] [IsZLattice ℝ S] [Fact p.Prime]

def right (b : Basis (Fin k) ℤ S) (L : Chain p k) (t : ℕ) :=
  preimageGrade (residualSpace (b.baseChange (ZMod p)).equivFun (observe (prime p) L) t)

theorem right_mono (b : Basis (Fin k) ℤ S) (L : Chain p k)
    (rank : (⊥ : Submodule ℝ E) < ⊤) {a c : ℕ} (ac : a ≤ c) :
    outgoing (right b L a) ⊥ ≤ outgoing (right b L c) ⊥ := by
  have lo : Between S (right b L a) p := preimage_between Fact.out _
  have hi : Between S (right b L c) p := preimage_between Fact.out _
  have d : Between (right b L a) (right b L c) p := by
    refine ⟨hi.pos,fun x hx => hi.lower x (lo.upper hx),?_⟩
    unfold right
    obtain ⟨A,eq⟩ := AdaptiveFlags.toFlag_onto (observe (prime p) L)
    rw [← eq]
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,fun j hj => hv j (Nat.lt_of_lt_of_le hj ac),rfl⟩
  have := discrete_sub lo.upper
  have := lo.lattice
  have e := (endpoints d full_bot full_top rank).2.1
  simp only [firstSlope,le_top,and_true] at e
  exact e

theorem at_left (b : Basis (Fin k) ℤ S) (gap : ℝ)
    (rank : (⊥ : Submodule ℝ E) < ⊤) (L : ChainTuple p ![1,k])
    (eq : w.reverse = deletion k h) :
    passes b gap p w L ↔ Real.logb 2 p - gap < outgoing (right b (L 1) h) ⊥ := by
  have time := left_time k h
  have one : (w.reverse.take (h+1)).count 1 = h := by simp [eq,time,List.count_append]
  constructor
  · intro ok
    have len : h+1 ≤ w.length := by
      rw [← List.length_reverse,eq,deletion,List.length_append,List.length_cons,
        List.length_replicate]; omega
    have pass := ok (h+1) len (by simp [eq,time,List.count_append,List.count_replicate])
    rw [one] at pass
    exact pass
  intro good t _ left
  have lt : h < t := by
    by_contra! le
    rw [eq,deletion,List.take_append_of_le_length (by simpa using le)] at left
    simp [List.take_replicate,List.count_replicate] at left
  exact good.trans_le (right_mono b (L 1) rank (one ▸
    (List.take_sublist_take_left (l := w.reverse) (show h+1 ≤ t from lt)).count_le 1))

end Persistence.Pair
