import LatticeFiltration.Sieve.Loads

/-! Block assignments. Each request is represented by its row label, so
    repetitions in a request list are separate slots. In the application
    the block has distinct integers and all requested primes are below it.
    Hall's marriage theorem itself is a separate, classical input. -/
namespace Sieve.Prune
open Classical

noncomputable def capacity (block rows : List Nat) :=
  (block.filter (fun n => decide (Covers rows n))).length

theorem capacity_mono {T U : List Nat} (sub : T ⊆ U) (block : List Nat) :
    capacity block T ≤ capacity block U := by
  unfold capacity
  induction block with
  | nil => simp
  | cons n rest ih =>
    have imp : Covers T n → Covers U n := by
      rintro ⟨p,h,b⟩
      exact ⟨p,sub h,b⟩
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> simp_all <;> omega

/-- It suffices to test all requests in any set of rows together.
    On the right each row is counted with its full multiplicity in slots. -/
theorem hall_rows (block slots : List Nat) :
    (∀ X : List Nat, X.Sublist slots → X.length ≤ capacity block X) ↔
    (∀ T : List Nat, T ⊆ slots →
      (slots.filter (fun p => decide (p ∈ T))).length ≤ capacity block T) := by
  constructor
  · intro h T _
    apply Nat.le_trans (h _ List.filter_sublist)
    apply capacity_mono
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  intro h X sub
  have eq : X.filter (fun p => decide (p ∈ X)) = X :=
    List.filter_eq_self.mpr fun _ hp => decide_eq_true hp
  have le := (sub.filter (fun p => decide (p ∈ X))).length_le
  rw [eq] at le
  exact Nat.le_trans le (h X sub.subset)

/-- With denominator P, the expected block count is expected/P.
    A discrepancy of at most P is absorbed by the factor k/(k+1). -/
theorem block_slack {requested observed expected P k : Nat} (pos : 0 < P)
    (quota : (k+1) * (requested*P) ≤ k*expected)
    (err : expected ≤ observed*P + P*P)
    (length : (k+1) * (P*P) ≤ expected) :
    requested ≤ observed := by
  have t := Nat.mul_le_mul_left (k+1) err
  rw [Nat.mul_add, Nat.succ_mul k expected] at t
  have e : (k+1) * (requested*P) ≤ (k+1) * (observed*P) := by omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left e (by omega)) pos

end Sieve.Prune
