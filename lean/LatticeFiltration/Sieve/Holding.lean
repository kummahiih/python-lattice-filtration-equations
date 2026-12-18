import LatticeFiltration.Sieve.Prune

/-! Restore the hub. Put the weight of removed edge ends into the
    corresponding diagonal positions. Row and column total identities
    are detailed balance and stationarity with denominators cleared. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite
open Classical

noncomputable def off (x y : Nat) : Nat :=
  if x = 1 ∨ y = 1 ∨ Keep x y then adj x y else 0

noncomputable def count (N x : Nat) := S N (off x)

noncomputable def held (N : Nat) (m : Nat → Nat) (x y : Nat) :=
  off x y + (m x - count N x) * mark y x

theorem off_symm (x y : Nat) : off x y = off y x := by
  have a : adj x y = adj y x := by unfold adj; grind
  have b : Keep x y ↔ Keep y x := keep_symm
  unfold off
  grind

theorem held_symm (N : Nat) (m : Nat → Nat) (x y : Nat) :
    held N m x y = held N m y x := by
  by_cases h : x = y
  · rw [h]
  rw [held,held,off_symm x y,mark,mark,ite_eq_right h,ite_eq_right (Ne.symm h)]
  simp

def Fits (N : Nat) (m : Nat → Nat) := ∀ x, 0 < x → x ≤ N → count N x ≤ m x

theorem balanced {N x : Nat} {m : Nat → Nat} (fits : Fits N m)
    (hx : 0 < x) (bx : x ≤ N) :
    S N (held N m x) = m x ∧ S N (fun y => held N m y x) = m x := by
  have b := fits x hx bx
  have t : S N (held N m x) = m x := by
    unfold held
    rw [split,scale,sumMark,ite_eq_left ⟨hx,bx⟩,Nat.mul_one]
    unfold count at *
    omega
  exact ⟨t,(S_congr (fun y _ _ => held_symm N m y x)).trans t⟩

theorem original (N : Nat) : Fits N (D N) := by
  intro x _ _
  apply mono
  intro y _ _
  unfold off
  split <;> omega

theorem retained {N x : Nat} (hx : 0 < x) (bx : x ≤ N) :
    S N (held N (D N) x) = deg N x :=
  (balanced (original N) hx bx).1.trans (rowD hx bx)

/-- Every event has the very same coincidence numerator for any k. -/
theorem snapshots (N k : Nat) (I : Nat → Bool) :
    event N (fun x => (S N (held N (D N) x))^k) I =
    event N (fun x => (D N x)^k) I := by
  apply S_congr
  intro x hx bx
  simp only [(balanced (original N) hx bx).1]

/-- Every rank increment on every principal filter is unchanged. -/
theorem same_rank_step (N a s : Nat) :
    S N (fun i => mark s (S N (held N (D N) i)) * hit a i) =
      rankStep N a s := by
  apply S_congr
  intro x hx bx
  rw [(balanced (original N) hx bx).1]
  rfl

theorem composite_row {N x : Nat} (hx : 1 < x) (_bx : x ≤ N) (hc : ¬ Prime x) :
    ∀ y, 0 < y → y ≤ N → off x y = mark y 1 + mark y (root x) := by
  have info := strike_info (unique_strike hx hc).1
  have pp := info.1.1
  intro y _ _
  by_cases h : y = 1
  · subst y
    simp [off,adj,mark,show x ≠ 1 by omega,show 1 ≠ root x by omega]
  by_cases z : y = root x
  · subst y
    have k : Keep x (root x) := Or.inr (unique_strike hx hc).1
    simp [off,k,subset k,mark,show root x ≠ 1 by omega]
  have no : ¬ Keep x y := by
    rintro (t|t)
    · exact hc (strike_info t).1
    · exact z t.2.1.symm
  simp [off,no,h,z,mark,show x ≠ 1 by omega]

theorem composite_two {N x : Nat} (hx : 1 < x) (bx : x ≤ N) (hc : ¬ Prime x) :
    count N x = 2 := by
  have info := strike_info (unique_strike hx hc).1
  have pp := info.1.1
  have lb := info.2.2.2.2
  have e : count N x = S N (fun y => mark y 1 + mark y (root x)) :=
    S_congr (composite_row hx bx hc)
  rw [e,split,sumMark,sumMark,ite_eq_left (by omega),ite_eq_left (by omega)]

/-- A second possible target uses only the stripped scores. -/
theorem floor_fits (N : Nat) : Fits N (fun x => 2 * (N/x)) := by
  intro x hx bx
  have h := original N x hx bx
  rw [rowD hx bx] at h
  change count N x ≤ 2 * (N/x)
  by_cases n : x = 1
  · rw [n,hub N (by omega)] at h
    rw [n,Nat.div_one]
    omega
  by_cases p : Prime x
  · rw [prime_degree p bx] at h
    omega
  rw [composite_two (by omega) bx p]
  have u := (Nat.le_div_iff_mul_le hx).mpr (show 1*x ≤ N by omega)
  omega

/-- Only the hub, the diagonal, and selected edges have support. -/
theorem support {N x y : Nat} {m : Nat → Nat} (hx : 1 < x) (hy : 1 < y)
    (ne : x ≠ y) : held N m x y = 1 ↔ Keep x y := by
  have h : x ≠ 1 := by omega
  have k : y ≠ 1 := by omega
  by_cases t : Keep x y
  · simp [held,off,t,subset t,mark,Ne.symm ne]
  simp [held,off,h,k,t,mark,Ne.symm ne]

end Sieve.Prune
