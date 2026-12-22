import LatticeFiltration.TiedRoots.Harmonic

/-! Complete fibers. All finite identities use the kernel's own evaluator. -/

namespace LatticeFiltration.TiedRoots

private theorem tabulate (n a b m u : Nat) (xs : List Nat)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (red : Nat.Coprime a b)
    (hp : fac m * (W n a b + T b) < 2 * W n a b * A (fac m) m)
    (lim : bound (W n a b) (T b) (fac m) m ≤ u)
    (tab : ((List.range (u+1)).filter fun i => decide (Hit i n a b)) = xs)
    (N : Nat) : Hit N n a b ↔ N ∈ xs := by
  rw [← tab, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun x => ⟨Nat.lt_succ_of_le (Nat.le_trans
    (harmonic_cutoff hn ha hb red x _ _ hp) lim), x⟩, And.right⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem fiber_23 (N : Nat) : Hit N 3 1 23 ↔ N ∈ [12] := by
  apply tabulate 3 1 23 3 15 <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem fiber_46 (N : Nat) : Hit N 5 1 46 ↔ N ∈ [12,20] := by
  apply tabulate 5 1 46 4 22 <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem fiber_36 (N : Nat) : Hit N 3 1 36 ↔ N ∈ [38,42] := by
  apply tabulate 3 1 36 6 47 <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem fiber_72 (N : Nat) : Hit N 5 1 72 ↔ N ∈ [64,80] := by
  apply tabulate 5 1 72 9 88 <;> decide +kernel

private theorem same {N M : Nat} (hN : 0 < N) (hM : 0 < M) (h : E M = E N) : N = M := by
  have lt : N < M → E N < E M := E_strict hN
  have gt : M < N → E M < E N := E_strict hM
  omega

private theorem too_low {N M : Nat} (hN : 0 < N) (le : N ≤ M) : E N ≤ E M := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (E_strict hN lt)

private theorem skipped {N M : Nat} (hN : 0 < N) (hM : 0 < M)
    (lo : E M < E N) (hi : E N < E (M+1)) : False := by
  by_cases le : N ≤ M
  · exact Nat.not_lt_of_le (too_low hN le) lo
  · exact Nat.not_lt_of_le (too_low (by omega : 0 < M+1) (by omega : M+1 ≤ N)) hi

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- At m=73 the divisor estimate gives N ≤ 5441. Only eleven blocks remain.
Blocks 3, 4 and 5 stop too soon. Blocks 7 and 8 skip the desired value. -/
theorem fiber_7342 (N : Nat) :
    Hit N 237 1 7342 ↔ N ∈ [650,1178,3067,4381,4809,5233] := by
  constructor
  · intro x
    have boundN := harmonic_cutoff (by decide : 0 < 237) (by decide) (by decide)
      (by decide) x (fac 73) 73 (by decide +kernel)
    have lim : N ≤ 5441 := Nat.le_trans boundN (by decide +kernel)
    obtain ⟨t, ht, ⟨r, hr, hN⟩, hy⟩ := (inversion (by decide : 0 < 237)
      (by decide) (by decide) (by decide)).mp x
    change N = 474 * t + r at hN
    change E N = 3671 * t at hy
    have pos : 0 < N := by omega
    have cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
        t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := same (M:=650) pos (by decide) (by rw [hy]; decide +kernel)
      omega
    · have h := same (M:=1178) pos (by decide) (by rw [hy]; decide +kernel)
      omega
    · have h := too_low pos (by omega : N ≤ 1658)
      rw [hy] at h
      exact False.elim ((by decide +kernel : ¬ 3671 * 3 ≤ E 1658) h)
    · have h := too_low pos (by omega : N ≤ 2132)
      rw [hy] at h
      exact False.elim ((by decide +kernel : ¬ 3671 * 4 ≤ E 2132) h)
    · have h := too_low pos (by omega : N ≤ 2606)
      rw [hy] at h
      exact False.elim ((by decide +kernel : ¬ 3671 * 5 ≤ E 2606) h)
    · have h := same (M:=3067) pos (by decide) (by rw [hy]; decide +kernel)
      omega
    · exact False.elim (skipped (M:=3509) pos (by decide)
        (by rw [hy]; decide +kernel) (by rw [hy]; decide +kernel))
    · exact False.elim (skipped (M:=3949) pos (by decide)
        (by rw [hy]; decide +kernel) (by rw [hy]; decide +kernel))
    · have h := same (M:=4381) pos (by decide) (by rw [hy]; decide +kernel)
      omega
    · have h := same (M:=4809) pos (by decide) (by rw [hy]; decide +kernel)
      omega
    · have h := same (M:=5233) pos (by decide) (by rw [hy]; decide +kernel)
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide +kernel

#print axioms fiber_23
#print axioms fiber_46
#print axioms fiber_36
#print axioms fiber_72
#print axioms fiber_7342
end LatticeFiltration.TiedRoots
