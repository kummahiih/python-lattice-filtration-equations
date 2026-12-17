import Std

/-! CLXXXIV. Cleared arithmetic in the port and observation certificates.
The matrix identities, positive definiteness checks and Markov interpretation
are separate from these integer and finite-sum lemmas. -/
namespace WalkerZeta

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind

/-- Two simple paths with a common voltage drop and integer unit steps. -/
theorem parallel_paths (p q d : Int) :
    (∃ i j : Int, d = p*i ∧ d = q*j) ↔ p ∣ d ∧ q ∣ d := by
  constructor
  · rintro ⟨i, j, a, b⟩
    exact ⟨⟨i, a⟩, ⟨j, b⟩⟩
  · rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩
    exact ⟨i, j, a, b⟩

/-- Adjacent ports on the square have the two displayed interior values
    divided by three. Integrality is one congruence. -/
theorem adjacent (a b : Int) :
    (3 ∣ a+2*b ∧ 3 ∣ 2*a+b) ↔ 3 ∣ a-b := by omega

theorem opposite (a b : Int) : 2 ∣ a+b ↔ 2 ∣ a-b := by omega

/-- In a two-by-two principal minor, the two diagonal entries and the
    determinant determine the off-diagonal product. -/
theorem pair_product (a b c d det : Int) (h : a*d-b*c = det) :
    b*c = a*d-det := by omega

/-- A scalar step in the signed two-moment bound after clearing a
    positive denominator. -/
theorem signed_moment (x d : Int) (hd : 0 < d) :
    2*d*x - x^2 ≤ if 0 < x then d^2 else 0 := by
  split
  · have := sq (d-x)
    grind
  · have := sq x
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*d by omega)
      (show x ≤ 0 by omega)
    grind

/-- A weight in [0,C] pays at least the level h times its weight,
    minus C times the shortfall. No sortedness assumption is needed. -/
theorem weighted_floor {ι : Type} (e w : ι → Int) (C h : Int)
    (bounds : ∀ i, 0 ≤ w i ∧ w i ≤ C) (xs : List ι) :
    h * (xs.map w).sum - C * (xs.map (fun i => max (h-e i) 0)).sum ≤
      (xs.map (fun i => w i * e i)).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hw, cap⟩ := bounds i
    have localBound : h*w i - C*max (h-e i) 0 ≤ w i*e i := by
      by_cases small : e i ≤ h
      · rw [show max (h-e i) 0 = h-e i by omega]
        have := Int.mul_nonneg (show 0 ≤ C-w i by omega) (show 0 ≤ h-e i by omega)
        grind
      · rw [show max (h-e i) 0 = 0 by omega]
        have := Int.mul_nonneg hw (show 0 ≤ e i-h by omega)
        grind
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    omega

/-- Aggregated success of two probes forces success of at least one. -/
theorem one_of_two (e f a b : Int) (h : a+b < e+f) :
    a < e ∨ b < f := by omega

/-- One of four quadratic corrections is nonnegative. The proof uses
    an identity that also works over the reals in the written argument. -/
theorem four_sectors (a b : Int) :
    40*b^2 ≤ 7*a^2 ∨ 40*(a-b)^2 ≤ 7*(a+b)^2 ∨
    40*a^2 ≤ 7*b^2 ∨ 40*(a+b)^2 ≤ 7*(a-b)^2 := by
  apply Classical.byContradiction
  intro neg
  have p := Int.mul_pos (show 0 < 40*b^2-7*a^2 by omega)
    (show 0 < 40*a^2-7*b^2 by omega)
  have q := Int.mul_pos (show 0 < 40*(a-b)^2-7*(a+b)^2 by omega)
    (show 0 < 40*(a+b)^2-7*(a-b)^2 by omega)
  have e : (40*(a-b)^2-7*(a+b)^2)*(40*(a+b)^2-7*(a-b)^2)
      + 4*((40*b^2-7*a^2)*(40*a^2-7*b^2)) +
      31*((a^2+b^2)*(a^2+b^2)) = 0 := by grind
  have := sq (a^2+b^2)
  omega

end WalkerZeta
