import Std

/-! Four oriented directions on a projective line over the three-element field.
The geometrical identification of the rows is in chapter CLVIII. -/
namespace TernaryCharts

/-- At e, f, e+f and e-f the four signed sums recover three times the first weight. -/
theorem recover_three (x y u v : Int) :
    (x+u+v) + (x+y-u) + (x-y-v) = 3*x := by omega

/-- Modulo three the four signed sums vanish precisely on linear values. -/
theorem line_test (x y u v : Int) :
    (3 ∣ x+u+v ∧ 3 ∣ y+u-v ∧ 3 ∣ x+y-u ∧ 3 ∣ x-y-v) ↔
    (3 ∣ u-x-y ∧ 3 ∣ v-x+y) := by omega

/-- Multiply n₀ + n₁ω + n₂ω² by G. The inputs on the right are
the totals for λ+μ, λ-μ and μ in the chosen chart. -/
theorem raw_from_totals (n₀ n₁ n₂ tPlus tMinus tMu : Int)
    (hp : tPlus = n₀ + n₁ + n₂ + tMu - 3*n₁)
    (hm : tMinus = n₀ + n₁ + n₂ - tMu - 3*n₂) :
    ((n₀-n₂)-2*(n₁-n₂), 2*(n₀-n₂)-(n₁-n₂)) =
      (tPlus-tMu, tPlus+tMinus) := by
  apply Prod.ext <;> simp <;> omega

/-- The moment equations for a putative seventeen-chart cover
force two points of excess six. The incidence argument is separate. -/
theorem excess_counts (ones twos : Nat)
    (h₁ : ones + 2*twos = 7) (h₂ : ones + 4*twos = 11) :
    ones = 3 ∧ twos = 2 := by omega

/-- Numerical substitution only. The hypotheses model the two cardinals in
the shorter edition, with no imported automorphic data. -/
theorem chain_exponent (r n t y : Nat) (ht : t = 5*r) (hy : y = r+n*t) :
    t*(t + 2*y) = 5*r^2*(7 + 10*n) := by
  subst y
  subst t
  grind

theorem no_singleton (r t : Nat) (ht : t = 5*r) : t ≠ 1 := by omega

end TernaryCharts
