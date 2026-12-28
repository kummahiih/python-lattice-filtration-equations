import Std

/-! A comparison of corrected log determinants and a pair of coefficient
kernels. The scalar inequalities use rationals. No analytic estimate or
assertion about the integrality of a particular lift is assumed implicitly. -/

namespace LatticeFiltration.GramFloor

/-- The nonnegative floor lets the smaller rank replace the ambient rank
on the left of the comparison irrespective of the sign of the main term. -/
theorem restrict_bound {m d a b : Rat} (hm : 0 ≤ m) (hd : m ≤ d)
    (floor : 0 ≤ b) (full : d*a ≤ b) : m*a ≤ b := by
  by_cases h : 0 ≤ a
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hd h) full
  have := Rat.mul_nonneg hm (show 0 ≤ -a by grind)
  grind

/-- H is arbitrary. R includes the multiplicity of the remainder.
E and F account for shortness and completion respectively. -/
theorem cancel {m d H R E F δ V : Rat} (hm : 0 ≤ m) (hd : m ≤ d)
    (floor : 0 ≤ V + 2*δ) (long : d*(H-F) ≤ V + 2*δ)
    (short : V ≤ m*(H-R+E)) :
    m*(R-E-F) ≤ 2*δ := by
  have := restrict_bound hm hd floor long
  grind

/-- With two invertible, write the old and new columns as X and gX.
In the two eigenspaces the test gX a - X b integral is precisely
P (a-b) and Q (a+b). Its projection to a is the sum of the two kernels.
The identities used are stated for arbitrary coefficient types. -/
theorem sum_of_kernels {A : Type} [Add A] [Sub A] (P Q : A → Prop)
    (halve : A → A)
    (mid : ∀ a b : A, halve (a-b) + halve (a+b) = a)
    (diff : ∀ u v : A, (u+v)-(v-u) = u+u)
    (sum : ∀ u v : A, (u+v)+(v-u) = v+v)
    (hp : ∀ x, P x → P (halve x)) (hq : ∀ x, Q x → Q (halve x))
    (dp : ∀ x, P x → P (x+x)) (dq : ∀ x, Q x → Q (x+x)) (a : A) :
    (∃ b, P (a-b) ∧ Q (a+b)) ↔ ∃ u v, P u ∧ Q v ∧ u+v = a := by
  constructor
  · rintro ⟨b, p, q⟩
    exact ⟨_, _, hp _ p, hq _ q, mid a b⟩
  · rintro ⟨u, v, p, q, rfl⟩
    exact ⟨v-u, (diff u v).symm ▸ dp _ p, (sum u v).symm ▸ dq _ q⟩

/-- Over the integers use the unscaled operators 1+g and 1-g.
If gX a - X b is integral then a-b and a+b are in their respective
congruence kernels. Thus twice the marginal kernel is in their sum. -/
theorem twice_mem {A : Type} [Add A] [Sub A] {P Q : A → Prop}
    (add : ∀ a b : A, (a-b)+(a+b) = a+a) {a : A}
    (matchable : ∃ b, P (a-b) ∧ Q (a+b)) :
    ∃ u v, P u ∧ Q v ∧ u+v = a+a := by
  obtain ⟨b, p, q⟩ := matchable
  exact ⟨_, _, p, q, add a b⟩

/-- K is the price per missing direction. A single terminal budget
certifies the desired bound, without a separate estimate for H. -/
theorem completion {m d H R E F δ V K L : Rat} (hm : 0 < m) (hd : m ≤ d)
    (floor : 0 ≤ V + 2*δ) (cost : 0 ≤ (d-m)*K)
    (long : d*(H-F) ≤ V + 2*δ + (d-m)*K)
    (short : V ≤ m*(H-R+E))
    (terminal : 2*δ + (d-m)*(K+L) ≤ d*L) :
    R ≤ E+F+L := by
  have := restrict_bound (Rat.le_of_lt hm) hd (Rat.add_nonneg floor cost) long
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos hm (show 0 < R-(E+F+L) by grind)
  grind

/-- Weight the long inequality by m and the independent determinant
bound by D-m. The missing-direction term has denominator D, even
when K is signed. The conclusion clears the two positive denominators. -/
theorem weighted_completion {m D H R E A δ V K : Rat} (hm : 0 ≤ m) (hd : m ≤ D)
    (floor : 0 ≤ V + 2*δ)
    (long : D*(H-A) ≤ V + 2*δ + (D-m)*K)
    (short : V ≤ m*(H-R+E)) :
    D*m*(R-E-A) ≤ D*(2*δ) + m*(D-m)*K := by
  have full := Rat.mul_le_mul_of_nonneg_left long hm
  have rest := Rat.mul_nonneg (show 0 ≤ D-m by grind) floor
  have upper := Rat.mul_le_mul_of_nonneg_left short (Rat.le_trans hm hd)
  grind

/-- A terminal test with separate denominators for index and completion. -/
theorem weighted_budget {m D H R E A δ V K L : Rat} (hm : 0 < m) (hd : m ≤ D)
    (floor : 0 ≤ V + 2*δ)
    (long : D*(H-A) ≤ V + 2*δ + (D-m)*K)
    (short : V ≤ m*(H-R+E))
    (terminal : D*(2*δ) + m*(D-m)*K ≤ D*m*L) :
    R ≤ E+A+L := by
  have bound := Rat.le_trans (weighted_completion (Rat.le_of_lt hm) hd floor long short) terminal
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (Rat.mul_pos (show 0 < D by grind) hm)
    (show 0 < R-(E+A+L) by grind)
  grind

end LatticeFiltration.GramFloor
