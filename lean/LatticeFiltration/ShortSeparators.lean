import LatticeFiltration.RootCollisions

/-! Local arithmetic on a line of constant edge/count ratio, and a
shorter second query on the whole row-three fiber. -/
namespace LatticeFiltration.RootCollisions
open TiedRoots

/-- A reduced ratio puts *both* indices on the same grid. The change
of the edge count is forced by the number of grid steps. -/
theorem grid_steps {p d x y k l : Nat} (hd : 0 < d) (red : Nat.Coprime d p)
    (left : d * E x = p * k) (right : d * E y = p * l) :
    d ∣ k ∧ d ∣ l ∧ ∃ t, l-k = d*t ∧ E y - E x = p*t := by
  have a := red.dvd_of_dvd_mul_left (show d ∣ p*k from ⟨_,left.symm⟩)
  have b := red.dvd_of_dvd_mul_left (show d ∣ p*l from ⟨_,right.symm⟩)
  obtain ⟨t, h⟩ := Nat.dvd_sub b a
  refine ⟨a,b,t,h,Nat.mul_left_cancel hd ?_⟩
  rw [Nat.mul_sub, right, left, ← Nat.mul_sub, h, Nat.mul_left_comm]

/-- On a live row, equal readings at different cutoffs need two
additional origins, not just one. -/
theorem collision_width {x y j : Nat} (hx : 1 < x) (lt : x < y)
    (hj : 0 < j) (live : j ≤ x) (eq : roots j x = roots j y) : x+j < y := by
  obtain ⟨a,b,h⟩ := (collision_iff hx lt j).mp eq
  have pos : 1 ≤ x/j := (Nat.le_div_iff_mul_le hj).mpr (by simpa)
  have grow := Nat.mul_lt_mul_of_pos_left (E_strict (by omega : 0 < x) lt)
    (show 0 < x/j/2 by omega)
  rw [h] at grow
  have := Nat.lt_of_mul_lt_mul_right grow
  have low := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (x/j)) hj
  have high := (Nat.le_div_iff_mul_le hj).mp (show x/j+2 ≤ y/j by omega)
  rw [Nat.succ_mul] at low
  rw [Nat.succ_mul, Nat.succ_mul] at high
  omega

/-- The row chosen from an envelope separates any two members. -/
theorem separates_interval {a b j y z : Nat} (ha : 1 < a) (hj : 0 < j)
    (live : j ≤ a) (width : b ≤ a+j) (hy : a ≤ y) (hy' : y ≤ b)
    (hz : a ≤ z) (hz' : z ≤ b) (same : roots j y = roots j z) : y = z := by
  rcases Nat.lt_trichotomy y z with lt | eq | gt
  · have := collision_width (by omega) lt hj (by omega) same
    omega
  · exact eq
  · have := collision_width (by omega) gt hj (by omega) same.symm
    omega

/-- The scale estimate bounds the diameter using the lower cutoff alone. -/
theorem short_diameter {x y : Nat} (large : 32 ≤ x.sqrt) (le : x ≤ y)
    (eq : roots 3 x = roots 3 y) : y ≤ x + 5*x.sqrt := by
  rcases Nat.eq_or_lt_of_le le with h | lt
  · omega
  have sq := Nat.sqrt_le x
  have hh := Nat.mul_le_mul large large
  have h : 1 < x := by omega
  have bound := scale_bound h lt (by decide) eq
  obtain ⟨a,b,mass⟩ := (collision_iff h lt 3).mp eq
  have step : (y/6)*x.sqrt ≤ (x/6)*x.sqrt + 2*(x/6) + 2*(y/6) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at mass
    apply Nat.le_of_mul_le_mul_right _ (show 0 < E x from
      Nat.lt_of_le_of_lt (Nat.zero_le _) (E_strict (by decide) h))
    change x/6 * E y = y/6 * E x at mass
    have mul := Nat.mul_le_mul_left (x/6) bound
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, mass, ← Nat.mul_assoc (x/6) (E y), mass] at mul
    simp only [Nat.add_mul]
    calc
      _ = y/6*E x*x.sqrt := by ac_rfl
      _ ≤ _ := mul
      _ = _ := by change x/6*(E x*x.sqrt) + x/6*(2*E x) + y/6*E x*2 = _; ac_rfl
  have rem := Nat.mul_le_mul_right x.sqrt (show y ≤ 6*(y/6)+2 by omega)
  have low := Nat.mul_le_mul_right x.sqrt (show 6*(x/6) ≤ x by omega)
  have upper := Nat.lt_succ_sqrt x
  have ss := Nat.mul_le_mul_right x.sqrt large
  apply Nat.le_of_not_gt
  intro bad
  have cmp := Nat.mul_le_mul_right (x.sqrt-2) (show x+5*x.sqrt ≤ y by omega)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.add_mul, Nat.mul_assoc 5, Nat.mul_comm _ 2,
      Nat.mul_comm y 2] at cmp
  rw [Nat.succ_mul, Nat.mul_succ] at upper
  rw [Nat.add_mul, Nat.mul_assoc] at rem
  rw [Nat.mul_assoc] at low
  omega

/-- Force a positive even count. Round down to the largest odd row
whose first 2h origins are already available at x. -/
def oddRow (x h : Nat) : Nat := x/(2*h) - ((x/(2*h)+1)%2)

theorem oddRow_count {x y h w : Nat} (pos : 0 < h) (le : x ≤ y)
    (hi : y ≤ x+w) (room : w+4*h ≤ oddRow x h) :
    oddRow x h % 2 = 1 ∧ y / oddRow x h = 2*h := by
  have hj : 0 < oddRow x h := by omega
  have lo : 2*h*oddRow x h ≤ x := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2*h)).mp
      (show oddRow x h ≤ x/(2*h) by exact Nat.sub_le _ _)
  have cap := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (x/(2*h))) (show 0 < 2*h by omega)
  change x < (x/(2*h)+1)*(2*h) at cap
  have cmp := Nat.mul_le_mul_right (2*h)
    (show x/(2*h)+1 ≤ oddRow x h+2 by unfold oddRow; omega)
  rw [Nat.add_mul (oddRow x h), Nat.mul_comm (oddRow x h)] at cmp
  have a := (Nat.le_div_iff_mul_le hj).mpr (Nat.le_trans lo le)
  have b := (Nat.div_lt_iff_lt_mul hj).mpr
    (show y < (2*h+1)*oddRow x h by rw [Nat.succ_mul]; omega)
  exact ⟨by unfold oddRow at *; omega, by omega⟩

def shortRow (x : Nat) : Nat := oddRow x (x.sqrt/16)

/-- At every cutoff from 1024, the same live odd follow-up works on
the entire upper fiber. Its index is at most 18 times floor(sqrt x). -/
theorem shortRow_count {x y : Nat} (large : 32 ≤ x.sqrt) (le : x ≤ y)
    (eq : roots 3 x = roots 3 y) :
    5*x.sqrt ≤ shortRow x ∧ shortRow x ≤ 18*x.sqrt ∧ shortRow x ≤ x ∧
    shortRow x % 2 = 1 ∧ y / shortRow x = 2*(x.sqrt/16) := by
  have p : 0 < 2*(x.sqrt/16) := by omega
  have lo : 8*x.sqrt ≤ x/(2*(x.sqrt/16)) := by
    apply (Nat.le_div_iff_mul_le p).mpr
    have := Nat.mul_le_mul_left x.sqrt (show 16*(x.sqrt/16) ≤ x.sqrt by omega)
    have := Nat.sqrt_le x
    grind
  have hi : x/(2*(x.sqrt/16)) < 18*x.sqrt := by
    apply (Nat.div_lt_iff_lt_mul p).mpr
    have u := Nat.lt_succ_sqrt x
    have v := Nat.mul_le_mul_left x.sqrt (show x.sqrt+3 ≤ 36*(x.sqrt/16) by omega)
    grind
  have sq := Nat.sqrt_le x
  have ss := Nat.mul_le_mul_right x.sqrt large
  have a : 8*x.sqrt ≤ shortRow x + 1 := by unfold shortRow oddRow; omega
  have b : shortRow x ≤ 18*x.sqrt := by unfold shortRow oddRow; omega
  refine ⟨by omega,b,by omega,?_⟩
  exact oddRow_count (by omega) le (short_diameter large le eq)
    (show 5*x.sqrt + 4*(x.sqrt/16) ≤ shortRow x by omega)

end LatticeFiltration.RootCollisions
