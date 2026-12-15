import Std

/-! CLXV. Arithmetic descent from a line multiplier k to one.
The condition C i d specifies the allowed witnesses for determinant i.
In the intended application d is the absolute numerator multiplied by a
local unit. The geometric comparison uses squared rational quantities
cleared to integers A and D. -/
namespace SimultaneousFlags

def smaller (m k : Nat) := m / Nat.gcd m (k^2)

theorem transverse {m k d : Nat} (hm : 0 < m) (h : m ∣ k^2 * d) :
    smaller m k ∣ d := by
  let g := Nat.gcd m (k^2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hm' : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hk' : g * (k^2 / g) = k^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : Nat.Coprime (m / g) (k^2 / g) := Nat.coprime_div_gcd_div_gcd hg
  apply hc.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [hm', Nat.mul_comm d, ← Nat.mul_assoc, hk']
  exact h

theorem strict_slope {m k A D : Nat} (hm : 0 < m) (hk : 0 < k)
    (h : k^4 * A < m^2 * D) : A < (smaller m k)^2 * D := by
  let g := Nat.gcd m (k^2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have he : g * smaller m k = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g ≤ k^2 := Nat.gcd_le_right _ (Nat.pow_pos hk)
  apply (Nat.mul_lt_mul_left (Nat.pow_pos hg (n := 2))).mp
  calc
    _ ≤ (k^2)^2 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)
    _ = k^4 * A := by rw [← Nat.pow_mul]
    _ < m^2 * D := h
    _ = g^2 * (smaller m k ^ 2 * D) := by
      rw [← Nat.mul_assoc, ← Nat.mul_pow, he]

theorem decrease {m k : Nat} (hm : 0 < m) (hk : 1 < k) (h : k ∣ m) :
    smaller m k < m := by
  have hd : k ∣ Nat.gcd m (k^2) := Nat.dvd_gcd h ⟨k, by rw [Nat.pow_two]⟩
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hd
  exact Nat.div_lt_self hm (by omega)

variable {I : Type}

def passes (C : I → Nat → Prop) (m k : Nat) : Prop :=
  ∀ i, ∃ d, C i d ∧ m ∣ k^2 * d

theorem descend {m k : Nat} {C : I → Nat → Prop} (hm : 0 < m)
    (h : passes C m k) : passes C (smaller m k) 1 := by
  intro i
  obtain ⟨d, hc, hd⟩ := h i
  exact ⟨d, hc, by simpa using transverse hm hd⟩

/-- Assuming the least passing primitive index n, every admissible
competitor has index at least n and equality forces multiplicity one. -/
theorem optimal {m k n A D : Nat} {C : I → Nat → Prop}
    (least : ∀ j, A < j^2 * D → passes C j 1 → n ≤ j)
    (hm : 0 < m) (hk : 0 < k) (divides : k ∣ m)
    (metric : k^4 * A < m^2 * D) (stable : passes C m k) :
    n ≤ m ∧ (n = m → k = 1) := by
  have h := least (smaller m k) (strict_slope hm hk metric) (descend hm stable)
  have upper : smaller m k ≤ m := Nat.div_le_self _ _
  have gap : 1 < k → smaller m k < m := fun e => decrease hm e divides
  omega

/-- Stability under the four matrix units separates the two coordinates.
Only closure under addition and the explicitly stated images are used. -/
theorem coordinate_ideal (L : Int → Int → Prop)
    (add : ∀ a b c d, L a b → L c d → L (a+c) (b+d))
    (units : ∀ a b, L a b → L a 0 ∧ L b 0 ∧ L 0 a ∧ L 0 b)
    (x y : Int) : L x y ↔ L x 0 ∧ L y 0 := by
  constructor
  · intro h
    exact ⟨(units x y h).1, (units x y h).2.1⟩
  · rintro ⟨hx, hy⟩
    simpa using add x 0 0 y hx (units y 0 hy).2.2.1

end SimultaneousFlags
