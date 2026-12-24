import Std.Tactic

/-!
CCXVII. Integer arithmetic for a held-input one-pole filter.
Lists are newest first, so dropping the head removes the last time step.
We assume an explicit Bézout identity. No analysis or rounding model.
-/
namespace LatticeFiltration.SampledFilter

def CoprimeWitness (p q : Int) : Prop := ∃ a b : Int, a*p + b*q = 1

private theorem lift_witness {p q : Int} (h : CoprimeWitness p q) (n : Nat) :
    CoprimeWitness p (q^n) := by
  obtain ⟨u,v,hu⟩ := h
  induction n with
  | zero => exact ⟨0, 1, by simp⟩
  | succ n ih =>
    obtain ⟨a,b,ha⟩ := ih
    refine ⟨a + b*q^n*u, b*v, ?_⟩
    rw [Int.pow_succ]
    calc
      _ = a*p + b*q^n*(u*p + v*q) := by grind
      _ = 1 := by rw [hu, Int.mul_one, ha]

private theorem cancel_power {p q t u : Int} {n : Nat}
    (h : CoprimeWitness p q) (he : p*t = q^n*u) :
    ∃ z, t = q^n*z := by
  obtain ⟨a,b,ha⟩ := lift_witness h n
  refine ⟨a*u + b*t, ?_⟩
  calc
    t = (a*p + b*q^n)*t := by rw [ha, Int.one_mul]
    _ = a*(p*t) + b*q^n*t := by grind
    _ = q^n*(a*u + b*t) := by rw [he]; grind

/-- After n samples the state is (q-p) times this integer divided by q^n. -/
def numerator (p q : Int) : List Int → Int
  | [] => 0
  | x :: xs => p * numerator p q xs + q^xs.length * x

/-- Chronologically x_i = q w_i - p w_{i-1}, starting from w_0 = 0.
The final coordinate of the witness w is z. -/
def InImage (p q : Int) : List Int → Int → Prop
  | [], z => z = 0
  | x :: xs, z => ∃ w, InImage p q xs w ∧ x = q*z - p*w

/-- A single endpoint equation detects the entire bidiagonal image. -/
theorem image_iff {p q : Int} (h : CoprimeWitness p q) (hq : q ≠ 0)
    (xs : List Int) (z : Int) :
    InImage p q xs z ↔ numerator p q xs = q^xs.length * z := by
  induction xs generalizing z with
  | nil => simp [InImage, numerator, eq_comm]
  | cons x xs ih =>
    simp only [InImage, numerator, List.length_cons, Int.pow_succ]
    constructor
    · rintro ⟨w, hw, hx⟩
      rw [(ih w).mp hw, hx]
      grind
    · intro he
      have hp : p * numerator p q xs = q^xs.length * (q*z - x) := by
        calc
          _ = p * numerator p q xs + q^xs.length*x - q^xs.length*x := by grind
          _ = _ := by rw [he]; grind
      obtain ⟨w, hw⟩ := cancel_power h hp
      refine ⟨w, (ih w).mpr hw, ?_⟩
      have hn : q^xs.length ≠ 0 := by
        suffices ∀ n : Nat, q^n ≠ 0 from this xs.length
        intro n
        induction n with
        | zero => simp
        | succ n hn => simp [Int.pow_succ, hn, hq]
      apply Int.eq_of_mul_eq_mul_left hn
      rw [hw] at he
      grind

/-- Integrality of the last output is equivalent to integral coordinates
for every step. The input gain q-p can be cancelled as well. -/
theorem terminal_iff {p q : Int} (h : CoprimeWitness p q) (hq : q ≠ 0)
    (xs : List Int) :
    (∃ y, (q-p) * numerator p q xs = q^xs.length * y) ↔
      ∃ z, InImage p q xs z := by
  constructor
  · rintro ⟨y,hy⟩
    have hc : CoprimeWitness (q-p) q := by
      obtain ⟨a,b,ha⟩ := h
      exact ⟨-a, a+b, by grind⟩
    obtain ⟨z,hz⟩ := cancel_power hc hy
    exact ⟨z, (image_iff h hq xs z).mpr hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨(q-p)*z, ?_⟩
    rw [(image_iff h hq xs z).mp hz]
    grind

/-- The weighted two-port identity for the synthesis section with
reflection coefficient -p/q. All four signals are in common scaled units. -/
theorem port_energy (p q u y v g : Int) (hv : q*v = q*u + p*y)
    (hg : q*g = q*y - p*v) :
    (q*g)*(q*g) + (q*q-p*p)*v*v = (q*u)*(q*u) + (q*q-p*p)*y*y := by
  have hu : q*u = q*v - p*y := by omega
  rw [hg, hu]
  grind

end LatticeFiltration.SampledFilter
