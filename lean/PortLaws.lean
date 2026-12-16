import Std

/-! CLXXIV–CLXXVI. Integral boundary data. Matrix invertibility, the
finite-group pairing and the general graph interpretation are external. -/
namespace PortLaws

/-- A residual class is zero precisely on the integral image. An
injective interior operator then gives exactly one integral lift. -/
theorem one_lift {B U W K : Type} (A : U → W) (C : B → W)
    (res : W → K) (z : K) (inj : ∀ a b, A a = A b → a = b)
    (kernel : ∀ w, res w = z ↔ ∃ u, A u = w) (x : B) :
    res (C x) = z ↔ ∃ u, A u = C x ∧ ∀ v, A v = C x → v = u := by
  rw [kernel]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, hu, fun v hv => inj v u (hv.trans hu.symm)⟩
  · rintro ⟨u, hu, _⟩
    exact ⟨u, hu⟩

/-- Matching a port state means matching a potential and a current in
one chosen direction. Hiding a matched state is existential quantification. -/
def join {X Y Z : Type} (R : X → Y → Prop) (S : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, R x y ∧ S y z

theorem join_assoc {W X Y Z : Type} (R : W → X → Prop)
    (S : X → Y → Prop) (T : Y → Z → Prop) :
    join (join R S) T = join R (join S T) := by
  funext w z
  apply propext
  constructor
  · rintro ⟨y, ⟨x, hr, hs⟩, ht⟩
    exact ⟨x, hr, y, hs, ht⟩
  · rintro ⟨x, hr, y, hs, ht⟩
    exact ⟨y, ⟨x, hr, hs⟩, ht⟩

/-- A path with m edges of the same integer conductance w. Only the
entries from zero through m of the potential sequence matter. -/
def balanced (m : Nat) (w : Int) (u : Nat → Int) : Prop :=
  ∀ i, i+1 < m → w*(u (i+1)-u i) = w*(u (i+2)-u (i+1))

theorem common_step {m : Nat} {w : Int} {u : Nat → Int}
    (hw : w ≠ 0) (h : balanced m w u) (j : Nat) (hj : j < m) :
    u (j+1) - u j = u 1 - u 0 := by
  induction j with
  | zero => rfl
  | succ i ih =>
    have he := Int.eq_of_mul_eq_mul_left hw (h i hj)
    exact he.symm.trans (ih (by omega))

theorem affine {m : Nat} {w : Int} {u : Nat → Int}
    (hw : w ≠ 0) (h : balanced m w u) (j : Nat) (hj : j ≤ m) :
    u j = u 0 + (j : Int)*(u 1 - u 0) := by
  induction j with
  | zero => simp
  | succ i ih =>
    have he := common_step hw h i (by omega)
    have hi := ih (by omega)
    rw [Int.natCast_succ]
    grind

theorem path_domain (m : Nat) (w a b : Int) (hw : w ≠ 0) :
    (∃ u : Nat → Int, u 0 = a ∧ u m = b ∧ balanced m w u) ↔
      (m : Int) ∣ b-a := by
  constructor
  · rintro ⟨u, rfl, rfl, h⟩
    exact ⟨u 1 - u 0, by have := affine hw h m (Nat.le_refl m); omega⟩
  · rintro ⟨d, hd⟩
    refine ⟨fun j => a + (j : Int)*d, by simp, by change a + (m : Int)*d = b; omega, ?_⟩
    intro i _
    simp only [Int.natCast_add, Int.cast_ofNat_Int]
    grind

theorem scaled_current {m : Nat} {u : Nat → Int} (hm : 0 < m)
    (h : balanced m m u) : (m : Int)*(u 0-u 1) = u 0 - u m := by
  have he := affine (by omega) h m (Nat.le_refl m)
  grind

/-- Add one unit edge in series with a law of conductance p/q and
allowed drops d*q times an integer. The old drop is t. -/
theorem series_step (p q d x : Int) (hq : q ≠ 0) :
    (∃ t, d*q ∣ t ∧ p*t = q*(x-t)) ↔ d*(p+q) ∣ x := by
  constructor
  · rintro ⟨t, ⟨k, rfl⟩, h⟩
    refine ⟨k, Int.eq_of_mul_eq_mul_left hq ?_⟩
    grind
  · rintro ⟨k, rfl⟩
    exact ⟨d*q*k, ⟨k, rfl⟩, by grind⟩

/-- Under the Schur determinant relation, a series step preserves
the multiplier of the sharp determinant bound. -/
theorem series_order (p q d h old new : Int) (hq : q ≠ 0)
    (bound : old = q*d^2*h) (schur : q*new = (p+q)*old) :
    new = (p+q)*d^2*h := by
  apply Int.eq_of_mul_eq_mul_left hq
  rw [schur, bound]
  grind

/-- For any real-valued interpretation the Euclidean identity below
has the same proof. Here it is checked on integer terminal inputs. -/
theorem energy (x y : Int) : 2*(x^2+y^2) = (x+y)^2+(x-y)^2 := by
  grind

/-- A construction for 1/1 closed under adding one unit edge in
parallel and in series covers all positive reduced conductances.
The geometric realizations of these rules are separate obligations. -/
theorem synthesize (P : Nat → Nat → Prop) (base : P 1 1)
    (parallel : ∀ a b, 0 < a → 0 < b → P a b → P (a+b) b)
    (series : ∀ a b, 0 < a → 0 < b → P a b → P a (b+a))
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (coprime : p.gcd q = 1) :
    P p q := by
  by_cases h : q < p
  · have hg := (Nat.gcd_sub_self_left (Nat.le_of_lt h)).trans coprime
    have ih := synthesize P base parallel series (p-q) q (by omega) hq hg
    simpa [Nat.sub_add_cancel (Nat.le_of_lt h)] using parallel (p-q) q (by omega) hq ih
  by_cases k : p < q
  · have hg := (Nat.gcd_sub_self_right (Nat.le_of_lt k)).trans coprime
    have ih := synthesize P base parallel series p (q-p) hp (by omega) hg
    simpa [Nat.sub_add_cancel (Nat.le_of_lt k)] using series p (q-p) hp (by omega) ih
  have he : q = p := by omega
  rw [he, Nat.gcd_self] at coprime
  simpa [he, coprime] using base
termination_by p + q
decreasing_by all_goals omega


/-- Erasing a set of paired readings leaves a unique unknown input
exactly when the contribution of the erased variables is injective.
The cross-block test in the chapter identifies this contribution. -/
theorem recover_cross {X Y J : Type} (known : X → J) (cross : Y → J)
    (add : J → J → J) (cancel : ∀ a b c, add a b = add a c → b = c) (x : X) :
    Function.Injective (fun y => add (known x) (cross y)) ↔ Function.Injective cross := by
  constructor
  · intro h y z he
    exact h (congrArg (add (known x)) he)
  · intro h y z he
    exact h (cancel _ _ _ he)

/-- Clearing the denominator in a one-interior-coordinate square. -/
theorem shifted_energy (d c a x y : Int) :
    a * (d*x^2 - 2*c*x*y + a*y^2) =
      (a*d-c^2)*x^2 + (a*y-c*x)^2 := by grind

/-- Two sets of three branch weights have identical sums of squares
of the forcing terms for every pair of boundary values and every k. -/
theorem matching_forcing (x y k : Int) :
    (3*x+(k-3)*y)^2 + 2*(6*x+(k-6)*y)^2 =
    2*(4*x+(k-4)*y)^2 + (7*x+(k-7)*y)^2 := by grind

private theorem sq_linear (v : Int) : v ≤ v^2 ∧ -v ≤ v^2 := by
  have a : 0 ≤ v * (v-1) := by
    by_cases h : v ≤ 0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have b : 0 ≤ v * (v+1) := by
    by_cases h : v < 0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  grind

/-- For the second network at k = 8, the energy of any nonzero
grounded integer configuration is at least eight. -/
theorem second_gap (x u v w : Int) (ne : x ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    8 ≤ 4*((x-u)^2+u^2) + 4*((x-v)^2+v^2) + 7*(x-w)^2+w^2 := by
  have hu := sq_linear u
  have hv := sq_linear v
  have hw := sq_linear w
  by_cases hx : x = 0
  · subst x
    have hneg (z : Int) : (0-z)^2 = z^2 := by grind
    rw [hneg, hneg, hneg]
    omega
  have a := sq_linear (x-u)
  have b := sq_linear (x-v)
  have c := sq_linear (x-w)
  omega

/-- In the first network the configuration (1,0,1,1) costs seven. -/
theorem first_witness :
    3*((1:Int)-0)^2 + 5*0^2 + 2*(6*(1-1)^2 + 2*1^2) = 7 := by decide

end PortLaws
