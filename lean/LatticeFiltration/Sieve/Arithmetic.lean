import LatticeFiltration.DivisibilityFinite

/-! Elementary arithmetic for the divisibility graph and degree ordering. -/
namespace Sieve
open DivisibilityWalk.Finite

/-- Positive primes, expressed by the elementary divisor criterion. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ i, i ∣ p → i = 1 ∨ i = p

theorem coprime {p a : Nat} (hp : Prime p) (h : ¬ p ∣ a) : Nat.Coprime a p := by
  rcases hp.2 _ (Nat.gcd_dvd_right a p) with e|e
  · exact e
  · exact (h (e ▸ Nat.gcd_dvd_left a p)).elim

theorem factor {n : Nat} (h : 1 < n) (hc : ¬ Prime n) :
    ∃ a b : Nat, 1 < a ∧ 1 < b ∧ n = a*b := by
  apply Classical.byContradiction
  intro hn
  apply hc
  refine ⟨h, ?_⟩
  rintro a ⟨b,e⟩
  by_cases ha : a = 1
  · exact Or.inl ha
  by_cases hb : b = 1
  · exact Or.inr (by simpa [hb] using e.symm)
  have ap : a ≠ 0 := by intro z; simp [z] at e; omega
  have bp : b ≠ 0 := by intro z; simp [z] at e; omega
  exact False.elim (hn ⟨a,b,by omega,by omega,e⟩)

theorem primeDivisor (n : Nat) (h : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : Prime n
    · exact ⟨n,hn,Nat.dvd_refl _⟩
    obtain ⟨a,b,ha,hb,e⟩ := factor h hn
    have := Nat.mul_le_mul_left a hb
    rw [Nat.mul_succ, Nat.mul_one] at this
    obtain ⟨p,hp,d⟩ := ih a (by omega) ha
    exact ⟨p,hp,e.symm ▸ Nat.dvd_mul_right_of_dvd d b⟩

theorem smallFactor {n : Nat} (h : 1 < n) (hc : ¬ Prime n) :
    ∃ p j : Nat, Prime p ∧ p ≤ j ∧ n = p*j := by
  obtain ⟨a,b,ha,hb,e⟩ := factor h hc
  have aux : ∀ a b : Nat, 1 < a → a ≤ b → n = a*b →
      ∃ p j : Nat, Prime p ∧ p ≤ j ∧ n = p*j := by
    intro x y hx hy eq
    obtain ⟨p,hp,d⟩ := primeDivisor x hx
    have px := Nat.le_of_dvd (show 0 < x by omega) d
    obtain ⟨c,r⟩ := d
    have cp : 1 ≤ c := by
      by_cases z : c = 0
      · simp [z] at r; omega
      omega
    refine ⟨p,c*y,hp,?_,by rw [eq,r,Nat.mul_assoc]⟩
    have := Nat.mul_le_mul_right y cp
    rw [Nat.one_mul] at this
    omega
  rcases Nat.le_total a b with hab|hba
  · exact aux a b ha hab e
  · exact aux b a hb hba (by rw [Nat.mul_comm]; exact e)

theorem sumMark (n j : Nat) :
    S n (fun i => mark i j) = if 0 < j ∧ j ≤ n then 1 else 0 := by
  induction n with
  | zero => simp [S]; omega
  | succ n ih => rw [S, ih, mark]; grind

theorem S_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : S n f = S n g :=
  Nat.le_antisymm (mono n f g (fun i a b => Nat.le_of_eq (h i a b)))
    (mono n g f (fun i a b => Nat.le_of_eq (h i a b).symm))

theorem S_zeros (n : Nat) : S n (fun _ => 0) = 0 := by
  induction n <;> simp_all [S]

theorem S_term {i n : Nat} (hi : 0 < i) (hin : i ≤ n) (f : Nat → Nat) :
    f i ≤ S n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [S]
    by_cases eq : i = n+1
    · rw [eq]; omega
    have := ih (by omega)
    omega

theorem tau_trim {j n : Nat} (hj : 0 < j) (h : j ≤ n) : tau n j = tau j j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n+1
    · rw [he]
    have hn : j ≤ n := by omega
    have hd := Nat.not_dvd_of_pos_of_lt hj (show j < n+1 by omega)
    unfold tau at *
    rw [S, ih hn]
    simp [hit,hd]

theorem prime_degree {p N : Nat} (hp : Prime p) (hb : p ≤ N) : deg N p = N/p := by
  have h := hp.1
  have e : tau N p = S N (fun i => mark i 1 + mark i p) := by
    apply S_congr
    intro i _ _
    have d : i ∣ p ↔ i = 1 ∨ i = p :=
      ⟨hp.2 i, by rintro (rfl | rfl) <;> simp⟩
    unfold hit mark
    grind
  unfold deg
  rw [e,split,sumMark,sumMark,ite_eq_left (by omega),ite_eq_left (by omega)]
  exact Nat.add_sub_cancel _ _

/-- For each divisor of p*j, either it divides j or stripping p gives a divisor of j.
    Overlap only improves the bound. -/
theorem tau_mul {p j N : Nat} (hp : Prime p) :
    tau N (p*j) ≤ 2 * tau N j := by
  have hpp := hp.1
  let F (i a : Nat) := hit a j * mark i (p*a)
  have c : tau N (p*j) ≤ S N (fun i => hit i j + S N (F i)) := by
    apply mono
    intro i hi hin
    by_cases h : i ∣ p*j
    · rw [hit,ite_eq_left h]
      by_cases d : p ∣ i
      · obtain ⟨a,rfl⟩ := d
        have da := Nat.dvd_of_mul_dvd_mul_left (show 0 < p by omega) h
        have ap : 0 < a := Nat.pos_of_mul_pos_left hi
        have an := Nat.le_of_dvd hi (Nat.dvd_mul_left a p)
        have t := S_term ap (show a ≤ N by omega) (F (p*a))
        rw [show F (p*a) a = 1 by simp [F,hit,mark,da]] at t
        omega
      · have d' := (coprime hp d).dvd_of_dvd_mul_left h
        simp [hit,d']
    · simp [hit,h]
  rw [split,flip N N F] at c
  have t : S N (fun a => S N (fun i => F i a)) ≤ tau N j := by
    apply mono
    intro a _ _
    unfold F
    rw [scale,sumMark]
    split <;> simp
  unfold tau at *
  omega

theorem sumOnes (n : Nat) : S n (fun _ => 1) = n := by
  induction n <;> simp_all [S]

theorem sumPrefix (n a : Nat) : S n (fun i => if i ≤ a then 1 else 0) ≤ a := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S]
    split
    · have h : S n (fun i => if i ≤ a then 1 else 0) ≤ S n (fun _ => 1) :=
        mono _ _ _ (by intros; split <;> omega)
      have t := sumOnes n
      omega
    · omega

/-- All divisors other than j and possibly j/2 are at most j/3. -/
theorem tau_bound (j : Nat) : tau j j ≤ j/3 + 2 := by
  have c : tau j j ≤ S j (fun i =>
      (if i ≤ j/3 then 1 else 0) + mark i (j/2) + mark i j) := by
    apply mono
    intro i hi hij
    by_cases hd : i ∣ j
    · rw [hit,ite_eq_left hd]
      obtain ⟨a,ha⟩ := hd
      by_cases l : 3 ≤ a
      · have t := Nat.mul_le_mul_left i l
        have e : i ≤ j/3 := by omega
        rw [ite_eq_left e]; omega
      have m : i = j/2 ∨ i = j := by
        have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases this with z|z|z <;> rw [z] at ha <;> omega
      unfold mark
      grind
    · simp [hit,hd]
  rw [split,split,sumMark,sumMark] at c
  have t := sumPrefix j (j/3)
  split at c <;> split at c <;> omega

theorem sparse {j : Nat} (h : 7 ≤ j) : 2 * tau j j ≤ j := by
  by_cases hb : 12 ≤ j
  · have := tau_bound j
    omega
  have : j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases this with z|z|z|z|z <;> subst j <;> decide

/-- 8 comes from the small exceptional cofactors, including 6. -/
theorem envelope {j K : Nat} (hj : 2 ≤ j) (hb : j ≤ K) :
    K / j + 2 * tau j j ≤ max 8 K + 1 := by
  by_cases h : 7 ≤ j
  · have a := sparse h
    have d := Nat.div_mul_le_self K j
    have q := (Nat.le_div_iff_mul_le (show 0 < j by omega)).mpr
      (show 1*j ≤ K by omega)
    have m := Nat.mul_le_mul_right (K / j - 1) (show 1 ≤ j by omega)
    rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_comm j] at m
    omega
  have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases this with z|z|z|z|z <;> subst j <;>
    simp [tau,S,hit,Nat.dvd_iff_mod_eq_zero] <;> omega

theorem drop {p j N : Nat} (hp : Prime p) (hj : 1 < j) (hb : p*j ≤ N) :
    deg N (p*j) < max 8 (deg N p) := by
  have pp := hp.1
  have pj := Nat.le_of_dvd (Nat.mul_pos (show 0 < p by omega) (show 0 < j by omega))
    (Nat.dvd_mul_right p j)
  have jK := (Nat.le_div_iff_mul_le (show 0 < p by omega)).mpr
    (show j*p ≤ N by rw [Nat.mul_comm]; exact hb)
  have a := envelope hj jK
  have t := tau_mul (j:=j) (N:=N) hp
  rw [tau_trim (by omega) (show j ≤ N by have := Nat.div_le_self N p; omega)] at t
  rw [prime_degree hp (by omega), deg, ← Nat.div_div_eq_div_mul]
  have := Nat.zero_le (N/p/j)
  omega

/-- Every composite has a strict prime neighbor above it of degree at least eight. -/
theorem uphill {x N : Nat} (hN : 56 ≤ N) (hx : 1 < x) (hb : x ≤ N)
    (hc : ¬ Prime x) :
    ∃ p, Prime p ∧ p < x ∧ p ∣ x ∧ 8 ≤ deg N p ∧ deg N x < deg N p := by
  obtain ⟨p,j,hp,le,rfl⟩ := smallFactor hx hc
  have pp := hp.1
  have pl : p < p*j := by
    have := Nat.mul_le_mul_left p (show 2 ≤ j by omega)
    omega
  have ge : 8 ≤ deg N p := by
    rw [prime_degree hp (by omega)]
    apply (Nat.le_div_iff_mul_le (show 0 < p by omega)).mpr
    by_cases h : 8 ≤ p
    · rw [Nat.mul_comm]; exact Nat.le_trans (Nat.mul_le_mul_left p (by omega)) hb
    omega
  have a := drop hp (by omega : 1 < j) hb
  exact ⟨p,hp,pl,Nat.dvd_mul_right _ _,ge,by omega⟩

theorem hub (N : Nat) (hN : 0 < N) : deg N 1 = N-1 := by
  unfold deg
  rw [tau_trim (by decide) hN,show tau 1 1 = 1 by decide,Nat.div_one]
  omega

/-- This quantity is obtained by summing a row of the unlabeled adjacency matrix. -/
def D (N x : Nat) := S N (adj x)

theorem rowD {x N : Nat} (hx : 0 < x) (hb : x ≤ N) : D N x = deg N x :=
  degree_formula hx hb

def Small (N p : Nat) := p*p ≤ N

theorem floor_injective {N p q : Nat} (sp : Small N p) (pp : 0 < p) (pq : p < q) :
    N/q < N/p := by
  have K := (Nat.le_div_iff_mul_le pp).mpr sp
  have t := Nat.lt_mul_div_succ N pp
  have b := Nat.mul_le_mul_right (N/p) pq
  rw [Nat.succ_mul, Nat.mul_comm q,Nat.mul_comm p] at b
  rw [Nat.mul_succ,Nat.mul_comm p] at t
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by omega)

theorem prime_dvd {p q : Nat} (hp : Prime p) (hq : Prime q) (d : p ∣ q) : p = q :=
  (hq.2 p d).resolve_left (by have := hp.1; omega)

theorem prime_mul {p a b : Nat} (hp : Prime p) (d : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases h : p ∣ a
  · exact Or.inl h
  · exact Or.inr ((coprime hp h).symm.dvd_of_dvd_mul_left d)

end Sieve
