import LatticeFiltration.TiedRoots

/-! A square-corner estimate and the rational harmonic cutoff, with natural
cross-products. The denominator d can be any common multiple of 1,...,m.
The floor estimate also works with a noncommon denominator (then weaker). -/
namespace LatticeFiltration.TiedRoots

/-- Inclusive upper endpoint, lower endpoint 1. -/
def total (f : Nat → Nat) : Nat → Nat
| 0 => 0
| m+1 => total f m + f (m+1)

def A (N m : Nat) : Nat := total (fun i => N / i) m

private theorem nextA (N m : Nat) : A N (m+1) = A N m + N / (m+1) := rfl

private theorem total_eq {f g : Nat → Nat} {m : Nat}
    (h : ∀ i, 0 < i → i ≤ m → f i = g i) : total f m = total g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, total, h _ (by omega) (by omega), ih (by grind)]

private theorem total_add (f g : Nat → Nat) (m : Nat) :
    total (fun i => f i + g i) m = total f m + total g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [total, ih]; omega

private theorem swap (f : Nat → Nat → Nat) (s t : Nat) :
    total (fun i => total (f i) t) s = total (fun j => total (fun i => f i j) s) t := by
  induction s with
  | zero =>
    simp only [total]
    induction t with
    | zero => rfl
    | succ t ih => rw [total, ← ih]
  | succ s ih => simp only [total, total_add, ih]

private theorem row (N m i : Nat) (hi : 0 < i) :
    total (fun j => if i*j ≤ N then 1 else 0) m = min m (N / i) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, ih]
    simp only [Nat.mul_comm i, ← Nat.le_div_iff_mul_le hi]
    split <;> omega

private theorem transpose (N m K : Nat) (hk : N ≤ K) :
    A N m = total (fun j => min m (N / j)) K := by
  have rw1 : A N m = total (fun i =>
      total (fun j => if i*j ≤ N then 1 else 0) K) m := by
    apply total_eq
    intro i hi _
    rw [row _ _ _ hi, Nat.min_eq_right (Nat.le_trans (Nat.div_le_self _ _) hk)]
  rw [rw1, swap (fun i j => if i*j ≤ N then 1 else 0)]
  apply total_eq
  intro j hj _
  simp only [Nat.mul_comm _ j]
  exact row _ _ _ hj

private theorem fullA (N K : Nat) (hk : N ≤ K) : A N K = E N + N := by
  have aux (m : Nat) (hm : m ≤ N) : A N m = partialEdges N m + m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have p := Nat.div_pos hm (by omega)
      have step : partialEdges N (m+1) = partialEdges N m + (N / (m+1) - 1) := by
        simp [partialEdges, List.range_succ]
      rw [nextA, ih (by omega), step]
      omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => exact aux N (by omega)
  | succ j ih =>
    rw [← Nat.add_assoc, nextA, Nat.div_eq_of_lt (by omega), Nat.add_zero, ih]

private theorem strips (N m K : Nat) :
    A N (min m K) + total (fun j => min m (N / j)) K ≤ A N K + m * min m K := by
  induction K with
  | zero => simp [total, A]
  | succ K ih =>
    rw [total, nextA N K]
    by_cases h : m ≤ K
    · rw [Nat.min_eq_left h] at ih
      rw [Nat.min_eq_left (by omega : m ≤ K+1)]
      omega
    · rw [Nat.min_eq_right (by omega : K ≤ m)] at ih
      rw [Nat.min_eq_right (by omega : K+1 ≤ m), nextA, Nat.mul_succ]
      omega

/-- Inclusion-exclusion for the two strips of lattice points. -/
theorem square_corner (N m : Nat) : 2 * A N m ≤ E N + N + m*m := by
  have s := strips N m (N+m)
  rw [Nat.min_eq_left (by omega : m ≤ N+m),
    ← transpose _ _ _ (by omega), fullA N (N+m) (by omega)] at s
  omega

/-- At the integer square root the strips cover the whole region and
their intersection is a full square. This computes E using only m divisions. -/
theorem hyperbola {N m : Nat} (lo : m*m ≤ N) (hi : N < (m+1)*(m+1)) :
    2 * A N m = E N + N + m*m := by
  have exactStrips (K : Nat) :
      A N (min m K) + total (fun j => min m (N / j)) K = A N K + m * min m K := by
    induction K with
    | zero => simp [total, A]
    | succ K ih =>
      rw [total, nextA N K]
      by_cases h : m ≤ K
      · have small : N / (K+1) ≤ m := by
          have hM : N < (m+1)*(K+1) :=
            Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (by omega))
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < K+1)).mpr hM
          omega
        rw [Nat.min_eq_left h] at ih
        rw [Nat.min_eq_left (by omega : m ≤ K+1), Nat.min_eq_right small]
        omega
      · have large : m ≤ N / (K+1) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < K+1)).mpr
            (Nat.le_trans (Nat.mul_le_mul_left m (by omega)) lo)
        rw [Nat.min_eq_right (by omega : K ≤ m)] at ih
        rw [Nat.min_eq_right (by omega : K+1 ≤ m), Nat.min_eq_left large,
          nextA, Nat.mul_succ]
        omega
  have eq := exactStrips (N+m)
  rw [Nat.min_eq_left (by omega : m ≤ N+m),
    ← transpose _ _ _ (by omega), fullA N (N+m) (by omega)] at eq
  omega

private theorem one_term (N d i : Nat) (hi : 0 < i) :
    d / i * (N+1) ≤ d * (N / i + 1) := by
  calc
    _ ≤ d / i * (i * (N / i + 1)) :=
      Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ N hi)
    _ = d / i * i * (N / i + 1) := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self d i)

private theorem partial_estimate (N d m : Nat) :
    A d m * (N+1) ≤ d * (A N m + m) := by
  induction m with
  | zero => simp [A, total]
  | succ m ih =>
    rw [nextA, nextA, Nat.add_mul,
      show A N m + N / (m+1) + (m+1) = (A N m + m) + (N / (m+1) + 1) by omega,
      Nat.mul_add d]
    exact Nat.add_le_add ih (one_term N d _ (by omega))

theorem harmonic_estimate (N d m : Nat) :
    2 * (A d m * (N+1)) ≤ d * (E N + N + m*m + 2*m) := by
  calc
    _ ≤ 2 * (d * (A N m + m)) := Nat.mul_le_mul_left _ (partial_estimate N d m)
    _ = d * (2 * A N m + 2*m) := by rw [Nat.mul_left_comm, Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_left d (Nat.add_le_add_right (square_corner N m) _)

theorem slope {N n a b t : Nat} (x : Block N n a b t) :
    W n a b * E N ≤ T b * N := by
  obtain ⟨_,⟨r,_,hN⟩,hy⟩ := x
  rw [hy, Nat.mul_left_comm, hN, Nat.mul_add (T b)]
  omega

/-- Natural-number version of floor((m²+2m-2H)/(2H-1-z)), with H=A(d,m)/d
and z=T/W. The proof below shows the numerator is nonnegative at any hit. -/
def bound (w v d m : Nat) : Nat :=
  (d*w*(m*m + 2*m) - 2*w*A d m) / (2*w*A d m - d*(w+v))

private theorem solve (N w v d m : Nat) (he : w * E N ≤ v * N)
    (hp : d * (w+v) < 2 * w * A d m) : N ≤ bound w v d m := by
  have main : (2*w*A d m)*N + 2*w*A d m ≤ d*(w+v)*N + d*w*(m*m + 2*m) := by
    calc
      _ = w * (2 * (A d m * (N+1))) := by grind
      _ ≤ w * (d * (E N + N + m*m + 2*m)) :=
        Nat.mul_le_mul_left _ (harmonic_estimate N d m)
      _ = d * (w * E N) + (d*w*N + d*w*(m*m + 2*m)) := by grind
      _ ≤ d * (v * N) + (d*w*N + d*w*(m*m + 2*m)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _
      _ = _ := by grind
  have order := Nat.mul_le_mul_right N (Nat.le_of_lt hp)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*w*A d m - d*(w+v))).mpr
  rw [Nat.mul_comm N, Nat.sub_mul]
  omega

theorem harmonic_cutoff {N n a b : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (red : Nat.Coprime a b) (x : Hit N n a b) (d m : Nat)
    (hp : d * (W n a b + T b) < 2 * W n a b * A d m) :
    N ≤ bound (W n a b) (T b) d m := by
  obtain ⟨_, xt⟩ := (inversion hn ha hb red).mp x
  exact solve N _ _ d m (slope xt) hp

def H : Nat → Rat
| 0 => 0
| m+1 => H m + 1 / ((m+1 : Nat) : Rat)

def fac : Nat → Nat
| 0 => 1
| m+1 => (m+1) * fac m

theorem fac_pos (m : Nat) : 0 < fac m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (by omega : 0 < m+1) ih

theorem fac_multiple {m i : Nat} (hi : 0 < i) (him : i ≤ m) : i ∣ fac m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [fac]
    by_cases h : i = m+1
    · rw [h]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

theorem exact_H (d m : Nat) (h : ∀ i, 0 < i → i ≤ m → i ∣ d) :
    (A d m : Rat) = (d : Rat) * H m := by
  induction m with
  | zero => rw [H, Rat.mul_zero]; rfl
  | succ m ih =>
    have aux (i : Nat) (hi : 0 < i) (hd : i ∣ d) :
        ((d / i : Nat) : Rat) = (d : Rat) * (1 / (i : Rat)) := by
      have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr hi)
      have ee : ((d / i : Nat) : Rat) * i = (d : Rat) * (1 / i) * i := by
        rw [← Rat.natCast_mul, Nat.div_mul_cancel hd, Rat.mul_assoc, Rat.div_mul_cancel nz,
          Rat.mul_one]
      have k := congrArg (fun x : Rat => x / i) ee
      simpa only [Rat.mul_div_cancel nz] using k
    rw [nextA, H, Rat.natCast_add, Rat.mul_add, ih (by grind), aux _ (by omega) (h _ (by omega) (by omega))]

theorem fac_H (m : Nat) : (A (fac m) m : Rat) = (fac m : Rat) * H m :=
  exact_H _ _ (fun _ hi him => fac_multiple hi him)

private theorem band (d j i : Nat) (hj : 0 < j) (hi : i ≤ j) :
    A d j + i*(d/(j+j)) ≤ A d (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have cmp : d/(j+j) ≤ d/(j+i+1) := Nat.div_le_div_left (by omega) (by omega)
    rw [← Nat.add_assoc, nextA, Nat.succ_mul]
    specialize ih (by omega)
    omega

private theorem dyadic_H (d k : Nat) (h : ∀ i, 0 < i → i ≤ 2^k → i ∣ d) :
    (k+2)*d ≤ 2*A d (2^k) := by
  induction k with
  | zero => simp [A,total]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two] at h ⊢
    let j := 2^k
    have hj : 0 < j := Nat.pow_pos (by decide)
    have twice : j*(d/(j+j)) + j*(d/(j+j)) = d := by
      rw [← Nat.add_mul]
      exact Nat.mul_div_cancel' (h (j+j) (by omega) (by omega))
    have step := band d j j hj (by omega)
    specialize ih (by intros i hi le; exact h i hi (by omega))
    rw [show k+1+2 = k+2+1 by omega, Nat.succ_mul]
    change (k+2)*d ≤ 2*A d j at ih
    change (k+2)*d + d ≤ 2*A d (j+j)
    omega

theorem feasible (w v : Nat) (hw : 0 < w) :
    let m := 2^(v/w)
    fac m * (w+v) < 2 * w * A (fac m) m := by
  let k := v/w
  let m := 2^k
  let d := fac m
  have grow : (k+2)*d ≤ 2*A d m :=
    dyadic_H d k (fun _ hi him => fac_multiple hi him)
  have size : w+v < w*(k+2) := by
    have lt : v < w*(k+1) := Nat.lt_mul_div_succ v hw
    rw [Nat.mul_succ w (k+1)]
    omega
  calc
    d * (w+v) < d * (w*(k+2)) := Nat.mul_lt_mul_of_pos_left size (fac_pos m)
    _ = w * ((k+2)*d) := by grind
    _ ≤ w * (2*A d m) := Nat.mul_le_mul_left _ grow
    _ = 2 * w * A d m := by grind

/-- Reference list only. An explicit, coarse feasible m avoids any search
for parameters. Neither factorial nor filtering from zero is recommended
for large inputs. -/
def referenceList (n a b : Nat) : List Nat :=
  let w := W n a b
  let v := T b
  let m := 2^(v/w)
  (List.range (bound w v (fac m) m + 1)).filter (fun N => decide (Hit N n a b))

theorem mem_referenceList {N n a b : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (red : Nat.Coprime a b) : N ∈ referenceList n a b ↔ Hit N n a b := by
  have lower := W_lower (n:=n) b ha
  have pos := feasible (W n a b) (T b) (by omega)
  simp only [referenceList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun x =>
    ⟨Nat.lt_succ_of_le (harmonic_cutoff hn ha hb red x _ _ pos), x⟩⟩

#print axioms square_corner
#print axioms hyperbola
#print axioms harmonic_estimate
#print axioms slope
#print axioms harmonic_cutoff
#print axioms fac_H
#print axioms feasible
#print axioms mem_referenceList

end LatticeFiltration.TiedRoots
