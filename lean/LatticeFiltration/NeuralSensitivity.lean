import Std

/-!
Chapter CCXXVIII. The two Walsh spectra and the information available
to a selector. The constant characters have eigenvalues m and M
respectively (p and q in the chapter). Equal traces and
equal reciprocal traces give equal diagonals after Walsh conjugation.
The Walsh conjugation, symmetry action, and matrix estimates are inputs.
-/

namespace LatticeFiltration.NeuralSensitivity

open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Extreme eigenvalues and the common trace adjustment. -/
theorem parameters (K : R) (hk : 1 < K) :
    let m := 2/(K+1)
    let M := K*m
    let a := (1+M)/2
    let e := (4-a)/3
    0 < m ∧ m < e ∧ e < 1 ∧ 1 < a ∧ a < M ∧ m+M+a+2+3*e = 8 := by
  let m := 2/(K+1)
  have p : 0 < K+1 := by grind
  have eq : m * (K+1) = 2 := Field.div_mul_cancel (by grind)
  have lo : 0 < m := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp
    rw [eq]; grind
  have hi : m < 1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp
    rw [eq]; grind
  have ha : (1+K*m)/2*2 = 1+K*m := Field.div_mul_cancel (by grind)
  have he : (4-(1+K*m)/2)/3*3 = 4-(1+K*m)/2 := Field.div_mul_cancel (by grind)
  dsimp only
  unfold m at *
  grind

/-- Two triples with matching first and reciprocal moments. -/
theorem moment_match (a : R) (ha : 1 < a) :
    let z := (a+2)/(2*a+1)
    let x := a*z
    0 < z ∧ z < 1 ∧ 1 < x ∧ x < a ∧
    2*x+z = a+2 ∧ 2/x+1/z = 2+1/a := by
  let z := (a+2)/(2*a+1)
  have p : 0 < 2*a+1 := by grind
  have eq : z*(2*a+1) = a+2 := Field.div_mul_cancel (by grind)
  have pos : 0 < z := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp
    rw [eq]; grind
  have lt : z < 1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp
    rw [eq]; grind
  have pa : 0 < a := by grind
  have px := OrderedRing.mul_pos pa pos
  have high := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left pa).mpr lt
  have ex : 2/(a*z)*(a*z) = 2 := Field.div_mul_cancel (by grind)
  have ez : 1/z*z = 1 := Field.div_mul_cancel (by grind)
  have ea : 1/a*a = 1 := Field.div_mul_cancel (by grind)
  refine ⟨pos, lt, ?_, ?_, ?_, ?_⟩
  · change 1 < a*z
    grind
  · change a*z < a
    grind
  · change 2*(a*z)+z = a+2
    grind
  · change 2/(a*z)+1/z = 2+1/a
    have e : (2/(a*z)+1/z)*(a*z) = (2+1/a)*(a*z) := by grind
    have := (Field.of_mul_eq_zero
      (show (2/(a*z)+1/z-(2+1/a))*(a*z) = 0 by grind)).resolve_right
      (show a*z ≠ 0 by grind)
    grind

/-- The determinant gap survives matching both moments. -/
theorem determinant_gap (a : R) (ha : 1 < a) :
    let z := (a+2)/(2*a+1)
    let x := a*z
    (x^2*z-a)*(2*a+1)^3 = a*(a-1)^3*(a+1) ∧ a < x^2*z := by
  let z := (a+2)/(2*a+1)
  have p : 0 < 2*a+1 := by grind
  have eq : z*(2*a+1) = a+2 := Field.div_mul_cancel (by grind)
  have id : ((a*z)^2*z-a)*(2*a+1)^3 = a*(a-1)^3*(a+1) := by
    calc
      _ = a^2*(z*(2*a+1))^3 - a*(2*a+1)^3 := by grind
      _ = _ := by rw [eq]; grind
  have pos : 0 < a-1 := by grind
  have gap := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < a by grind)
    (OrderedRing.mul_pos (OrderedRing.mul_pos pos pos) pos)) (show 0 < a+1 by grind)
  have den : 0 < (2*a+1)^3 := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos p p) p
    grind
  refine ⟨id, ?_⟩
  change a < (a*z)^2*z
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right den).mp
  grind

/-- The two eight-term spectra have the same extreme eigenvalues,
trace and reciprocal trace. The second determinant is strictly larger,
and the ratio of losses on the constant characters is K. -/
theorem spectral_separation (K : R) (hk : 1 < K) :
    let m := 2/(K+1)
    let M := K*m
    let a := (1+M)/2
    let e := (4-a)/3
    let z := (a+2)/(2*a+1)
    let x := a*z
    0 < m ∧ m < e ∧ e < z ∧ z < 1 ∧ 1 < x ∧ x < a ∧ a < M ∧
    m+M+a+2+3*e = 8 ∧ M+m+2*x+z+3*e = 8 ∧
    1/m+1/M+1/a+2+3/e = 1/M+1/m+2/x+1/z+3/e ∧
    m*M*a*e^3 < M*m*x^2*z*e^3 ∧ 8/m = K*(8/M) := by
  intro m M a e z x
  obtain ⟨pm, me, _, ha, aM, trace⟩ := parameters K hk
  obtain ⟨_, z1, x1, xa, sum, inv⟩ := moment_match a ha
  have gap := (determinant_gap a ha).2
  have pe : 0 < e := by exact lt_trans pm me
  have pM : 0 < M := lt_trans (show 0 < a by grind) aM
  have ez : e < z := by
    have rel : z*(2*a+1) = a+2 := Field.div_mul_cancel (by grind)
    have eh : e*3 = 4-a := Field.div_mul_cancel (by grind)
    have sq := OrderedRing.mul_pos (show 0 < a-1 by grind) (show 0 < a-1 by grind)
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < 3*(2*a+1) by grind)).mp
    have val : e*(3*(2*a+1)) = (4-a)*(2*a+1) := by rw [← Semiring.mul_assoc, eh]
    grind
  refine ⟨pm, me, ez, z1, x1, xa, aM, trace, ?_, ?_, ?_, ?_⟩
  · change 2*x+z = a+2 at sum
    change m+M+a+2+3*e = 8 at trace
    grind
  · change 2/x+1/z = 2+1/a at inv
    grind
  · change a < x^2*z at gap
    have pos := OrderedRing.mul_pos (OrderedRing.mul_pos pm pM)
      (OrderedRing.mul_pos (OrderedRing.mul_pos pe pe) pe)
    have := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left pos).mpr gap
    grind
  · have em : 8/m*m = 8 := Field.div_mul_cancel (by grind)
    have eM : 8/M*M = 8 := Field.div_mul_cancel (by grind)
    have ratio : M = K*m := rfl
    have := (Field.of_mul_eq_zero
      (show (8/m - K*(8/M))*m = 0 by grind)).resolve_right (show m ≠ 0 by grind)
    grind

/-- At any price, a greatest minimizer in a transitive block is empty
or full. Pullback by every symmetry must preserve the set of winners. -/
theorem transitive_greatest {I G : Type} (act : G → I → I)
    (wins : (I → Prop) → Prop) (A : I → Prop)
    (transitive : ∀ i j, ∃ g, act g i = j)
    (invariant : ∀ g T, wins T → wins (fun i => T (act g i)))
    (winner : wins A) (greatest : ∀ T, wins T → ∀ i, T i → A i) :
    (∀ i, ¬ A i) ∨ ∀ i, A i := by
  by_cases h : ∃ j, A j
  · obtain ⟨j, hj⟩ := h
    right
    intro i
    obtain ⟨g, e⟩ := transitive i j
    exact greatest _ (invariant g _ winner) i (e.symm ▸ hj)
  · exact .inl fun i hi => h ⟨i, hi⟩

/-- W indexes relabelings, D the sets of eight deleted channels.
Energy is the quadratic form of Q on the deletion indicator. The
spectral estimate keeps the squared projection on the bad constant
character. The second inequality tests the inverse quadratic at
the indicator divided by q. -/
structure Blocks (W D : Type) (p q : R) where
  good : W → D
  bad : W → D
  permute : ∀ Y, ∃ w, bad w = Y
  loss : W → D → R
  energy : W → D → R
  overlap : D → D → R
  touches : ∀ w Y, Y ≠ good w → 0 < overlap Y (bad w)
  spectral : ∀ w Y, 8 * energy w Y + (q-p) * (overlap Y (bad w))^2 ≤ 64*q
  inverse : ∀ w Y, 16*q ≤ q^2 * loss w Y + energy w Y
  good_loss : ∀ w, loss w (good w) = 8/q
  bad_loss : ∀ w, loss w (bad w) = 8/p

variable {W D I : Type}

theorem Blocks.unique {p q : R} (f : Blocks W D p q) (pos : 0 < q)
    (gap : p < q) (w : W) (Y : D) (other : Y ≠ f.good w) :
    f.loss w (f.good w) < f.loss w Y := by
  have hit := f.touches w Y other
  have strict := OrderedRing.mul_pos (show 0 < q-p by grind) (OrderedRing.mul_pos hit hit)
  have energy := f.spectral w Y
  have inverse := f.inverse w Y
  have exactLoss : 8/q*q = 8 := Field.div_mul_cancel (by grind)
  rw [f.good_loss w]
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos pos pos)).mp
  rw [← Semiring.mul_assoc, exactLoss]
  grind

/-- The two single-edge blocks have equal size, so the first block
is the one with larger precision determinant. For each label I the
readings are its weight, input diagonal and individual score, using
the Walsh diagonal formulas. Every deterministic selector fails on
some relabeling, even when it also receives K. -/
theorem selector_separation [DecidableLT R] (K : R) (hk : 1 < K)
    (member : D → I → Bool) :
    let p := 2/(K+1)
    let q := K*p
    let u := (1+q)/2
    let v := (4-u)/3
    let z := (u+2)/(2*u+1)
    let x := u*z
    ∀ f : Blocks W D p q,
    let first := if p*q*u*v^3 < q*p*x^2*z*v^3 then f.good else f.bad
    let read := fun w i => if member (f.bad w) i then
      ((1 : R), (1/p+1/q+1/u+2+3/v)/8, 8/(p+q+u+2+3*v))
      else ((1 : R), (1/q+1/p+2/x+1/z+3/v)/8, 8/(q+p+2*x+z+3*v))
    (∀ w w', read w = read w') ∧
    (∀ w Y, Y ≠ first w → f.loss w (first w) < f.loss w Y) ∧
    ∀ choose : R → (I → R × R × R) → D, ∃ w,
      choose K (read w) = f.bad w ∧
      f.loss w (choose K (read w)) = K * f.loss w (first w) := by
  intro p q u v z x f first read
  obtain ⟨hp, pv, vz, z1, x1, xu, uq, trB, trA, inv, det, ratio⟩ := spectral_separation K hk
  have order : first = f.good := by
    change p*q*u*v^3 < q*p*x^2*z*v^3 at det
    simp only [first, det, ite_true]
  let common : I → R × R × R := fun _ => (1, (1/p+1/q+1/u+2+3/v)/8, 8/8)
  have fixed : ∀ w, read w = common := by
    intro w
    funext i
    unfold read common
    split
    · rw [trB]
    · rw [trA, ← inv]
  have pq : p < q := lt_trans pv (lt_trans vz (lt_trans z1 (lt_trans x1 (lt_trans xu uq))))
  rw [order]
  refine ⟨fun w w' => (fixed w).trans (fixed w').symm, f.unique (lt_trans hp pq) pq, ?_⟩
  intro choose
  obtain ⟨w, forced⟩ := f.permute (choose K common)
  refine ⟨w, by rw [fixed, forced], ?_⟩
  rw [fixed, ← forced, f.bad_loss, f.good_loss]
  exact ratio

end LatticeFiltration.NeuralSensitivity
