import LatticeFiltration.NeuralPruning

/-!
Chapter CCXXVIII, orthogonal outputs. The spectral input for an
orthogonal layer is a first-moment identity on its deleted blocks.
We derive both trace bounds from the spectral sums. For the gap
test we also use the Schur comparison for the increment, the trace
of the inverse subblock and the corresponding rival increment.
These matrix identities and the realization of extremal families
are supplied by the chapter.
-/
namespace LatticeFiltration.NeuralOrthogonal
open Lean.Grind Std LatticeFiltration.NeuralPruning

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {ι : Type}

/-- Weighted tangent inequality for a positive spectrum. -/
theorem tangent (t : R) (m : List (Mode R)) (pos : ∀ x ∈ m, 0 < x.value ∧ 0 ≤ x.mass) :
    2*t*energy m ≤ t^2*inverse m + forward m := by
  induction m with
  | nil => simp [energy,inverse,forward]; grind
  | cons x xs ih =>
    obtain ⟨px,nx⟩ := pos x (by simp)
    have tail := ih (fun y hy => pos y (by simp [hy]))
    have head : 2*t*x.mass ≤ t^2*(x.mass/x.value)+x.value*x.mass := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right px).mp
      have := OrderedRing.mul_nonneg nx
        (show 0 ≤ (t-x.value)^2 from OrderedRing.sq_nonneg)
      have eq : x.mass/x.value*x.value = x.mass := Field.div_mul_cancel (by grind)
      have e : t^2*(x.mass/x.value)*x.value = t^2*x.mass := by
        rw [Semiring.mul_assoc,eq]
      grind
    simp only [energy,inverse,forward,List.map_cons,List.sum_cons] at tail ⊢
    grind

variable {a b h K : R} {X Y : List ι}

/-- The chord coefficient for a unit diagonal is bounded by the
Kantorovich factor even when K is only a cap on b/a. -/
theorem chord_factor (la : a ≤ 1) (hb : 1 ≤ b) (hK : 1 ≤ K)
    (cap : b ≤ a*K) (E : 4*K*h = (K+1)^2) : a+b-1 ≤ a*b*h := by
  have x := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ K-1 by grind)
  have slack := OrderedRing.mul_nonneg (show 0 ≤ a*K-b by grind)
    (show 0 ≤ b*K-a by grind)
  have sq := OrderedRing.mul_nonneg (show 0 ≤ K by grind)
    (show 0 ≤ (a+b-2)^2 from OrderedRing.sq_nonneg)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 4*K by grind)).mp
  rw [show 4*K*(a*b*h) = a*b*(4*K*h) by grind,E]
  grind

/-- Orthogonal output columns give tr(V Q Vᵀ) = tr(V Vᵀ) on each
deleted block because every diagonal entry of Q is one. -/
def Orthogonal (M : Layer X a b) : Prop :=
  ∀ Y, Y.Sublist X → forward (M.block Y) = energy (M.block Y)

theorem block_bounds (M : Layer X a b) (orth : Orthogonal M) (sub : Y.Sublist X)
    (hK : 1 ≤ K) (cap : b ≤ a*K) (E : 4*K*h = (K+1)^2) :
    total M.score Y ≤ M.loss Y ∧ M.loss Y ≤ h*total M.score Y := by
  have band := M.band Y sub
  have pa := M.pos
  have hb := M.high
  have low := tangent 1 (M.block Y) (by
    intro x hx
    obtain ⟨m,l,_⟩ := band x hx
    exact ⟨by grind,m⟩)
  obtain ⟨n,left,_,up⟩ := spectral_bounds pa band
  rw [orth Y sub,M.mass Y sub] at low up
  rw [M.mass Y sub] at left
  have p := OrderedRing.mul_nonneg (le_of_lt pa) n
  have factor := OrderedRing.mul_le_mul_of_nonneg_right
    (chord_factor M.low hb hK cap E) (show 0 ≤ total M.score Y by grind)
  unfold Layer.loss
  refine ⟨by grind,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (OrderedRing.mul_pos pa
    (show 0 < b by grind))).mp
  grind

theorem all_budgets (M : Layer X a b) (orth : Orthogonal M)
    (sorted : X.Pairwise (fun i j => M.scale i ≤ M.scale j)) (sub : Y.Sublist X)
    (hK : 1 ≤ K) (cap : b ≤ a*K) (E : 4*K*h = (K+1)^2) :
    M.loss (X.take Y.length) ≤ h^2*M.loss Y := by
  have pa := M.pos
  have hb := M.high
  have prod := OrderedRing.mul_pos pa (show 0 < b by grind)
  have coeff := chord_factor M.low hb hK cap E
  have hp : 0 ≤ h := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left prod).mp
    grind
  have right := sum_compare M.scale M.score 1 h Y (by
    intro i hi
    have mem := sub.subset hi
    have c := chord pa (M.coord i)
    have v : inverse (M.coord i).modes ≤ h := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left prod).mp
      grind
    have z := OrderedRing.mul_le_mul_of_nonneg_left v (M.nonneg i mem)
    have u := (price_bounds (M.edge i mem)).2
    grind)
  have pre : (X.take Y.length).Sublist X := List.take_sublist _ _
  have left := sum_compare M.score M.scale 1 1 (X.take Y.length) (by
    intro i hi
    have := (price_bounds (M.edge i (pre.subset hi))).1
    grind)
  have best := prefix_min M.scale sorted sub
  have u := (block_bounds M orth pre hK cap E).2
  have v := (block_bounds M orth sub hK cap E).1
  have r := OrderedRing.mul_le_mul_of_nonneg_left v hp
  have q := OrderedRing.mul_le_mul_of_nonneg_left
    (show total M.score (X.take Y.length) ≤ h*M.loss Y by grind) hp
  grind

/-- Denominator-cleared g ≥ g⋆(K). -/
def Threshold (K g : R) : Prop := 4*(K^2+K+1)^3 ≤ 27*K^2*(K+1)^2*g

private theorem threshold_iff {k x g : R} (pk : 0 < k) (eq : k*x = k^2+k+1) :
    Threshold k g ↔ 4*x^3 ≤ 27*(x+1)*g := by
  have p := OrderedRing.mul_pos (OrderedRing.sq_pos (show k ≠ 0 by grind)) pk
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_left p]
  unfold Threshold
  rw [show k^2*k*(4*x^3) = 4*(k*x)^3 by grind,eq,
    show k^2*k*(27*(x+1)*g) = 27*k^2*(k*x+k)*g by grind,eq]
  grind

/-- Monotonicity of the threshold on the admissible condition range. -/
theorem threshold_mono {k g : R} (hk : 1 ≤ k) (le : k ≤ K)
    (bound : Threshold K g) : Threshold k g := by
  let x := (k^2+k+1)/k
  let y := (K^2+K+1)/K
  have xe : k*x = k^2+k+1 := by rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel (by grind)
  have ye : K*y = K^2+K+1 := by rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel (by grind)
  have pk : 0 < k := by grind
  have pK : 0 < K := by grind
  have px : 0 < x := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left pk).mp
    rw [xe]
    have : 0 ≤ k^2 := OrderedRing.sq_nonneg
    grind
  have order : x ≤ y := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (OrderedRing.mul_pos pk pK)).mp
    rw [show k*K*x = K*(k*x) by grind, xe, Semiring.mul_assoc,ye]
    have z := OrderedRing.mul_nonneg (show 0 ≤ k-1 by grind) (show 0 ≤ K by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ K-k by grind) (show 0 ≤ k*K-1 by grind)
    grind
  have prod := OrderedRing.mul_pos px (show 0 < y by grind)
  have sx : 0 ≤ x^2 := OrderedRing.sq_nonneg
  have sy : 0 ≤ y^2 := OrderedRing.sq_nonneg
  have sq := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ x+y by grind)
  have p := OrderedRing.mul_nonneg (le_of_lt prod) (show 0 ≤ y^2-x^2 by grind)
  have q := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ x^2+x*y+y^2 by grind)
  have h := (threshold_iff pK ye).mp bound
  have u := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ x+1 by grind)
  apply (threshold_iff pk xe).mpr
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < y+1 by grind)).mp
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The nonnegative factor vanishes at 3k(k+1)u = 2(k²+k+1). -/
theorem cubic_identity (A B u : R) :
    4*A^3-27*B^2*(A*u^2-B*u^3) = (2*A-3*B*u)^2*(A+3*B*u) := by grind

theorem cubic_bound {k g u : R} (hk : 1 ≤ k) (hu : 0 ≤ u) (bound : Threshold k g) :
    (k^2+k+1)*u^2-k*(k+1)*u^3 ≤ g := by
  have sq : 0 ≤ k^2 := OrderedRing.sq_nonneg
  have pk := OrderedRing.mul_pos (show 0 < k by grind) (show 0 < k+1 by grind)
  have pu := OrderedRing.mul_nonneg (le_of_lt pk) hu
  have rem := OrderedRing.mul_nonneg
    (show 0 ≤ (2*(k^2+k+1)-3*(k*(k+1))*u)^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ (k^2+k+1)+3*(k*(k+1))*u by grind)
  rw [← cubic_identity] at rem
  have z := OrderedRing.sq_pos (show k*(k+1) ≠ 0 by grind)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 27*(k*(k+1))^2 by grind)).mp
  unfold Threshold at bound
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Change from the actual endpoints to k=b/a and u=1/b. -/
theorem cubic_change {k u : R} (ratio : a*k = b) (recip : b*u = 1)
    (coef : a*b*h = a+b-1) :
    (a+b)*h-1 = a*b*((k^2+k+1)*u^2-k*(k+1)*u^3) := by
  have inv : a*(k*u) = 1 := by rw [← Semiring.mul_assoc,ratio,recip]
  have e : h = k*u+u-k*u*u := by
    have := congrArg (fun t => t*(k*u*u)) coef
    grind
  rw [e]
  grind

/-- Sufficient scalar inequality for every spectral band subject to
the cap K. Here h is the sharper (a+b-1)/(ab), called h₀ in the text. -/
theorem threshold_bound {g : R} (ha : 0 < a) (la : a ≤ 1) (hb : 1 ≤ b)
    (cap : b ≤ a*K) (coef : a*b*h = a+b-1) (bound : Threshold K g) :
    (a+b)*h-1 ≤ a*b*g := by
  let k := b/a
  let u := 1/b
  have pk : a*k = b := by rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel (by grind)
  have pu : b*u = 1 := by rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel (by grind)
  have hk : 1 ≤ k := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ha).mp
    rw [pk]
    grind
  have le : k ≤ K := (Field.IsOrdered.mul_le_mul_iff_of_pos_left ha).mp (by rw [pk]; exact cap)
  have hu : 0 ≤ u := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < b by grind)).mp
    rw [pu]
    grind
  rw [cubic_change pk pu coef]
  exact OrderedRing.mul_le_mul_of_nonneg_left (cubic_bound hk hu (threshold_mono hk le bound))
    (OrderedRing.mul_nonneg (le_of_lt ha) (by grind))

/-- The arithmetic-harmonic estimate for the eigenvalues of N_AA. -/
theorem harmonic {m : List (Mode R)} (hp : 0 < h)
    (pos : ∀ x ∈ m, 0 < x.value ∧ 0 ≤ x.mass) (trace : forward m ≤ h*energy m) :
    energy m ≤ h*inverse m := by
  have := tangent h m pos
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
  grind

/-- Exact optimality against a rival R. The weights on m are
multiplicities, so energy m is the number of exchanged coordinates.
The hypothesis on the selected increment is the trace inequality
after applying the Schur identity and the spectral chord to N².
The rival increment uses the monotone inverse diagonals on X. -/
theorem exact_at_gap {g lossS lossX lossR : R} {m : List (Mode R)}
    (ha : 0 < a) (la : a ≤ 1) (hb : 1 ≤ b)
    (cap : b ≤ a*K) (coef : a*b*h = a+b-1) (bound : Threshold K g)
    (pos : ∀ x ∈ m, 0 < x.value ∧ 0 ≤ x.mass) (trace : forward m ≤ h*energy m)
    (selected : a*b*(lossS-lossX) + inverse m ≤ (a+b)*energy m)
    (rival : g*energy m ≤ h*(lossR-lossX)) :
    lossS ≤ lossR := by
  have ab := OrderedRing.mul_pos ha (show 0 < b by grind)
  have hp : 0 < h := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left ab).mp
    rw [coef]
    grind
  have nn : 0 ≤ energy m := by
    unfold energy
    clear trace selected rival
    induction m with
    | nil => simp
    | cons x xs ih =>
      have t := (pos x (by simp)).2
      have u := ih (fun y hy => pos y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons]
      grind
  have t := harmonic hp pos trace
  have x := OrderedRing.mul_le_mul_of_nonneg_left selected (le_of_lt hp)
  have y := OrderedRing.mul_le_mul_of_nonneg_left rival (le_of_lt ab)
  have z := OrderedRing.mul_le_mul_of_nonneg_right
    (threshold_bound ha la hb cap coef bound) nn
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (OrderedRing.mul_pos ab hp)).mp
  grind


/-- The formal test for the two-pair example. For every purported
factor C below h² one can choose positive η and g-1 in the allowed
range so that the displayed losses contradict it. -/
theorem pair_sharp {C : R} (hh : 1 ≤ h) (nn : 0 ≤ C) (small : C < h^2) :
    ∃ η g : R, 0 < η ∧ η < 1 ∧ 1 < g ∧
      ∀ p q : R, p = η+h → q*h = η+g → C*q < p := by
  let η := (h^2-C)/(4*h^2)
  have pd : 0 < 4*h^2 := by grind
  have eq : η*(4*h^2) = h^2-C := Field.div_mul_cancel (by grind)
  have p : 0 < η := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pd).mp
    rw [eq]
    grind
  have l : η < 1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pd).mp
    rw [eq]
    grind
  refine ⟨η,1+η,p,l,by grind,?_⟩
  intro x y pe qe
  have one := OrderedRing.mul_pos p (show 0 < h by grind)
  have cmp := OrderedRing.mul_lt_mul_of_pos_left small p
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < h by grind)).mp
  rw [Semiring.mul_assoc,qe,pe]
  grind

/-- The optimal reciprocal endpoint belongs to the admissible interval.
The final identity states that its cubic value equals g⋆(K). -/
theorem peak (hK : 1 ≤ K) :
    ∃ u : R, 0 < u ∧ u ≤ 1 ∧ 1 ≤ K*u ∧
      3*(K*(K+1))*u = 2*(K^2+K+1) ∧
      4*(K^2+K+1)^3 = 27*K^2*(K+1)^2*((K^2+K+1)*u^2-K*(K+1)*u^3) := by
  let u := 2*(K^2+K+1)/(3*(K*(K+1)))
  have pk := OrderedRing.mul_pos (show 0 < K by grind) (show 0 < K+1 by grind)
  have pd : 0 < 3*(K*(K+1)) := by grind
  have p : 0 ≤ K^2 := OrderedRing.sq_nonneg
  have eq : u*(3*(K*(K+1))) = 2*(K^2+K+1) := Field.div_mul_cancel (by grind)
  have a : 0 < u := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pd).mp
    rw [eq]
    grind
  have b : u ≤ 1 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ K+2 by grind)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pd).mp
    rw [eq]
    grind
  have c : 1 ≤ K*u := by
    have := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ 2*K+1 by grind)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < 3*(K+1) by grind)).mp
    grind
  have e : 3*(K*(K+1))*u = 2*(K^2+K+1) := by grind
  refine ⟨u,a,b,c,e,?_⟩
  have identity := cubic_identity (K^2+K+1) (K*(K+1)) u
  rw [e] at identity
  grind

/-- Exact scalar maximization on 1/K ≤ u ≤ 1. -/
theorem threshold_iff_cubic {g : R} (hK : 1 ≤ K) :
    Threshold K g ↔ ∀ u : R, 0 < u → u ≤ 1 → 1 ≤ K*u →
      (K^2+K+1)*u^2-K*(K+1)*u^3 ≤ g := by
  constructor
  · exact fun h _ hu _ _ => cubic_bound hK (le_of_lt hu) h
  · intro test
    obtain ⟨u,a,b,c,_,eq⟩ := peak hK
    have p := OrderedRing.mul_pos (show 0 < K by grind) (show 0 < K+1 by grind)
    have sq := OrderedRing.sq_pos (show K*(K+1) ≠ 0 by grind)
    unfold Threshold
    rw [eq]
    exact OrderedRing.mul_le_mul_of_nonneg_left (test u a b c) (by grind)

/-- Weighted trace of the square of the inverse. -/
def inverseSquare (m : List (Mode R)) : R :=
  (m.map fun x => x.mass / x.value^2).sum

/-- Apply the endpoint chord to the squared inverse on each mode. -/
theorem square_chord (ha : 0 < a) {m : List (Mode R)} (band : Band a b m) :
    a*b*inverseSquare m + energy m ≤ (a+b)*inverse m := by
  induction m with
  | nil => simp [inverseSquare,energy,inverse]; grind
  | cons x xs ih =>
    obtain ⟨nm,lo,hi⟩ := band x (by simp)
    have pv : 0 < x.value := by grind
    have d := OrderedRing.mul_nonneg (show 0 ≤ x.value-a by grind)
      (show 0 ≤ b-x.value by grind)
    have slack := OrderedRing.mul_nonneg d nm
    have sq := OrderedRing.sq_pos (show x.value ≠ 0 by grind)
    have p : x.mass/x.value*x.value = x.mass := Field.div_mul_cancel (by grind)
    have q : x.mass/x.value^2*x.value^2 = x.mass := Field.div_mul_cancel (by grind)
    have first : a*b*(x.mass/x.value^2)+x.mass ≤ (a+b)*(x.mass/x.value) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right sq).mp
      rw [show (a*b*(x.mass/x.value^2)+x.mass)*x.value^2 =
          a*b*(x.mass/x.value^2*x.value^2)+x.mass*x.value^2 by grind,q,
          show (a+b)*(x.mass/x.value)*x.value^2 =
          (a+b)*(x.mass/x.value*x.value)*x.value by grind,p]
      grind
    have tail := ih (fun y hy => band y (by simp [hy]))
    simp only [inverseSquare,inverse,energy,List.map_cons,List.sum_cons] at tail ⊢
    grind

/-- Apply exact_at_gap to compressed spectral data. In w the eigenvalues
are those of Q on S, with masses obtained from the positive test
N_AA⁻¹ extended by zero. Its trace and pairing with N are the two
identities below. The selected increment uses E² ≤ I. -/
theorem spectral_exact {g lossS lossX lossR : R} {m w : List (Mode R)}
    (ha : 0 < a) (la : a ≤ 1) (hb : 1 ≤ b)
    (cap : b ≤ a*K) (coef : a*b*h = a+b-1) (bound : Threshold K g)
    (pos : ∀ x ∈ m, 0 < x.value ∧ 0 ≤ x.mass) (trace : forward m ≤ h*energy m)
    (band : Band a b w) (mass : energy w = inverse m) (pair : inverse w = energy m)
    (selected : lossS-lossX ≤ inverseSquare w)
    (rival : g*energy m ≤ h*(lossR-lossX)) :
    lossS ≤ lossR := by
  have up := square_chord ha band
  rw [mass,pair] at up
  have cmp := OrderedRing.mul_le_mul_of_nonneg_left selected
    (OrderedRing.mul_nonneg (le_of_lt ha) (show 0 ≤ b by grind))
  exact exact_at_gap ha la hb cap coef bound pos trace (by grind) rival

/-- If the threshold fails there are legal endpoints for which the
scalar increment test is reversed. -/
theorem bad_endpoints {g : R} (hK : 1 ≤ K) (bad : ¬ Threshold K g) :
    ∃ a b h : R, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ a*K = b ∧ a*b*h = a+b-1 ∧
      a*b*g < (a+b)*h-1 := by
  obtain ⟨u,pu,hi,lo,_,eq⟩ := peak hK
  have large : g < (K^2+K+1)*u^2-K*(K+1)*u^3 := by
    by_cases test : (K^2+K+1)*u^2-K*(K+1)*u^3 ≤ g
    · have sq : 0 ≤ (K*(K+1))^2 := OrderedRing.sq_nonneg
      have := OrderedRing.mul_le_mul_of_nonneg_left test (show 0 ≤ 27*K^2*(K+1)^2 by grind)
      unfold Threshold at bad
      grind
    · grind
  let a := 1/(K*u)
  let b := 1/u
  have ae : a*(K*u) = 1 := Field.div_mul_cancel (by grind)
  have be : b*u = 1 := Field.div_mul_cancel (by grind)
  have pos : 0 < K*u := by grind
  have ha : 0 < a := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pos).mp
    rw [ae]; grind
  have la : a ≤ 1 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
    rw [ae]; grind
  have hb : 1 ≤ b := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pu).mp
    rw [be]; grind
  have pk : a*K = b := by
    have z : (a*K-b)*u = 0 := by grind
    exact AddCommGroup.sub_eq_zero_iff.mp ((Field.of_mul_eq_zero z).resolve_right (by grind))
  have ab := OrderedRing.mul_pos ha (show 0 < b by grind)
  let h := (a+b-1)/(a*b)
  have coef : a*b*h = a+b-1 := by
    rw [CommSemiring.mul_comm]
    exact Field.div_mul_cancel (by grind)
  refine ⟨a,b,h,ha,la,hb,pk,coef,?_⟩
  rw [cubic_change pk be coef]
  exact OrderedRing.mul_lt_mul_of_pos_left large ab

/-- Converse for any family realizing the stated increments at
arbitrarily small positive error. The last premise in the realization
data expresses the upper increment approached by the singleton and
block mean. The geometric existence of the family is external. -/
theorem threshold_necessary {g : R} (hK : 1 ≤ K) (bad : ¬ Threshold K g)
    (family : R → R → Prop)
    (realize : ∀ a b h : R, 0 < a → a ≤ 1 → 1 ≤ b → a*K = b → a*b*h = a+b-1 →
      a*b*g < (a+b)*h-1 → ∀ ε : R, 0 < ε →
      ∃ s r x : R, family s r ∧ h*(r-x) = g ∧ (a+b)*h-1 ≤ a*b*h*(s-x)+ε) :
    ∃ s r : R, family s r ∧ r < s := by
  obtain ⟨a,b,h,ha,la,hb,pk,coef,lt⟩ := bad_endpoints hK bad
  let ε := ((a+b)*h-1-a*b*g)/2
  have e : ε*2 = (a+b)*h-1-a*b*g := Field.div_mul_cancel (by grind)
  have pos : 0 < ε := by grind
  obtain ⟨s,r,x,f,eq,near⟩ := realize a b h ha la hb pk coef lt ε pos
  have rew : a*b*h*(r-x) = a*b*g := by rw [← eq]; grind
  refine ⟨s,r,f,?_⟩
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < a*b*h by grind)).mp
  grind

end LatticeFiltration.NeuralOrthogonal
