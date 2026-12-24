import DeterminantAlternation

/-!
CCXV. Work in integral coordinates of the proposed full section.
The two inputs are subgroups, possibly overlapping. Rational spanning
is supplied in denominator-cleared form. The determinant is the existing
Laplace determinant, with rows and columns both in reverse chart order.
-/
namespace LatticeFiltration.FullSections

open GeneralHermite DeterminantAlternation

variable {n : Nat}

def plus (x y : Vec n) := submul n x (-1) y
def times (a : Int) (x : Vec n) := submul n (zero n) (-a) x

private theorem distribute (x y z w : Vec n) (k : Int) :
    submul n (plus x y) k (plus z w) =
      plus (submul n x k z) (submul n y k w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · exact ih x.1 y.1 z.1 w.1
    · change (x.2 - (-1)*y.2) - k*(z.2 - (-1)*w.2) =
        (x.2-k*z.2) - (-1)*(y.2-k*w.2)
      grind

def generated (A B : Subgroup n) : Subgroup n where
  mem x := ∃ a b, A.mem a ∧ B.mem b ∧ x = plus a b
  zero_mem := ⟨_, _, A.zero_mem, B.zero_mem, (submul_zero_right n _ (-1)).symm⟩
  closed := by
    rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩ k
    exact ⟨_, _, A.closed a c ha hc k, B.closed b d hb hd k, distribute a b c d k⟩

def saturation (L : Subgroup n) (x : Vec n) : Prop :=
  ∃ k : Int, 0 < k ∧ L.mem (times k x)

/-- x = a/p + b/q, with integral numerators in the two subgroups. -/
def rationalSum (A B : Subgroup n) (x : Vec n) : Prop :=
  ∃ (p q : Int) (a b : Vec n), 0 < p ∧ 0 < q ∧ A.mem a ∧ B.mem b ∧
    times (p*q) x = plus (times q a) (times p b)

private theorem rescale (k : Int) (x a b : Vec n)
    (h : times k x = plus a b) :
    times (k*k) x = plus (times k a) (times k b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · exact ih x.1 a.1 b.1 (congrArg Prod.fst h)
    · have he := congrArg Prod.snd h
      change 0 - (-k)*x.2 = a.2 - (-1)*b.2 at he
      change 0 - (-(k*k))*x.2 = (0 - (-k)*a.2) - (-1)*(0 - (-k)*b.2)
      grind

theorem saturation_iff (A B : Subgroup n) (x : Vec n) :
    saturation (generated A B) x ↔ rationalSum A B x := by
  constructor
  · rintro ⟨k,hk,a,b,ha,hb,h⟩
    exact ⟨k,k,a,b,hk,hk,ha,hb,rescale k x a b h⟩
  · rintro ⟨p,q,a,b,hp,hq,ha,hb,h⟩
    exact ⟨p*q,Int.mul_pos hp hq,_,_,A.closed _ _ A.zero_mem ha (-q),
      B.closed _ _ B.zero_mem hb (-p),h⟩

/- The determinant of mixed pairings is linear in a row. -/
variable {I : Type}

private theorem choose_mix (f g : I → List I → Int) (a : Int) (is : List I) :
    chooseSum (fun i js => f i js + a * g i js) is =
      chooseSum f is + a * chooseSum g is := by
  induction is generalizing f g with
  | nil => simp [chooseSum]
  | cons i is ih =>
    simp only [chooseSum]
    rw [ih (fun j js => f j (i::js)) (fun j js => g j (i::js))]
    grind

private theorem row_mix (pre post : List (I → Int)) (x y : I → Int)
    (a : Int) (cols : List I) :
    detRows (pre ++ (fun i => x i + a*y i) :: post) cols =
      detRows (pre ++ x::post) cols + a * detRows (pre ++ y::post) cols := by
  induction pre generalizing cols with
  | nil =>
    simp only [List.nil_append, detRows]
    rw [← choose_mix]
    apply choose_congr
    intro i js
    grind
  | cons r rs ih =>
    simp only [List.cons_append, detRows]
    rw [← choose_mix]
    apply choose_congr
    intro i js
    rw [ih]
    grind

/-- Columns of a chart, evaluated by f. The last pivot comes first. -/
def frame {V : Type} : {d : Nat} → Chart d → (Vec d → V) → List V
  | 0, .empty, _ => []
  | _+1, .step H b a, f => f (b,a) :: frame H (fun x => f (x,0))

def axes {V : Type} : (d : Nat) → (Vec d → V) → List V
  | 0, _ => []
  | d+1, f => f (zero d,1) :: axes d (fun x => f (x,0))

/-- Row linearity in coordinates, peeling off the last coordinate. -/
def LinearRows : (d : Nat) → (Vec d → I → Int) → Prop
  | 0, f => ∀ i, f () i = 0
  | d+1, f => LinearRows d (fun x => f (x,0)) ∧
      ∀ b a i, f (b,a) i = f (b,0) i + a * f (zero d,1) i

private theorem dependent_row (f : Vec n → I → Int) (hf : LinearRows n f)
    (b : Vec n) (pre mid : List (I → Int)) (cols : List I) :
    detRows (pre ++ f b :: (mid ++ axes n f)) cols = 0 := by
  induction n generalizing pre mid with
  | zero =>
    have h := row_mix pre (mid ++ axes 0 f) (f b) (f b) 1 cols
    have e : (fun i => f b i + 1 * f b i) = f b := by
      funext i
      cases b
      simp [show f () i = 0 from hf i]
    rw [e] at h
    omega
  | succ n ih =>
    obtain ⟨b,a⟩ := b
    rw [LinearRows] at hf
    rw [axes, show f (b,a) = _ from funext (hf.2 b a), row_mix, det_repeated_row]
    rw [Int.mul_zero, Int.add_zero]
    have h := ih (fun x => f (x,0)) hf.1 b pre (mid ++ [f (zero n,1)])
    simpa only [List.append_assoc, List.singleton_append] using h

/-- Changing only the row frame multiplies by the Hermite pivot product.
The off-diagonal part of each new row lies in the span of the later rows. -/
theorem frame_det (H : Chart n) (hn : Normal H) (f : Vec n → I → Int)
    (hf : LinearRows n f) (pre : List (I → Int)) (cols : List I) :
    detRows (pre ++ frame H f) cols =
      (pivotProduct H : Int) * detRows (pre ++ axes n f) cols := by
  induction H generalizing pre with
  | empty => simp [frame, axes, pivotProduct]
  | @step n H b a ih =>
    rw [Normal] at hn
    rw [LinearRows] at hf
    have h := ih hn.1 (fun x => f (x,0)) hf.1 (pre ++ [f (b,a)])
    simp only [List.append_assoc, List.singleton_append] at h
    have ha : (a.toNat : Int) = a := by omega
    have dep := dependent_row _ hf.1 b pre [] cols
    simp only [List.nil_append] at dep
    rw [frame, h, show f (b,a) = _ from funext (hf.2 b a), row_mix,
      dep, axes, pivotProduct, Int.natCast_mul, ha]
    grind

private theorem frame_map (H : Chart n) (f : Vec n → I) {V : Type} (g : I → V) :
    (frame H f).map g = frame H (fun x => g (f x)) := by
  induction H with
  | empty => rfl
  | step H b a ih => rw [frame, List.map_cons, ih, frame]

private theorem axes_map (f : Vec n → I) {V : Type} (g : I → V) :
    (axes n f).map g = axes n (fun x => g (f x)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [axes, List.map_cons, ih, axes]

private theorem frame_length (H : Chart n) (f : Vec n → I) :
    (frame H f).length = n := by
  induction H with
  | empty => rfl
  | step H b a ih => rw [frame, List.length_cons, ih]

private theorem axes_length (f : Vec n → I) : (axes n f).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [axes, List.length_cons, ih]

/-- Only minors one entry shorter than the input contribute. -/
private theorem choose_minor_congr {V : Type} (xs : List V) (f g : V → List V → Int)
    (h : ∀ (x : V) (zs : List V), zs.length + 1 = xs.length → f x zs = g x zs) :
    chooseSum f xs = chooseSum g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [chooseSum, h x xs rfl]
    congr 1
    apply ih
    intro y zs hz
    exact h y (x::zs) (by simp only [List.length_cons, hz])

private theorem choose_zero {V : Type} (xs : List V) :
    chooseSum (fun _ _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [chooseSum, ih, Int.sub_zero]

/-- Row and column selections are independent, including their signs. -/
private theorem choose_exchange {V : Type} (xs ys : List V) (w z : V → Int)
    (f : List V → List V → Int) :
    chooseSum (fun x us => w x * chooseSum (fun y vs => z y * f us vs) ys) xs =
    chooseSum (fun y vs => z y * chooseSum (fun x us => w x * f us vs) xs) ys := by
  induction xs generalizing f with
  | nil => simp only [chooseSum, Int.mul_zero, choose_zero]
  | cons x xs ih =>
    simp only [chooseSum, Int.mul_sub, choose_sub]
    rw [ih (fun us vs => f (x::us) vs), ← choose_scale]
    congr 1
    apply choose_congr
    intro y vs
    ac_rfl

/-- Expand along the first column by interchanging the two signed selections
in the off-diagonal terms of the first-row expansion. -/
theorem first_column {V : Type} (G : V → V → Int) (xs : List V) (y : V) (ys : List V)
    (hlen : xs.length = ys.length + 1) :
    detRows (xs.map G) (y::ys) =
      chooseSum (fun x us => G x y * detRows (us.map G) ys) xs := by
  induction xs generalizing ys with
  | nil => simp at hlen
  | cons x xs ih =>
    simp only [List.map_cons, detRows, chooseSum]
    congr 1
    calc
      _ = chooseSum (fun b vs => G x b *
          chooseSum (fun a us => G a y * detRows (us.map G) vs) xs) ys := by
        apply choose_minor_congr
        intro b vs hv
        rw [ih vs (by simp only [List.length_cons] at hlen; omega)]
      _ = _ := choose_exchange ys xs (G x) (fun a => G a y)
        (fun vs us => detRows (us.map G) vs)

/-- Transposition of a mixed Gram determinant for a symmetric pairing. -/
theorem mixed_symm {V : Type} (G : V → V → Int) (sym : ∀ x y, G x y = G y x)
    (xs ys : List V) (hlen : xs.length = ys.length) :
    detRows (xs.map G) ys = detRows (ys.map G) xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    change chooseSum (fun y vs => G x y * detRows (xs.map G) vs) ys =
      detRows (ys.map G) (x::xs)
    rw [first_column G ys x xs (by simpa using hlen.symm)]
    apply choose_minor_congr
    intro y vs hv
    rw [sym x y, ih vs (by simp only [List.length_cons] at hlen; omega)]


/-- The Gram determinant is evaluated on actual columns. -/
def gram (G : Vec n → Vec n → Int) (xs : List (Vec n)) :=
  detRows (xs.map G) xs

theorem gram_index (H : Chart n) (hn : Normal H) (G : Vec n → Vec n → Int)
    (sym : ∀ x y, G x y = G y x) (lin : LinearRows n G) :
    gram G (frame H id) = ((labels H).length : Int)^2 * gram G (axes n id) := by
  have oneSide (ys : List (Vec n)) :
      detRows ((frame H id).map G) ys =
        (pivotProduct H : Int) * detRows ((axes n id).map G) ys := by
    rw [frame_map, axes_map]
    exact frame_det H hn G lin [] ys
  unfold gram
  rw [quotient_count, oneSide, mixed_symm G sym (axes n id) (frame H id)
    (by rw [axes_length, frame_length]), oneSide]
  grind

/-- Inside coordinates of the full section, spanning supplies the finite
transversal. Its cardinality is the index whose square occurs in the Gram
identity. No invertibility or positivity of the pairing is needed here. -/
theorem section_index (A B : Subgroup n) (span : ∀ x, rationalSum A B x)
    (G : Vec n → Vec n → Int) (sym : ∀ x y, G x y = G y x) (lin : LinearRows n G) :
    ∃ H : Chart n, Normal H ∧ (∀ x, (generated A B).mem x ↔ spans H x) ∧
      (labels H).Nodup ∧
      (∀ x, ∃ r, r ∈ labels H ∧ (generated A B).mem (submul n x 1 r)) ∧
      (∀ r s, r ∈ labels H → s ∈ labels H →
        (generated A B).mem (submul n r 1 s) → r=s) ∧
      gram G (frame H id) = ((labels H).length : Int)^2 * gram G (axes n id) := by
  have full : Full (generated A B) := fun x => (saturation_iff A B x).mpr (span x)
  obtain ⟨H,hn,bridge,nd,_,cover,uniq⟩ := finite_transversal _ full
  exact ⟨H,hn,bridge,nd,cover,uniq,gram_index H hn G sym lin⟩

/-- D(meet) times D(generated) is at most D(left) times D(right).
This geometric bound is an input. All four determinants can be cleared
with the same positive denominator. -/
theorem strengthened_bound (i meet join raw left right : Int)
    (index : raw = i^2 * join) (projection : meet * raw ≤ left * right) :
    i^2 * (meet * join) ≤ left * right := by
  rw [index, ← Int.mul_assoc, Int.mul_comm meet, Int.mul_assoc] at projection
  exact projection

/-- A sharp strict cutoff for the product of two normalized costs.
The same positive scale is used for all costs. -/
theorem near_optimal (i scale pair endpoints : Int)
    (hi : 0 < i) (hs : 0 < scale) (minimal : scale ≤ endpoints)
    (bound : i^2 * endpoints ≤ pair) (close : pair < 4 * scale) : i = 1 := by
  by_cases h : i = 1
  · exact h
  have h2 : 2 ≤ i := by omega
  have h4 : 4 ≤ i^2 := by
    rw [Int.pow_succ, Int.pow_one]
    have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ i by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_right h4 (show 0 ≤ endpoints by omega)
  omega

end LatticeFiltration.FullSections
