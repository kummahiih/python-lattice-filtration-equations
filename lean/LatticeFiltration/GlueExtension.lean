import Std.Tactic

/-! CCXVI. Integer numerator coordinates in a fixed basis of the block sum.
The actual enlargement is represented by d times its elements. No
metric or number field is assumed; the linear isomorphism is supplied.
-/
namespace LatticeFiltration.GlueExtension

abbrev Vec (n : Nat) := Fin n → Int

def add (x y : Vec n) : Vec n := fun i => x i + y i
def scale (a : Int) (x : Vec n) : Vec n := fun i => a * x i

/-- Two numerator vectors represent the same coset modulo d. -/
def Congruent (d : Int) (x y : Vec n) : Prop :=
  ∃ z, x = add y (scale d z)

def congruence (n : Nat) (d : Int) : Setoid (Vec n) where
  r := Congruent d
  iseqv := ⟨
    fun x => ⟨fun _ => 0, by funext i; simp [add, scale]⟩,
    by
      intro x y ⟨z, h⟩
      refine ⟨scale (-1) z, ?_⟩
      funext i
      have e := congrFun h i
      simp only [add, scale] at e ⊢
      grind,
    by
      intro x y w ⟨z, h⟩ ⟨v, g⟩
      refine ⟨add v z, ?_⟩
      funext i
      have e := congrFun h i
      have f := congrFun g i
      simp only [add, scale] at e f ⊢
      grind⟩

abbrev Residue (n : Nat) (d : Int) := Quotient (congruence n d)
def residue (d : Int) (x : Vec n) : Residue n d := Quotient.mk _ x

/-- The submodule dL between dM and M, in coordinates of M.
Closure under addition and integer multiplication and containment of
all d-multiples are explicit. -/
structure Numerators (n : Nat) (d : Int) where
  mem : Vec n → Prop
  add_mem : ∀ x y, mem x → mem y → mem (add x y)
  scale_mem : ∀ a x, mem x → mem (scale a x)
  multiples : ∀ x, mem (scale d x)

def glue (H : Numerators n d) (q : Residue n d) : Prop :=
  ∃ x, H.mem x ∧ residue d x = q

/-- Membership of the embedded quotient reconstructs the numerator,
not merely its order. -/
theorem glue_preimage (H : Numerators n d) (x : Vec n) :
    glue H (residue d x) ↔ H.mem x := by
  constructor
  · rintro ⟨y, hy, e⟩
    have hc : Congruent d x y := Quotient.exact e.symm
    obtain ⟨z, rfl⟩ := hc
    exact H.add_mem _ _ hy (H.multiples z)
  · intro hx
    exact ⟨x, hx, rfl⟩

structure LinearIso (n : Nat) where
  toFun : Vec n → Vec n
  invFun : Vec n → Vec n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (add x y) = add (toFun x) (toFun y)
  map_scale : ∀ a x, toFun (scale a x) = scale a (toFun x)

theorem congruent_iff (f : LinearIso n) (d : Int) (x y : Vec n) :
    Congruent d (f.toFun x) (f.toFun y) ↔ Congruent d x y := by
  constructor
  · rintro ⟨z, h⟩
    refine ⟨f.invFun z, ?_⟩
    have h := congrArg f.invFun h
    rw [← f.right_inv z, ← f.map_scale, ← f.map_add, f.left_inv, f.left_inv] at h
    exact h
  · rintro ⟨z, rfl⟩
    exact ⟨f.toFun z, by rw [f.map_add, f.map_scale]⟩

def induced (f : LinearIso n) (d : Int) : Residue n d → Residue n d :=
  Quotient.lift (fun x => residue d (f.toFun x))
    (fun x y h => Quotient.sound ((congruent_iff f d x y).mpr h))

theorem induced_injective (f : LinearIso n) (d : Int) :
    ∀ q r, induced f d q = induced f d r → q = r := by
  intro q r
  induction q using Quotient.inductionOn with
  | _ x =>
    induction r using Quotient.inductionOn with
    | _ y =>
      intro e
      exact Quotient.sound ((congruent_iff f d x y).mp (Quotient.exact e))

theorem induced_surjective (f : LinearIso n) (d : Int) :
    ∀ q, ∃ r, induced f d r = q := by
  intro q
  induction q using Quotient.inductionOn with
  | _ y =>
    exact ⟨residue d (f.invFun y), congrArg (residue d) (f.right_inv y)⟩

/-- Inclusion, separately from equality, is already detected by glue. -/
theorem preservation_iff (f : LinearIso n) (H K : Numerators n d) :
    (∀ x, H.mem x → K.mem (f.toFun x)) ↔
      (∀ q, glue H q → glue K (induced f d q)) := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact ⟨f.toFun x, h x hx, rfl⟩
  · intro h x hx
    exact (glue_preimage K _).mp (h (residue d x) ((glue_preimage H x).mpr hx))

/-- Transport onto the target is equivalent to equality of the embedded
glue groups under the induced bijection. -/
theorem transport_iff (f : LinearIso n) (H K : Numerators n d) :
    (∀ x, H.mem x ↔ K.mem (f.toFun x)) ↔
      (∀ q, glue H q ↔ glue K (induced f d q)) := by
  constructor
  · intro h q
    induction q using Quotient.inductionOn with
    | _ x =>
      exact (glue_preimage H x).trans ((h x).trans (glue_preimage K _).symm)
  · intro h x
    exact (glue_preimage H x).symm.trans ((h (residue d x)).trans (glue_preimage K _))

theorem onto_iff (f : LinearIso n) (H K : Numerators n d) :
    (∀ y, K.mem y ↔ ∃ x, H.mem x ∧ f.toFun x = y) ↔
      (∀ q, glue K q ↔ ∃ p, glue H p ∧ induced f d p = q) := by
  have a : (∀ y, K.mem y ↔ ∃ x, H.mem x ∧ f.toFun x = y) ↔
      (∀ x, H.mem x ↔ K.mem (f.toFun x)) := by
    constructor
    · intro h x
      constructor
      · intro hx
        exact (h _).mpr ⟨x, hx, rfl⟩
      · intro hy
        obtain ⟨z, hz, e⟩ := (h _).mp hy
        have eq := congrArg f.invFun e
        rw [f.left_inv, f.left_inv] at eq
        rwa [eq] at hz
    · intro h y
      constructor
      · intro hy
        refine ⟨f.invFun y, (h _).mpr ?_, f.right_inv y⟩
        rwa [f.right_inv]
      · rintro ⟨x, hx, rfl⟩
        exact (h _).mp hx
  rw [a, transport_iff]
  constructor
  · intro h q
    constructor
    · intro hq
      obtain ⟨p, rfl⟩ := induced_surjective f d q
      exact ⟨p, (h p).mpr hq, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (h p).mp hp
  · intro h p
    constructor
    · intro hp
      exact (h _).mpr ⟨p, hp, rfl⟩
    · intro hp
      obtain ⟨r, hr, e⟩ := (h _).mp hp
      rwa [induced_injective f d r p e] at hr

/-- Clearing by a further nonzero factor scales both numerator lattices.
Cancellation is proved coordinate by coordinate. -/
theorem scale_injective (k : Int) (hk : k ≠ 0) (x y : Vec n)
    (h : scale k x = scale k y) : x = y := by
  funext i
  have e := congrFun h i
  simp only [scale] at e
  exact Int.eq_of_mul_eq_mul_left hk e

theorem rescale_congruent (k d : Int) (hk : k ≠ 0) (x y : Vec n) :
    Congruent (k*d) (scale k x) (scale k y) ↔ Congruent d x y := by
  have e (z : Vec n) : add (scale k y) (scale (k*d) z) =
      scale k (add y (scale d z)) := by
    funext i
    simp [add, scale, Int.mul_add, Int.mul_assoc]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨z, scale_injective k hk _ _ (h.trans (e z))⟩
  · rintro ⟨z, h⟩
    exact ⟨z, (congrArg (scale k) h).trans (e z).symm⟩

/-- Coordinate remainders completely determine the quotient class. -/
theorem congruent_remainder (d : Int) (x y : Vec n) :
    Congruent d x y ↔ ∀ i, x i % d = y i % d := by
  constructor
  · rintro ⟨z, rfl⟩ i
    simp [add, scale, Int.add_emod, Int.mul_emod_right]
  · intro h
    have e (i : Fin n) : d ∣ x i - y i :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h i))
    refine ⟨fun i => Classical.choose (e i), ?_⟩
    funext i
    have hi := Classical.choose_spec (e i)
    simp only [add, scale]
    omega

/-- The quotient operations are well-defined, not supplied by an
abstract finite-group homomorphism hypothesis. -/
def residueAdd (d : Int) (q r : Residue n d) : Residue n d :=
  Quotient.liftOn₂ q r (fun x y => residue d (add x y)) (by
    intro x y u v hx hy
    apply Quotient.sound
    apply (congruent_remainder d _ _).mpr
    intro i
    change (x i + y i) % d = (u i + v i) % d
    rw [Int.add_emod (x i) (y i), Int.add_emod (u i) (v i),
        (congruent_remainder d x u).mp hx i,
        (congruent_remainder d y v).mp hy i])

def residueScale (d a : Int) (q : Residue n d) : Residue n d :=
  Quotient.liftOn q (fun x => residue d (scale a x)) (by
    intro x y h
    apply Quotient.sound
    apply (congruent_remainder d _ _).mpr
    intro i
    change (a * x i) % d = (a * y i) % d
    rw [Int.mul_emod a (x i), Int.mul_emod a (y i),
        (congruent_remainder d x y).mp h i])

theorem glue_zero (H : Numerators n d) :
    glue H (residue d (fun _ => 0)) := by
  apply (glue_preimage H _).mpr
  have h := H.multiples (fun _ => 0)
  have e : scale d (fun _ : Fin n => 0) = (fun _ => 0) := by
    funext i
    simp [scale]
  rwa [e] at h

theorem glue_add (H : Numerators n d) (q r : Residue n d)
    (hq : glue H q) (hr : glue H r) : glue H (residueAdd d q r) := by
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨y, hy, rfl⟩ := hr
  exact ⟨add x y, H.add_mem x y hx hy, rfl⟩

theorem glue_scale (H : Numerators n d) (a : Int) (q : Residue n d)
    (hq : glue H q) : glue H (residueScale d a q) := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact ⟨scale a x, H.scale_mem a x hx, rfl⟩

theorem induced_add (f : LinearIso n) (d : Int) (q r : Residue n d) :
    induced f d (residueAdd d q r) =
      residueAdd d (induced f d q) (induced f d r) := by
  induction q using Quotient.inductionOn with
  | _ x =>
    induction r using Quotient.inductionOn with
    | _ y => exact congrArg (residue d) (f.map_add x y)

theorem induced_scale (f : LinearIso n) (d a : Int) (q : Residue n d) :
    induced f d (residueScale d a q) = residueScale d a (induced f d q) := by
  induction q using Quotient.inductionOn with
  | _ x => exact congrArg (residue d) (f.map_scale a x)

/-- A rational stage is entered after clearing denominators. A class
lying in both images has a representative in their intersection.
The stage predicate need not itself contain all denominator multiples. -/
theorem stage_intersection (H : Numerators n d) (S : Vec n → Prop)
    (q : Residue n d) :
    (glue H q ∧ ∃ x, S x ∧ residue d x = q) ↔
      ∃ x, H.mem x ∧ S x ∧ residue d x = q := by
  constructor
  · rintro ⟨h, x, hx, rfl⟩
    exact ⟨x, (glue_preimage H x).mp h, hx, rfl⟩
  · rintro ⟨x, hx, hs, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, x, hs, rfl⟩

/-- A positive denominator gives a representative in the finite box
0,...,d-1 in every coordinate. -/
theorem bounded_representative (d : Int) (hd : 0 < d) (q : Residue n d) :
    ∃ x : Vec n, (∀ i, 0 ≤ x i ∧ x i < d) ∧ residue d x = q := by
  induction q using Quotient.inductionOn with
  | _ y =>
    refine ⟨fun i => y i % d, fun i => ⟨Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ hd⟩, ?_⟩
    exact Quotient.sound ((congruent_remainder d _ _).mpr (fun i => Int.emod_emod _ _))

theorem bounded_unique (d : Int) (x y : Vec n)
    (hx : ∀ i, 0 ≤ x i ∧ x i < d) (hy : ∀ i, 0 ≤ y i ∧ y i < d)
    (h : residue d x = residue d y) : x = y := by
  funext i
  have e := (congruent_remainder d x y).mp (Quotient.exact h) i
  rw [Int.emod_eq_of_lt (hx i).1 (hx i).2,
      Int.emod_eq_of_lt (hy i).1 (hy i).2] at e
  exact e

/-- Multiply representatives into a larger quotient, without losing
any class of the original quotient. -/
def rescaleResidue (k d : Int) (q : Residue n d) : Residue n (k*d) :=
  Quotient.liftOn q (fun x => residue (k*d) (scale k x)) (by
    intro x y h
    rcases (show Congruent d x y from h) with ⟨z, rfl⟩
    apply Quotient.sound
    refine ⟨z, ?_⟩
    funext i
    simp [add, scale, Int.mul_add, Int.mul_assoc])

theorem rescale_residue_injective (k d : Int) (hk : k ≠ 0)
    (q r : Residue n d) (h : rescaleResidue k d q = rescaleResidue k d r) :
    q = r := by
  induction q using Quotient.inductionOn with
  | _ x =>
    induction r using Quotient.inductionOn with
    | _ y => exact Quotient.sound ((rescale_congruent k d hk x y).mp (Quotient.exact h))

/-- The numerators at a multiplied denominator are exactly the scaled old
numerators. No new quotient elements appear. -/
def rescaled (H : Numerators n d) (k : Int) : Numerators n (k*d) where
  mem y := ∃ x, H.mem x ∧ y = scale k x
  add_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨add x y, H.add_mem x y hx hy, ?_⟩
    funext i
    simp [add, scale, Int.mul_add]
  scale_mem := by
    rintro a _ ⟨x, hx, rfl⟩
    refine ⟨scale a x, H.scale_mem a x hx, ?_⟩
    funext i
    simp [scale, Int.mul_left_comm]
  multiples := by
    intro x
    exact ⟨scale d x, H.multiples x, by funext i; simp [scale, Int.mul_assoc]⟩

theorem rescaled_mem_iff (H : Numerators n d) (k : Int) (hk : k ≠ 0) (x : Vec n) :
    (rescaled H k).mem (scale k x) ↔ H.mem x := by
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [scale_injective k hk x y e]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem rescaled_glue_image (H : Numerators n d) (k : Int)
    (q : Residue n (k*d)) :
    glue (rescaled H k) q ↔ ∃ r, glue H r ∧ rescaleResidue k d r = q := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨residue d x, ⟨x, hx, rfl⟩, h⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨scale k x, ⟨x, hx, rfl⟩, h⟩

theorem denominator_invariance (f : LinearIso n) (H K : Numerators n d)
    (k : Int) (hk : k ≠ 0) :
    (∀ q, glue H q ↔ glue K (induced f d q)) ↔
      (∀ q, glue (rescaled H k) q ↔ glue (rescaled K k) (induced f (k*d) q)) := by
  rw [← transport_iff, ← transport_iff]
  constructor
  · intro h y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f.toFun x, (h x).mp hx, f.map_scale k x⟩
    · rintro ⟨z, hz, e⟩
      refine ⟨f.invFun z, (h _).mpr ?_, ?_⟩
      · rwa [f.right_inv]
      · have he := congrArg f.invFun e
        rw [← f.right_inv z, ← f.map_scale, f.left_inv, f.left_inv] at he
        exact he
  · intro h x
    have hx := h (scale k x)
    rw [f.map_scale, rescaled_mem_iff H k hk, rescaled_mem_iff K k hk] at hx
    exact hx

/-- Finite inclusion plus equal cardinality suffices; equal cardinality
alone is not a transport test. Lists must have no repetitions. -/
theorem equal_card_inclusion {A : Type} (xs ys : List A) (nd : xs.Nodup)
    (sub : xs ⊆ ys) (len : xs.length = ys.length) : ys ⊆ xs := by
  classical
  intro y hy
  by_cases hn : y ∈ xs
  · exact hn
  exfalso
  have hd : (y :: xs).Nodup := List.nodup_cons.mpr ⟨hn, nd⟩
  have hs : y :: xs ⊆ ys := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact sub hx
  have h := hd.length_le_of_subset hs
  simp only [List.length_cons] at h
  omega

end LatticeFiltration.GlueExtension
