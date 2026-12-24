import Std.Tactic

/-! DSP V. Rewriting by superposition. All coefficients in the first
section are relative to a basis of the endpoint grid. -/
namespace LatticeFiltration.AdditiveRewrites

variable {I : Type}

def scale (d : Nat) (x : I → Int) : I → Int := fun i => d * x i

def plus (x y : I → Int) : I → Int := fun i => x i + y i

/-- If J contains d times the whole group, it suffices to span modulo
each factor in any supplied product for d, repetitions allowed.
In the intended application J is the sum of the route domains. -/
theorem span_test (J : (I → Int) → Prop)
    (add : ∀ x y, J x → J y → J (plus x y))
    (mul : ∀ d x, J x → J (scale d x))
    (factors : List Nat) (bound : ∀ x, J (scale factors.prod x)) :
    (∀ x, J x) ↔
      ∀ p ∈ factors, ∀ x, ∃ y z, J y ∧ x = plus y (scale p z) := by
  constructor
  · intro h p _ x
    refine ⟨x, fun _ => 0, h x, ?_⟩
    funext i
    simp [plus, scale]
  · induction factors with
    | nil =>
      intro _ x
      have e : scale 1 x = x := by funext i; simp [scale]
      rw [← e]
      exact bound x
    | cons p ps ih =>
      intro covers
      apply ih _ (fun q h => covers q (List.mem_cons_of_mem _ h))
      intro x
      obtain ⟨y,z,hy,rfl⟩ := covers p (by simp) x
      have h := add _ _ (mul ps.prod y hy) (bound z)
      have equality : scale ps.prod (plus y (scale p z)) =
          plus (scale ps.prod y) (scale (p::ps).prod z) := by
        funext i
        simp only [scale, plus, List.prod_cons, Int.natCast_mul]
        grind
      rwa [equality]

/- Product coordinates K can index (route, state component).
A single integer section for the whole grid follows from pointwise
existence, provided the good product tuples form a subgroup and
recombination is linear. -/
variable {K : Type}

def lin (a : Int) (x y : I → Int) : I → Int := fun i => a * x i + y i

def Linear (f : (I → Int) → (K → Int)) : Prop :=
  ∀ a x y, f (lin a x y) = lin a (f x) (f y)

private theorem zero_image {f : (I → Int) → (K → Int)} (hf : Linear f) :
    f (fun _ => 0) = fun _ => 0 := by
  have eq := hf 1 (fun _ => 0) (fun _ => 0)
  rw [show lin 1 (fun _ : I => 0) (fun _ => 0) = (fun _ => 0) by
        funext i; simp [lin]] at eq
  funext i
  have e := congrFun eq i
  simp only [lin, Int.one_mul] at e
  omega

theorem uniform_lift (good : (K → Int) → Prop)
    (zero : good (fun _ => 0))
    (closed : ∀ a x y, good x → good y → good (lin a x y))
    (join : (K → Int) → (I → Int)) (hj : Linear join)
    (cover : ∀ x, ∃ y, good y ∧ join y = x)
    (n : Nat) (f : (Fin n → Int) → (I → Int)) (hf : Linear f) :
    ∃ g : (Fin n → Int) → (K → Int), Linear g ∧ ∀ x, good (g x) ∧ join (g x) = f x := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro a x y
      funext i
      simp [lin]
    · intro x
      refine ⟨zero, ?_⟩
      rw [show x = (fun _ => 0) by funext i; exact Fin.elim0 i]
      exact (zero_image hj).trans (zero_image hf).symm
  | succ n ih =>
    let e : Fin (n+1) → Int := Fin.cases 1 (fun _ => 0)
    let up (x : Fin n → Int) : Fin (n+1) → Int := Fin.cases 0 x
    let tail (x : Fin (n+1) → Int) := fun i : Fin n => x i.succ
    have hu : Linear up := by
      intro a x y
      funext i
      cases i using Fin.cases <;> simp [up, lin]
    obtain ⟨g,hg,h⟩ := ih (fun x => f (up x))
      (fun a x y => (congrArg f (hu a x y)).trans (hf a (up x) (up y)))
    obtain ⟨b,hb,eq⟩ := cover (f e)
    refine ⟨fun x => lin (x 0) b (g (tail x)), ?_, ?_⟩
    · intro a x y
      dsimp only
      rw [show tail (lin a x y) = lin a (tail x) (tail y) by rfl, hg a]
      funext i
      simp only [lin]
      grind
    · intro x
      refine ⟨closed _ _ _ hb (h (tail x)).1, ?_⟩
      rw [hj, eq, (h (tail x)).2, ← hf]
      apply congrArg f
      funext i
      cases i using Fin.cases <;> simp [lin, e, up, tail]

/-- Two route domains of index two. -/
abbrev Point := Int × Int

def left (x : Point) : Prop := 2 ∣ x.1
def right (x : Point) : Prop := 2 ∣ x.2
def flip (x : Point) : Point := (x.2, x.1)
def combine (x y : Point) : Point := (x.1 + y.1, x.2 + y.2)

theorem split_exists (x : Point) :
    left (0,x.2) ∧ right (x.1,0) ∧ combine (0,x.2) (x.1,0) = x := by
  simp [left, right, combine]

theorem neither : ¬ left (1,1) ∧ ¬ right (1,1) := by unfold left right; decide

/-- Even a nonlinear choice of the first component cannot commute
with the swap update on the whole endpoint. -/
theorem no_clock_split (f g : Point → Point)
    (hf : ∀ x, left (f x)) (hg : ∀ x, right (g x))
    (total : ∀ x, combine (f x) (g x) = x)
    (clock : ∀ x, f (flip x) = flip (f x)) : False := by
  have a := hf (1,1)
  have b := hg (1,1)
  have c := congrArg Prod.snd (total (1,1))
  have d := congrArg Prod.fst (clock (1,1))
  simp only [left, right, combine, flip] at a b c d
  omega

section Saturation

variable {V X : Type} [Add X]

/-- Pointwise semantics of arbitrary nested rewrites in common coordinates.
An edge has the full endpoint guard. The two premises of a split
connect *the same* two implementations. -/
inductive Derives (edge : V → V → Prop) (grid : V → X → Prop) : V → V → X → Prop
  | stay {i x} : grid i x → Derives edge grid i i x
  | move {i j x} : edge i j → grid i x → grid j x → Derives edge grid i j x
  | serial {i j k x} : Derives edge grid i j x → Derives edge grid j k x →
      Derives edge grid i k x
  | split {i j x y} : Derives edge grid i j x → Derives edge grid i j y →
      Derives edge grid i j (x+y)

variable {edge : V → V → Prop} {grid : V → X → Prop}

theorem Derives.endpoints (add : ∀ i x y, grid i x → grid i y → grid i (x+y))
    {i j x} (d : Derives edge grid i j x) : grid i x ∧ grid j x := by
  induction d with
  | stay h => exact ⟨h,h⟩
  | move _ h k => exact ⟨h,k⟩
  | serial _ _ h k => exact ⟨h.1,k.2⟩
  | split _ _ h k => exact ⟨add _ _ _ h.1 k.1, add _ _ _ h.2 k.2⟩

/-- Upper bound for an independently supplied saturated table. The other
inclusion requires exhibited derivations for its entries. -/
theorem Derives.covered (table : V → V → X → Prop)
    (diag : ∀ i x, grid i x → table i i x)
    (direct : ∀ i j x, edge i j → grid i x → grid j x → table i j x)
    (chain : ∀ i j k x, table i j x → table j k x → table i k x)
    (sum : ∀ i j x y, table i j x → table i j y → table i j (x+y))
    {i j x} (d : Derives edge grid i j x) : table i j x := by
  induction d with
  | stay h => exact diag _ _ h
  | move e h k => exact direct _ _ _ e h k
  | serial _ _ h k => exact chain _ _ _ _ h k
  | split _ _ h k => exact sum _ _ _ _ h k

end Saturation

section Execution

variable {S X Y : Type} [Add S] [Add X] [Add Y]

/-- State just before reading input number n. -/
def state (step : S → X → S) (s : S) (x : Nat → X) : Nat → S
  | 0 => s
  | n+1 => step (state step s x n) (x n)

theorem split_state (step : S → X → S)
    (linear : ∀ s t x y, step (s+t) (x+y) = step s x + step t y)
    (s t : S) (x y : Nat → X) (n : Nat) :
    state step (s+t) (fun k => x k + y k) n =
      state step s x n + state step t y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [state, ih, linear]

theorem split_output (step : S → X → S) (read : S → X → Y)
    (linear : ∀ s t x y, step (s+t) (x+y) = step s x + step t y)
    (observe : ∀ s t x y, read (s+t) (x+y) = read s x + read t y)
    (s t : S) (x y : Nat → X) (n : Nat) :
    read (state step (s+t) (fun k => x k + y k) n) (x n + y n) =
      read (state step s x n) (x n) + read (state step t y n) (y n) := by
  rw [split_state step linear, observe]

end Execution
end LatticeFiltration.AdditiveRewrites
