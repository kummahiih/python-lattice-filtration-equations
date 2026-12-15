import Std

/-! CLXIII. Coordinate cancellation and certificates for shared step bounds.
The cycle proof uses signed integer weights. The span argument uses only
the closure laws of the preimages of the desired output balls. -/
namespace PathLattices

/-- The middle coordinates cancel even with different types at the ends. -/
theorem cancel {X Y Z U V W : Type} (f : X → Y) (g : Y → Z)
    (s : U → X) (b : V → Y) (inv : Y → V) (t : Z → W)
    (h : ∀ y, b (inv y) = y) :
    (t ∘ g ∘ b) ∘ (inv ∘ f ∘ s) = t ∘ g ∘ f ∘ s := by
  funext x
  simp [Function.comp, h]

variable {I : Type}

/-- An absent arc carries no witness. The two integers are length and cost. -/
inductive Walk (edge : I → I → Int → Prop) : I → I → Int → Int → Prop
  | empty (i) : Walk edge i i 0 0
  | step {i j k w n c} : edge i j w → Walk edge j k n c →
      Walk edge i k (n+1) (w+c)

/-- The upper step bound and cross-product inequalities imply a potential. -/
theorem potential {edge : I → I → Int → Prop} (a b : I → Int) (t : Int)
    (hcross : ∀ i j w, edge i j w → w ≤ b i + a j)
    (hstep : ∀ i, a i + b i ≤ t) (i j : I) (w : Int) (h : edge i j w) :
    a i + w ≤ t + a j := by
  have := hcross i j w h
  have := hstep i
  omega

theorem telescope {edge : I → I → Int → Prop} (a : I → Int) (t : Int)
    (h : ∀ i j w, edge i j w → a i + w ≤ t + a j)
    {i j : I} {n c : Int} (walk : Walk edge i j n c) :
    a i + c ≤ n*t + a j := by
  induction walk with
  | empty => simp
  | step e _ ih =>
    rw [Int.add_mul, Int.one_mul]
    have := h _ _ _ e
    omega

/-- A closed walk is a certificate valid against every proposed lattice. -/
theorem cycle_bound {edge : I → I → Int → Prop} (a b : I → Int) (t : Int)
    (hcross : ∀ i j w, edge i j w → w ≤ b i + a j)
    (hstep : ∀ i, a i + b i ≤ t)
    {i : I} {n c : Int} (walk : Walk edge i i n c) : c ≤ n*t := by
  have := telescope a t (potential a b t hcross hstep) walk
  omega

theorem two_paths (k a₁ a₂ b₁ b₂ t : Int) (h₁ : k ≤ b₁ + a₂)
    (h₂ : 0 ≤ b₂ + a₁) (f : a₁ + b₁ ≤ t) (g : a₂ + b₂ ≤ t) :
    (k+1)/2 ≤ t := by omega

variable {M : Type}

section
variable {R : Type} [Add M]

/-- Closure under addition and multiplication by local scalars. -/
inductive Span (mul : R → M → M) (gen : M → Prop) : M → Prop
  | ofGen {x} : gen x → Span mul gen x
  | add {x y} : Span mul gen x → Span mul gen y → Span mul gen (x+y)
  | scale (r : R) {x} : Span mul gen x → Span mul gen (mul r x)

/-- If every scaled image and the full auxiliary lattice pass the exit
tests, their span passes. The preimage closure assumptions are explicit. -/
theorem span_bound (mul : R → M → M) (incoming : I → M → Prop)
    (extra : M → Prop) (pass : I → M → Prop)
    (hcross : ∀ i j x, incoming j x → pass i x)
    (hfull : ∀ i x, extra x → pass i x)
    (hadd : ∀ i x y, pass i x → pass i y → pass i (x+y))
    (hscale : ∀ i r x, pass i x → pass i (mul r x))
    (i : I) {x : M}
    (hx : Span mul (fun y => extra y ∨ ∃ j, incoming j y) x) : pass i x := by
  induction hx with
  | ofGen h =>
    rcases h with e | ⟨j, h⟩
    · exact hfull i _ e
    · exact hcross i j _ h
  | add _ _ h g => exact hadd i _ _ h g
  | scale r _ h => exact hscale i r _ h

end

/-- Largest invariant subset of an ambient predicate. This is purely
set-theoretic. Full rank needs the feasibility hypothesis in the chapter. -/
def safe (ambient : M → Prop) (op : I → M → M) (x : M) : Prop :=
  ∀ word : List I, ambient (word.foldl (fun y i => op i y) x)

theorem safe_in (ambient : M → Prop) (op : I → M → M) {x : M}
    (h : safe ambient op x) : ambient x := h []

theorem safe_step (ambient : M → Prop) (op : I → M → M) {x : M}
    (h : safe ambient op x) (i : I) : safe ambient op (op i x) :=
  fun word => h (i :: word)

theorem safe_greatest (ambient : M → Prop) (op : I → M → M) (L : M → Prop)
    (hin : ∀ x, L x → ambient x) (hstable : ∀ i x, L x → L (op i x))
    (x : M) (hx : L x) : safe ambient op x := by
  intro word
  induction word generalizing x with
  | nil => exact hin x hx
  | cons i w ih => exact ih _ (hstable i _ hx)

end PathLattices
