import GuardedTransformation
import WeightedFlagCertificate

/-! A finite integer-matrix bridge for guarded equality.
Python can supply exact cleared coefficient matrices. Lean checks the
matrix identities, proves their action on every integer vector, and
constructs the existing GuardedMap. Metric and canonical-stage claims
are deliberately outside this module. -/

namespace GuardedMatrixBridge

open GuardedTransformation
open OrthogonalComponents (sumTerms sumTerms_zero)
open WeightedFlagCertificate (dot dot_comm dot_combo dot_add_left combo)

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (m n : Nat) := Fin m → Fin n → Int

def nthOr {A : Type} (fallback : A) : List A → Nat → A
  | [], _ => fallback
  | a :: _, 0 => a
  | _ :: xs, k+1 => nthOr fallback xs k

/-- Literal matrices must have exactly the declared shape. The shape
proof prevents omitted entries from being silently treated as zeros. -/
def ofRows (m n : Nat) (rows : List (List Int))
    (_shape : rows.length = m ∧ rows.all (fun r => r.length == n) = true) :
    Mat m n :=
  fun i j => nthOr 0 (nthOr [] rows i.val) j.val

def act {m n : Nat} (a : Mat m n) (x : Vec n) : Vec m :=
  fun i => dot (List.finRange n) (a i) x

def mmul {m n k : Nat} (a : Mat m n) (b : Mat n k) : Mat m k :=
  fun i j => dot (List.finRange n) (a i) (fun l => b l j)

def scaleMat {m n : Nat} (d : Int) (a : Mat m n) : Mat m n :=
  fun i j => d * a i j

theorem sum_map {A B : Type} (f : A → B) (g : B → Int) (xs : List A) :
    sumTerms g (xs.map f) = sumTerms (fun i => g (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, sumTerms, ih]

/-- Matrix multiplication is composition on *all* coefficient vectors,
not just a finite collection of sampled integer vectors. -/
theorem act_mul {m n k : Nat} (a : Mat m n) (b : Mat n k) (x : Vec k) :
    act (mmul a b) x = act a (act b x) := by
  funext i
  let s := (List.finRange n).map (fun j => (a i j, b j))
  have hr : mmul a b i = combo s := by
    funext j
    simp only [mmul, dot, combo, s, sum_map]
  change dot (List.finRange k) (mmul a b i) x =
    dot (List.finRange n) (a i) (act b x)
  rw [hr, dot_comm (List.finRange k) (combo s) x, dot_combo]
  simp only [s, sum_map, dot_comm (List.finRange k) x, act, dot]

theorem act_congr {m n : Nat} (a b : Mat m n)
    (h : ∀ i j, a i j = b i j) (x : Vec n) : act a x = act b x := by
  have he : a = b := by
    funext i j
    exact h i j
  rw [he]

theorem zero_input {m n : Nat} (a : Mat m n) :
    act a (fun _ => 0) = (fun _ => 0) := by
  funext i
  change sumTerms (fun j => a i j * 0) (List.finRange n) = 0
  apply sumTerms_zero
  intro j _
  exact Int.mul_zero _

theorem zero_product_action {m n k : Nat} (a : Mat m n) (b : Mat n k)
    (h : ∀ i j, mmul a b i j = 0) (x : Vec k) :
    act a (act b x) = (fun _ => 0) := by
  rw [← act_mul]
  funext i
  change sumTerms (fun j => mmul a b i j * x j) (List.finRange k) = 0
  apply sumTerms_zero
  intro j _
  rw [h i j, Int.zero_mul]

/-- The factor equation R = E + H B independently proves agreement
on the entire detector kernel, without assuming kernel coverage from
an unverified rank computation. R and E are both in the same cleared
integer units. -/
def factorMap {m n k : Nat} (r e : Mat m n) (b : Mat k n) (h : Mat m k)
    (factor : ∀ i j, r i j = e i j + mmul h b i j) :
    GuardedMap (Vec n) (Vec m) where
  reference := act r
  replacement := act e
  guard := fun x => act b x = (fun _ => 0)
  agreement := by
    intro x hx
    have hf : ∀ y, act r y =
        (fun i => act e y i + act h (act b y) i) := by
      intro y
      funext i
      have hr : r i = (fun j => e i j + mmul h b i j) :=
        funext (factor i)
      change dot (List.finRange n) (r i) y =
        dot (List.finRange n) (e i) y + act h (act b y) i
      rw [hr, dot_add_left]
      have hp := congrFun (act_mul h b y) i
      change dot (List.finRange n) (mmul h b i) y =
        act h (act b y) i at hp
      rw [hp]
    have hn : ∀ y : Vec m, (fun i => y i + act h (fun _ => 0) i) = y := by
      intro y
      rw [zero_input]
      funext i
      exact Int.add_zero _
    exact (factor_agreement (act e) (act r) (act b) (fun _ => 0)
      (fun y z i => y i + act h z i) hn hf x hx).symm

end GuardedMatrixBridge
