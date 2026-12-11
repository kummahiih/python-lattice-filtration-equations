import HermiteDeterminant
import RootMinorSupport

/-! Row linearity of the existing recursive Laplace determinant.
No determinant axioms or imported determinant identities are used.
The dimension is explicit and the row slot must be in range. -/

namespace DeterminantLinearity

open HermiteDeterminant
open OrthogonalComponents (sumTerms)

def rowAdd : List Int → List Int → List Int
  | [],_ => []
  | _,[] => []
  | x::xs,y::ys => (x+y)::rowAdd xs ys

@[simp] theorem rowAdd_nil_right (xs : List Int) : rowAdd xs []=[] := by
  cases xs <;> rfl

def rowScale (a : Int) (xs : List Int) : List Int :=
  xs.map (fun x => a*x)

theorem rowAdd_length (x y : List Int) (h : x.length=y.length) :
    (rowAdd x y).length=x.length := by
  induction x generalizing y with
  | nil => rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have he : xs.length=ys.length := by simpa using h
      simp only [rowAdd,List.length_cons,ih ys he]

theorem remove_add (j : Nat) (x y : List Int) :
    removeAt j (rowAdd x y)=rowAdd (removeAt j x) (removeAt j y) := by
  induction j generalizing x y with
  | zero => cases x <;> cases y <;> simp [rowAdd,removeAt]
  | succ j ih =>
    cases x <;> cases y <;> simp [rowAdd,removeAt,ih]

theorem remove_scale (j : Nat) (a : Int) (x : List Int) :
    removeAt j (rowScale a x)=rowScale a (removeAt j x) := by
  induction j generalizing x with
  | zero => cases x <;> rfl
  | succ j ih =>
    cases x with
    | nil => rfl
    | cons b bs =>
      change a*b::removeAt j (rowScale a bs)=a*b::rowScale a (removeAt j bs)
      rw [ih]

theorem drop_slot (j : Nat) (pre post : Matrix) (x : List Int) :
    dropColumn j (pre++x::post)=dropColumn j pre++removeAt j x::dropColumn j post := by
  simp [dropColumn,List.map_append]

theorem cofactor_row_add (f : Matrix → Int) (M : Matrix)
    (x y : List Int) (j : Nat) (s : Int) (h : x.length=y.length) :
    cofactorSum f M (rowAdd x y) j s =
      cofactorSum f M x j s+cofactorSum f M y j s := by
  induction x generalizing y j s with
  | nil => cases y with
    | nil => rfl
    | cons b ys => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have he : xs.length=ys.length := by simpa using h
      simp only [rowAdd,cofactorSum,ih ys (j+1) (-s) he,Int.mul_add,Int.add_mul]
      omega

theorem cofactor_row_scale (f : Matrix → Int) (M : Matrix)
    (x : List Int) (j : Nat) (s a : Int) :
    cofactorSum f M (rowScale a x) j s=a*cofactorSum f M x j s := by
  induction x generalizing j s with
  | nil => simp [rowScale,cofactorSum]
  | cons b xs ih =>
    change s*(a*b)*f (dropColumn j M)+cofactorSum f M (rowScale a xs) (j+1) (-s)=
      a*(s*b*f (dropColumn j M)+cofactorSum f M xs (j+1) (-s))
    rw [ih,Int.mul_add]
    have he : s*(a*b)*f (dropColumn j M)=a*(s*b*f (dropColumn j M)) := by ac_rfl
    rw [he]

/-- Linearity in all minors of the tail, regardless of the row
coefficients of the first row. -/
theorem cofactor_tail_add (f : Matrix → Int) (A B C : Matrix)
    (h : ∀ j, f (dropColumn j A)=f (dropColumn j B)+f (dropColumn j C))
    (x : List Int) (j : Nat) (s : Int) :
    cofactorSum f A x j s=cofactorSum f B x j s+cofactorSum f C x j s := by
  induction x generalizing j s with
  | nil => rfl
  | cons a xs ih =>
    simp only [cofactorSum,h,ih,Int.mul_add]
    omega

theorem cofactor_tail_scale (f : Matrix → Int) (A B : Matrix) (a : Int)
    (h : ∀ j, f (dropColumn j A)=a*f (dropColumn j B))
    (x : List Int) (j : Nat) (s : Int) :
    cofactorSum f A x j s=a*cofactorSum f B x j s := by
  induction x generalizing j s with
  | nil => simp [cofactorSum]
  | cons b xs ih =>
    simp only [cofactorSum,h,ih,Int.mul_add]
    have he : s*b*(a*f (dropColumn j B))=a*(s*b*f (dropColumn j B)) := by ac_rfl
    rw [he]

/-- Addition in an arbitrary specified row slot, for every square
dimension. The length equality ensures a genuine vector sum. -/
theorem determinant_row_add (n : Nat) (pre post : Matrix) (x y : List Int)
    (slot : pre.length≤n) (width : x.length=y.length) :
    determinant (n+1) (pre++rowAdd x y::post) =
      determinant (n+1) (pre++x::post)+determinant (n+1) (pre++y::post) := by
  induction n generalizing pre post x y with
  | zero =>
    cases pre with
    | nil => exact cofactor_row_add _ _ x y 0 1 width
    | cons r rs => simp at slot
  | succ n ih =>
    cases pre with
    | nil => exact cofactor_row_add _ _ x y 0 1 width
    | cons r rs =>
      change cofactorSum (determinant (n+1)) (rs++rowAdd x y::post) r 0 1 =
        cofactorSum (determinant (n+1)) (rs++x::post) r 0 1+
        cofactorSum (determinant (n+1)) (rs++y::post) r 0 1
      apply cofactor_tail_add
      intro j
      rw [drop_slot,drop_slot,drop_slot,remove_add]
      apply ih
      · simp [dropColumn]
        simp only [List.length_cons] at slot
        omega
      · -- Removing the same position from rows of equal length preserves width.
        clear ih slot
        induction j generalizing x y with
        | zero => cases x <;> cases y <;> simp_all [removeAt]
        | succ j ihj =>
          cases x <;> cases y <;> simp_all [removeAt] <;> exact ihj _ _ width

theorem determinant_row_scale (n : Nat) (pre post : Matrix) (x : List Int)
    (a : Int) (slot : pre.length≤n) :
    determinant (n+1) (pre++rowScale a x::post)=
      a*determinant (n+1) (pre++x::post) := by
  induction n generalizing pre post x with
  | zero =>
    cases pre with
    | nil => exact cofactor_row_scale _ _ x 0 1 a
    | cons r rs => simp at slot
  | succ n ih =>
    cases pre with
    | nil => exact cofactor_row_scale _ _ x 0 1 a
    | cons r rs =>
      change cofactorSum (determinant (n+1)) (rs++rowScale a x::post) r 0 1 =
        a*cofactorSum (determinant (n+1)) (rs++x::post) r 0 1
      apply cofactor_tail_scale
      intro j
      rw [drop_slot,drop_slot,remove_scale]
      apply ih
      simp [dropColumn]
      simp only [List.length_cons] at slot
      omega

theorem determinant_zero_row (n : Nat) (pre post : Matrix) (x : List Int)
    (slot : pre.length≤n) :
    determinant (n+1) (pre++rowScale 0 x::post)=0 := by
  rw [determinant_row_scale n pre post x 0 slot,Int.zero_mul]

/-- A finite linear combination of rows in a specified slot. All
summands have the same supplied width. -/
def rowSum (width : Nat) : List (List Int) → List Int
  | [] => List.replicate width 0
  | x::xs => rowAdd x (rowSum width xs)

theorem rowSum_length (width : Nat) (xs : List (List Int))
    (h : ∀ x, x∈xs → x.length=width) : (rowSum width xs).length=width := by
  induction xs with
  | nil => simp [rowSum]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    rw [rowSum,rowAdd_length _ _ (hx.trans ht.symm),hx]

theorem rowScale_zero (x : List Int) :
    rowScale 0 x=List.replicate x.length 0 := by
  induction x with
  | nil => rfl
  | cons x xs ih =>
    change 0*x::rowScale 0 xs=List.replicate (xs.length+1) 0
    rw [Int.zero_mul,ih,List.replicate_succ]

theorem determinant_row_sum (n width : Nat) (pre post : Matrix)
    (xs : List (List Int)) (slot : pre.length≤n)
    (h : ∀ x, x∈xs → x.length=width) :
    determinant (n+1) (pre++rowSum width xs::post)=
      sumTerms (fun x => determinant (n+1) (pre++x::post)) xs := by
  induction xs with
  | nil =>
    change determinant (n+1) (pre++List.replicate width 0::post)=0
    have he := rowScale_zero (List.replicate width (1 : Int))
    rw [List.length_replicate] at he
    rw [← he,determinant_zero_row n pre post _ slot]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := fun y hy => h y (List.mem_cons.mpr (Or.inr hy))
    change determinant (n+1) (pre++rowAdd x (rowSum width xs)::post)=
      determinant (n+1) (pre++x::post)+sumTerms (fun y => determinant (n+1) (pre++y::post)) xs
    rw [determinant_row_add n pre post _ _ slot (hx.trans (rowSum_length width xs ht).symm),ih ht]

/-- Zero-sum rows give a signed replacement equation directly in the
Laplace determinant. The contribution of other pivot rows is zero
when the repeated-row vanishing lemma is available. -/
theorem zero_sum_replacements (n width : Nat) (pre post : Matrix)
    (pivot : List Int) (outside : List (List Int)) (slot : pre.length≤n)
    (h : ∀ x, x∈outside → x.length=width)
    (relation : rowSum width outside=rowScale (-1) pivot) :
    sumTerms (fun x => determinant (n+1) (pre++x::post)) outside =
      -determinant (n+1) (pre++pivot::post) := by
  rw [← determinant_row_sum n width pre post outside slot h,relation,
    determinant_row_scale n pre post pivot (-1) slot]
  simp

theorem sum_append {I : Type} (f : I → Int) (xs ys : List I) :
    sumTerms f (xs++ys)=sumTerms f xs+sumTerms f ys := by
  induction xs with
  | nil => simp [sumTerms]
  | cons x xs ih =>
    simp only [List.cons_append,sumTerms,ih,Int.add_assoc]

/-- Derive the root row replacement relation from actual zero-sum
embedded rows. Only the repeated-row vanishing and the conversion
from ordered row replacement to signed canonical support remain. -/
theorem root_replacements_from_zero_sum (n width : Nat) (pre post : Matrix)
    (pivot : List Int) (others outside : List (List Int))
    (slot : pre.length≤n)
    (widths : ∀ x, x∈pivot::(others++outside) → x.length=width)
    (zero : rowSum width (pivot::(others++outside))=List.replicate width 0)
    (repeat_zero : ∀ x, x∈others → determinant (n+1) (pre++x::post)=0) :
    sumTerms (fun x => determinant (n+1) (pre++x::post)) outside =
      -determinant (n+1) (pre++pivot::post) := by
  have he := determinant_row_sum n width pre post (pivot::(others++outside)) slot widths
  rw [zero] at he
  have hz : determinant (n+1) (pre++List.replicate width 0::post)=0 := by
    have hh := rowScale_zero (List.replicate width (1 : Int))
    rw [List.length_replicate] at hh
    rw [← hh,determinant_zero_row n pre post _ slot]
  rw [hz] at he
  change 0=determinant (n+1) (pre++pivot::post)+
    sumTerms (fun x => determinant (n+1) (pre++x::post)) (others++outside) at he
  rw [sum_append,OrthogonalComponents.sumTerms_zero _ _ repeat_zero] at he
  omega

end DeterminantLinearity
