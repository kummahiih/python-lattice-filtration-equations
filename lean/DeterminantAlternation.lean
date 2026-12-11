import BivectorIdentities

/-! A signed selection expansion of the existing Laplace determinant.
The auxiliary expansion removes exactly one column at each recursion.
A two-selection identity proves arbitrary-row alternation. -/

namespace DeterminantAlternation

open HermiteDeterminant

/-- Alternating sum over positions, passing the selected entry and
the remaining ordered list to the summand. -/
def chooseSum {I : Type} : (I → List I → Int) → List I → Int
  | _, [] => 0
  | f, i::is => f i is-chooseSum (fun j js => f j (i::js)) is

theorem choose_congr {I : Type} (f g : I → List I → Int)
    (h : ∀ i is, f i is=g i is) (is : List I) :
    chooseSum f is=chooseSum g is := by
  induction is generalizing f g with
  | nil => rfl
  | cons i is ih =>
    simp only [chooseSum,h]

theorem choose_sub {I : Type} (f g : I → List I → Int) (is : List I) :
    chooseSum (fun i js => f i js-g i js) is=chooseSum f is-chooseSum g is := by
  induction is generalizing f g with
  | nil => rfl
  | cons i is ih =>
    simp only [chooseSum,ih]
    omega

theorem choose_scale {I : Type} (a : Int) (f : I → List I → Int) (is : List I) :
    chooseSum (fun i js => a*f i js) is=a*chooseSum f is := by
  induction is generalizing f with
  | nil => simp [chooseSum]
  | cons i is ih =>
    simp only [chooseSum,ih,Int.mul_sub]

theorem choose_neg {I : Type} (f : I → List I → Int) (is : List I) :
    chooseSum (fun i js => -f i js) is= -chooseSum f is := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
    simp only [chooseSum,ih]
    omega

/-- Two consecutive signed choices, with arbitrary remaining minor
weight. No alternation of that weight is assumed. -/
def twice {I : Type} (f : List I → Int) (x y : I → Int) (is : List I) : Int :=
  chooseSum (fun i js => x i*chooseSum (fun j ks => y j*f ks) js) is

theorem twice_cons {I : Type} (f : List I → Int) (x y : I → Int)
    (i : I) (is : List I) :
    twice f x y (i::is)=
      x i*chooseSum (fun j js => y j*f js) is-
      y i*chooseSum (fun j js => x j*f js) is+
      twice (fun js => f (i::js)) x y is := by
  change x i*chooseSum (fun j js => y j*f js) is-
    chooseSum (fun j js => x j*(y i*f js-
      chooseSum (fun k ks => y k*f (i::ks)) js)) is =
    x i*chooseSum (fun j js => y j*f js) is-
      y i*chooseSum (fun j js => x j*f js) is+
      twice (fun js => f (i::js)) x y is
  have he : (fun j js => x j*(y i*f js-
      chooseSum (fun k ks => y k*f (i::ks)) js)) =
    (fun j js => y i*(x j*f js)-
      x j*chooseSum (fun k ks => y k*f (i::ks)) js) := by
    funext j js
    rw [Int.mul_sub]
    have hh : x j*(y i*f js)=y i*(x j*f js) := by ac_rfl
    rw [hh]
  rw [he,choose_sub,choose_scale]
  change x i*chooseSum (fun j js => y j*f js) is-
    (y i*chooseSum (fun j js => x j*f js) is-
      twice (fun js => f (i::js)) x y is) =
    x i*chooseSum (fun j js => y j*f js) is-
      y i*chooseSum (fun j js => x j*f js) is+
      twice (fun js => f (i::js)) x y is
  omega

theorem twice_swap {I : Type} (f : List I → Int) (x y : I → Int) (is : List I) :
    twice f x y is= -twice f y x is := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
    rw [twice_cons,twice_cons,ih (fun js => f (i::js))]
    omega

/-- The determinant of the row functions on an ordered column list.
The recursion is structural in the number of rows. -/
def detRows {I : Type} : List (I → Int) → List I → Int
  | [],_ => 1
  | r::rs,is => chooseSum (fun i js => r i*detRows rs js) is

theorem det_head_swap {I : Type} (x y : I → Int) (rs : List (I → Int))
    (is : List I) :
    detRows (x::y::rs) is= -detRows (y::x::rs) is :=
  twice_swap (detRows rs) x y is

theorem det_adjacent_swap {I : Type} (pre post : List (I → Int))
    (x y : I → Int) (is : List I) :
    detRows (pre++x::y::post) is= -detRows (pre++y::x::post) is := by
  induction pre generalizing is with
  | nil => exact det_head_swap x y post is
  | cons r rs ih =>
    change chooseSum (fun i js => r i*detRows (rs++x::y::post) js) is =
      -chooseSum (fun i js => r i*detRows (rs++y::x::post) js) is
    have he : (fun i js => r i*detRows (rs++x::y::post) js) =
      (fun i js => -(r i*detRows (rs++y::x::post) js)) := by
      funext i js
      rw [ih js,Int.mul_neg]
    rw [he,choose_neg]

/-- Repeated rows need not be adjacent. Move one repeated row
through the intervening rows, applying the signed adjacent swap. -/
theorem det_repeated_row {I : Type} (pre middle post : List (I → Int))
    (x : I → Int) (is : List I) :
    detRows (pre++x::(middle++x::post)) is=0 := by
  induction middle generalizing pre with
  | nil =>
    have h := det_adjacent_swap pre post x x is
    change detRows (pre++x::x::post) is=0
    omega
  | cons y ys ih =>
    change detRows (pre++x::y::(ys++x::post)) is=0
    rw [det_adjacent_swap pre (ys++x::post) x y is]
    have he := ih (pre++[y])
    simp only [List.append_assoc,List.singleton_append] at he
    rw [he,Int.neg_zero]

/-- The concrete matrix in the original row-list representation. -/
def matrixOf {I : Type} (rows : List (I → Int)) (cols : List I) : Matrix :=
  rows.map (fun r => cols.map r)

theorem remove_mapped_slot {I : Type} (pre : List I) (i : I) (is : List I)
    (r : I → Int) :
    removeAt pre.length ((pre++i::is).map r)=(pre++is).map r := by
  induction pre with
  | nil => rfl
  | cons j js ih =>
    change r j::removeAt js.length ((js++i::is).map r)=
      r j::(js++is).map r
    rw [ih]

theorem drop_mapped_slot {I : Type} (rows : List (I → Int))
    (pre : List I) (i : I) (is : List I) :
    dropColumn pre.length (matrixOf rows (pre++i::is))=matrixOf rows (pre++is) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change removeAt pre.length ((pre++i::is).map r)::
      dropColumn pre.length (matrixOf rs (pre++i::is))=
      (pre++is).map r::matrixOf rs (pre++is)
    rw [remove_mapped_slot,ih]

/-- Bridge the signed selection sum to the existing cofactorSum,
keeping the already traversed column prefix. -/
theorem cofactor_choose {I : Type} (f : Matrix → Int) (rows : List (I → Int))
    (pre cols : List I) (r : I → Int) (s : Int) :
    cofactorSum f (matrixOf rows (pre++cols)) (cols.map r) pre.length s =
      s*chooseSum (fun i js => r i*f (matrixOf rows (pre++js))) cols := by
  induction cols generalizing pre s with
  | nil => simp [cofactorSum,chooseSum]
  | cons i is ih =>
    change s*r i*f (dropColumn pre.length (matrixOf rows (pre++i::is)))+
      cofactorSum f (matrixOf rows (pre++i::is)) (is.map r) (pre.length+1) (-s)=
      s*(r i*f (matrixOf rows (pre++is))-
        chooseSum (fun j js => r j*f (matrixOf rows (pre++i::js))) is)
    rw [drop_mapped_slot]
    have he := ih (pre++[i]) (-s)
    simp only [List.append_assoc,List.singleton_append,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add] at he
    rw [he,Int.neg_mul,Int.mul_sub]
    grind

theorem detRows_laplace {I : Type} (rows : List (I → Int)) (cols : List I) :
    detRows rows cols=determinant rows.length (matrixOf rows cols) := by
  induction rows generalizing cols with
  | nil => rfl
  | cons r rs ih =>
    change chooseSum (fun i js => r i*detRows rs js) cols=
      cofactorSum (determinant rs.length) (matrixOf rs cols) (cols.map r) 0 1
    have he := cofactor_choose (determinant rs.length) rs [] cols r 1
    simp only [List.nil_append,List.length_nil,Int.one_mul] at he
    rw [he]
    exact choose_congr _ _ (fun i js => by rw [ih js]) cols

/-- Actual Laplace determinant changes sign on an adjacent row
transposition, in arbitrary dimension. -/
theorem laplace_adjacent_swap {I : Type} (pre post : List (I → Int))
    (x y : I → Int) (is : List I) :
    determinant (pre++x::y::post).length (matrixOf (pre++x::y::post) is) =
      -determinant (pre++y::x::post).length (matrixOf (pre++y::x::post) is) := by
  rw [← detRows_laplace,← detRows_laplace]
  exact det_adjacent_swap pre post x y is

theorem laplace_repeated_row {I : Type} (pre middle post : List (I → Int))
    (x : I → Int) (is : List I) :
    determinant (pre++x::(middle++x::post)).length
      (matrixOf (pre++x::(middle++x::post)) is)=0 := by
  rw [← detRows_laplace]
  exact det_repeated_row pre middle post x is

/-- A row permutation has a single sign, independent of the chosen
column list. This permits sorting a replacement minor into canonical
support order without changing its nonvanishing or squared value. -/
theorem permutation_sign {I : Type} {xs ys : List (I → Int)}
    (p : xs.Perm ys) :
    ∃ s : Int, (s=1 ∨ s= -1) ∧ ∀ cols, detRows xs cols=s*detRows ys cols := by
  induction p with
  | nil => exact ⟨1,Or.inl rfl,fun _ => by simp [detRows]⟩
  | cons r _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    refine ⟨s,hs,?_⟩
    intro cols
    change chooseSum (fun i js => r i*detRows _ js) cols=
      s*chooseSum (fun i js => r i*detRows _ js) cols
    rw [← choose_scale]
    apply choose_congr
    intro i js
    rw [he js]
    ac_rfl
  | swap x y rest =>
    refine ⟨-1,Or.inr rfl,?_⟩
    intro cols
    rw [det_head_swap]
    simp
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s,hs,he⟩ := ih₁
    obtain ⟨t,ht,hf⟩ := ih₂
    refine ⟨s*t,?_,?_⟩
    · rcases hs with hs | hs <;> rcases ht with ht | ht <;> simp [hs,ht]
    · intro cols
      rw [he cols,hf cols,Int.mul_assoc]

theorem permutation_square {I : Type} {xs ys : List (I → Int)}
    (p : xs.Perm ys) (cols : List I) :
    detRows xs cols*detRows xs cols=detRows ys cols*detRows ys cols := by
  obtain ⟨s,hs,h⟩ := permutation_sign p
  rw [h cols]
  rcases hs with he | he <;> rw [he] <;> simp [Int.neg_mul,Int.mul_neg]

/-- A repeated row anywhere in the preceding or following slots
annuls a replacement determinant. -/
theorem replacement_repeated {I : Type} (pre post : List (I → Int))
    (x : I → Int) (cols : List I) (h : x∈pre ∨ x∈post) :
    detRows (pre++x::post) cols=0 := by
  rcases h with hp | hp
  · obtain ⟨a,b,he⟩ := List.append_of_mem hp
    rw [he,List.append_assoc]
    exact det_repeated_row a b post x cols
  · obtain ⟨a,b,he⟩ := List.append_of_mem hp
    rw [he]
    exact det_repeated_row pre a b x cols

end DeterminantAlternation
