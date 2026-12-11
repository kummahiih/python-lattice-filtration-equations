import DeterminantLinearity

/-! Grade-two Cauchy--Binet and inverse compound identities in finite
integer coordinates. The sum is over positional pairs in an ordered
list; when the list is a duplicate-free ambient basis these are exactly
the usual increasing two-element supports. -/

namespace BivectorIdentities

open OrthogonalComponents (sumTerms sumTerms_zero)
open WeightedFlagCertificate (sum_add sum_smul dot)
open BlockQuotientMetric (Vec pairing)
open StabilityCoordinateBounds (cauchy)

def minor {I : Type} (x y : I → Int) (i j : I) : Int :=
  x i*y j-x j*y i

def pairSum {I : Type} (f : I → I → Int) : List I → Int
  | [] => 0
  | i::is => sumTerms (f i) is+pairSum f is

theorem minor_swap {I : Type} (x y : I → Int) (i j : I) :
    minor x y j i= -minor x y i j := by
  unfold minor
  omega

theorem minor_self {I : Type} (x y : I → Int) (i : I) :
    minor x y i i=0 := by simp [minor]

theorem minor_laplace (a b c d : Int) :
    HermiteDeterminant.determinant 2 [[a,b],[c,d]]=a*d-b*c := by
  simp [HermiteDeterminant.determinant,HermiteDeterminant.cofactorSum,
    HermiteDeterminant.dropColumn,HermiteDeterminant.removeAt,Int.neg_mul] <;> omega

/-- The cross term in the induction on the ambient coordinate list. -/
theorem cross_sum {I : Type} (is : List I) (x y u v : I → Int) (i : I) :
    sumTerms (fun j => minor x y i j*minor u v i j) is =
      x i*u i*dot is y v + y i*v i*dot is x u -
      x i*v i*dot is y u - y i*u i*dot is x v := by
  induction is with
  | nil => simp [sumTerms,dot]
  | cons j js ih =>
    change minor x y i j*minor u v i j+
      sumTerms (fun j => minor x y i j*minor u v i j) js =
        x i*u i*(y j*v j+dot js y v)+y i*v i*(x j*u j+dot js x u)-
        x i*v i*(y j*u j+dot js y u)-y i*u i*(x j*v j+dot js x v)
    rw [ih]
    unfold minor
    grind

/-- Grade-two Cauchy--Binet for a product of a 2-by-n matrix and an
n-by-2 matrix, with arbitrary finite ambient dimension. -/
theorem cauchy_binet_two {I : Type} (is : List I) (x y u v : I → Int) :
    dot is x u*dot is y v-dot is x v*dot is y u =
      pairSum (fun i j => minor x y i j*minor u v i j) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (x i*u i+dot is x u)*(y i*v i+dot is y v)-
      (x i*v i+dot is x v)*(y i*u i+dot is y u) =
      sumTerms (fun j => minor x y i j*minor u v i j) is+
      pairSum (fun i j => minor x y i j*minor u v i j) is
    rw [← ih,cross_sum]
    grind

theorem lagrange {I : Type} (is : List I) (x y : I → Int) :
    dot is x x*dot is y y-dot is x y*dot is x y =
      pairSum (fun i j => minor x y i j*minor x y i j) is := by
  have he := cauchy_binet_two is x y x y
  rw [WeightedFlagCertificate.dot_comm is y x] at he
  exact he

def mul {I J K : Type} (js : List J) (A : I → J → Int)
    (B : J → K → Int) (i : I) (k : K) : Int :=
  sumTerms (fun j => A i j*B j k) js

def compound {I J : Type} (A : I → J → Int) (i i' : I) (j j' : J) : Int :=
  A i j*A i' j'-A i j'*A i' j

/-- Compound multiplicativity in grade two, without assuming
Cauchy--Binet or an inverse for either matrix. -/
theorem compound_mul {I J K : Type} (js : List J)
    (A : I → J → Int) (B : J → K → Int)
    (i i' : I) (k k' : K) :
    compound (mul js A B) i i' k k' =
      pairSum (fun j j' => compound A i i' j j'*compound B j j' k k') js := by
  have h := cauchy_binet_two js (A i) (A i') (fun j => B j k) (fun j => B j k')
  change compound (mul js A B) i i' k k' =
    pairSum (fun j j' => minor (A i) (A i') j j'*
      minor (fun j => B j k) (fun j => B j k') j j') js at h
  have he : (fun j j' => minor (A i) (A i') j j'*
      minor (fun j => B j k) (fun j => B j k') j j') =
      (fun j j' => compound A i i' j j'*compound B j j' k k') := by
    funext j j'
    unfold minor compound
    rw [Int.mul_comm (B j' k) (B j k')]
  rw [he] at h
  exact h

def delta {I : Type} [DecidableEq I] (i j : I) : Int := if i=j then 1 else 0

/-- If AB=dI is a supplied cleared inverse identity, then the
compound product equals d² times the exterior identity in grade two. -/
theorem compound_inverse {I J : Type} [DecidableEq I]
    (js : List J) (A : I → J → Int) (B : J → I → Int) (d : Int)
    (inverse : ∀ i j, mul js A B i j=d*delta i j)
    (i i' k k' : I) :
    pairSum (fun j j' => compound A i i' j j'*compound B j j' k k') js =
      d*d*(delta i k*delta i' k'-delta i k'*delta i' k) := by
  rw [← compound_mul]
  simp only [compound,inverse]
  grind

/-- On ordered distinct supports, the exterior identity specializes
to the usual Kronecker delta. -/
theorem compound_inverse_ordered (js : List Nat)
    (A B : Nat → Nat → Int) (d : Int)
    (inverse : ∀ i j, mul js A B i j=d*delta i j)
    (i i' k k' : Nat) (hi : i<i') (hk : k<k') :
    pairSum (fun j j' => compound A i i' j j'*compound B j j' k k') js =
      if i=k ∧ i'=k' then d*d else 0 := by
  rw [compound_inverse js A B d inverse]
  have hcross : delta i k'*delta i' k=0 := by
    by_cases h₃ : i=k'
    · have h₄ : i'≠k := by omega
      simp [delta,h₃,h₄]
    · simp [delta,h₃]
  rw [hcross,Int.sub_zero]
  by_cases hh : i=k ∧ i'=k'
  · obtain ⟨h₁,h₂⟩ := hh
    simp [delta,h₁,h₂]
  · have hdiag : delta i k*delta i' k'=0 := by
      by_cases h₁ : i=k
      · have h₂ : i'≠k' := fun h₂ => hh ⟨h₁,h₂⟩
        simp [delta,h₁,h₂]
      · simp [delta,h₁]
    rw [hdiag,Int.mul_zero,if_neg hh]

/-- Exterior kernel equations for a bivector in signed coordinates. -/
def wedgeZero {I : Type} (w : I → I → Int) (x : I → Int) : Prop :=
  ∀ i j k, x i*w j k-x j*w i k+x k*w i j=0

def Plucker {I : Type} (w : I → I → Int) : Prop :=
  ∀ a b i j, w a b*w i j=w a i*w b j-w a j*w b i

/-- Every actual decomposable bivector satisfies the Pluecker identities. -/
theorem minor_plucker {I : Type} (x y : I → Int) : Plucker (minor x y) := by
  intro a b i j
  unfold minor
  grind

/-- A nonzero pivot gives an explicit denominator-cleared decomposition.
No rank test, rational division or primitive lattice assumption is used. -/
theorem plucker_decomposition {I : Type} (w : I → I → Int)
    (h : Plucker w) (a b : I) :
    ∀ i j, minor (w a) (w b) i j=w a b*w i j := by
  intro i j
  exact (h a b i j).symm

theorem minor_kernel_left {I : Type} (x y : I → Int) :
    wedgeZero (minor x y) x := by
  intro i j k
  unfold minor
  grind

theorem minor_kernel_right {I : Type} (x y : I → Int) :
    wedgeZero (minor x y) y := by
  intro i j k
  unfold minor
  grind

/-- The kernel of a nonzero decomposable bivector is exactly its
two-dimensional rational span, written without division. -/
theorem bivector_kernel {I : Type} (u v x : I → Int) (a b : I)
    (hp : minor u v a b≠0) :
    wedgeZero (minor u v) x ↔
      ∀ i, minor u v a b*x i =
        (x a*v b-x b*v a)*u i+(u a*x b-u b*x a)*v i := by
  constructor
  · intro h i
    have hh := h a b i
    unfold minor at hh ⊢
    grind
  · intro h i j k
    let d := minor u v a b
    have hi := h i
    have hj := h j
    have hk := h k
    change d*x i=(x a*v b-x b*v a)*u i+(u a*x b-u b*x a)*v i at hi
    change d*x j=(x a*v b-x b*v a)*u j+(u a*x b-u b*x a)*v j at hj
    change d*x k=(x a*v b-x b*v a)*u k+(u a*x b-u b*x a)*v k at hk
    have he : d*(x i*minor u v j k-x j*minor u v i k+x k*minor u v i j)=0 := by
      simp only [Int.mul_add,Int.mul_sub,← Int.mul_assoc,hi,hj,hk]
      unfold minor
      grind
    exact (Int.mul_eq_zero.mp he).resolve_left hp

/-- For grade two a nonzero vector in the exterior kernel already
gives a decomposition after clearing a nonzero pivot coordinate.
This proves the necessary algebraic implication without a rank oracle. -/
theorem kernel_gives_decomposition {I : Type} (w : I → I → Int)
    (x : I → Int) (a : I) (_ha : x a≠0) (h : wedgeZero w x) :
    ∀ i j, x a*w i j=minor x (w a) i j := by
  intro i j
  have he := h a i j
  unfold minor
  omega

/-- A nonzero cleared decomposition supplies two independent
kernel vectors at any nonzero pivot. -/
theorem cleared_decomposition_kernel {I : Type}
    (w : I → I → Int) (u v : I → Int) (d : Int)
    (hd : d≠0) (h : ∀ i j, d*w i j=minor u v i j) :
    wedgeZero w u ∧ wedgeZero w v := by
  constructor
  · intro i j k
    have he : d*(u i*w j k-u j*w i k+u k*w i j)=0 := by
      calc
        d*(u i*w j k-u j*w i k+u k*w i j) =
          u i*(d*w j k)-u j*(d*w i k)+u k*(d*w i j) := by grind
        _ = 0 := by rw [h j k,h i k,h i j]; exact minor_kernel_left u v i j k
    exact (Int.mul_eq_zero.mp he).resolve_left hd
  · intro i j k
    have he : d*(v i*w j k-v j*w i k+v k*w i j)=0 := by
      calc
        d*(v i*w j k-v j*w i k+v k*w i j) =
          v i*(d*w j k)-v j*(d*w i k)+v k*(d*w i j) := by grind
        _ = 0 := by rw [h j k,h i k,h i j]; exact minor_kernel_right u v i j k
    exact (Int.mul_eq_zero.mp he).resolve_left hd

theorem kernel_iff_cleared_decomposable {I : Type} (w : I → I → Int)
    (a b : I) (hp : w a b≠0) :
    (∃ x : I → Int, (∃ i, x i≠0) ∧ wedgeZero w x) ↔
      ∃ (d : Int) (u v : I → Int), d≠0 ∧ ∀ i j, d*w i j=minor u v i j := by
  constructor
  · rintro ⟨x,⟨i,hi⟩,hx⟩
    exact ⟨x i,x,w i,hi,kernel_gives_decomposition w x i hi hx⟩
  · rintro ⟨d,u,v,hd,h⟩
    have hk := (cleared_decomposition_kernel w u v d hd h).1
    have hm : minor u v a b≠0 := by
      rw [← h]
      exact fun he => hp ((Int.mul_eq_zero.mp he).resolve_left hd)
    by_cases ha : u a=0
    · have hb : u b≠0 := by
        intro hb
        exact hm (by simp [minor,ha,hb])
      exact ⟨u,⟨b,hb⟩,hk⟩
    · exact ⟨u,⟨a,ha⟩,hk⟩

/-- Bezout certificate for primitive integral coordinates. The
conversion from a computed gcd to this certificate is separate. -/
def Primitive {I : Type} (is : List I) (w : I → Int) : Prop :=
  ∃ c : I → Int, dot is c w=1

/-- Two primitive integral coordinate vectors on the same rational
line coincide up to sign, in every grade. This is the recovery step
after constructing a saturated exterior kernel chart. -/
theorem primitive_proportional {I : Type} (is : List I) (w v : I → Int)
    (hw : Primitive is w) (hv : Primitive is v) (d e : Int)
    (hd : d≠0) (he : e≠0) (prop : ∀ i, d*w i=e*v i) :
    w=v ∨ w=(fun i => -v i) := by
  obtain ⟨c,hc⟩ := hw
  obtain ⟨b,hb⟩ := hv
  have hf : (fun i => d*w i)=(fun i => e*v i) := funext prop
  have h₁ := congrArg (dot is c) hf
  have h₂ := congrArg (dot is b) hf
  rw [WeightedFlagCertificate.dot_smul_right,WeightedFlagCertificate.dot_smul_right,
    hc,Int.mul_one] at h₁
  rw [WeightedFlagCertificate.dot_smul_right,WeightedFlagCertificate.dot_smul_right,
    hb,Int.mul_one] at h₂
  let a := dot is c v
  let t := dot is b w
  change d=e*a at h₁
  change d*t=e at h₂
  have hz : d*(t*a-1)=0 := by
    rw [Int.mul_sub,← Int.mul_assoc,h₂,← h₁,Int.mul_one,Int.sub_self]
  have hu : t*a=1 := by
    have hh := (Int.mul_eq_zero.mp hz).resolve_left hd
    omega
  have ht : t=1 ∨ t= -1 := by
    by_cases hn : 0≤t
    · exact Or.inl (Int.eq_one_of_mul_eq_one_right hn hu)
    · have hp : (-t)*(-a)=1 := by
        simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using hu
      have hh := Int.eq_one_of_mul_eq_one_right (show 0≤ -t by omega) hp
      exact Or.inr (by omega)
  rcases ht with ht | ht
  · left
    funext i
    have hh := prop i
    have ee : d=e := by rw [ht,Int.mul_one] at h₂; exact h₂
    rw [← ee] at hh
    have hzero : d*(w i-v i)=0 := by rw [Int.mul_sub,hh,Int.sub_self]
    have hdiff := (Int.mul_eq_zero.mp hzero).resolve_left hd
    omega
  · right
    funext i
    have hh := prop i
    have ee : e= -d := by rw [ht] at h₂; omega
    rw [ee,Int.neg_mul] at hh
    have hzero : d*(w i+v i)=0 := by rw [Int.mul_add,hh]; omega
    have hdiff := (Int.mul_eq_zero.mp hzero).resolve_left hd
    change w i= -v i
    omega

/-- Pointwise equality of summands on the actual finite coordinate list. -/
theorem sum_congr {I : Type} (is : List I) (f g : I → Int)
    (h : ∀ i, i∈is → f i=g i) : sumTerms f is=sumTerms g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [sumTerms,h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons.mpr (Or.inr hj)))]

/-- A cleared inverse column gives the actual coordinate evaluation,
including the diagonal pairing, rather than assuming either equation. -/
theorem inverse_column_evaluation {I : Type} [BEq I] [LawfulBEq I] [DecidableEq I]
    (is : List I) (G : I → I → Int) (x y : I → Int) (i : I) (d : Int)
    (nodup : is.Nodup) (hi : i∈is)
    (inverse : ∀ j, j∈is → sumTerms (fun k => G j k*y k) is=d*delta j i) :
    pairing is G x y=d*x i := by
  unfold pairing
  have he : sumTerms (fun j => sumTerms (fun k => x j*G j k*y k) is) is =
      sumTerms (fun j => x j*(d*delta j i)) is := by
    apply sum_congr
    intro j hj
    have hf : (fun k => x j*G j k*y k)=(fun k => x j*(G j k*y k)) := by
      funext k
      ac_rfl
    rw [hf,sum_smul,inverse j hj]
  rw [he,RootMinorSupport.sum_erase _ is i hi]
  have hz : sumTerms (fun j => x j*(d*delta j i)) (is.erase i)=0 := by
    apply sumTerms_zero
    intro j hj
    have hn := (List.Nodup.mem_erase_iff nodup).mp hj
    simp [delta,hn.1]
  rw [hz,Int.add_zero]
  simp [delta,Int.mul_comm]

/-- The diagonal of a cleared inverse column is sufficient for the
coordinate estimate used in the stability search. No separately
supplied evaluation or diagonal Gram identity is needed. -/
theorem inverse_column_bound {I : Type} [BEq I] [LawfulBEq I] [DecidableEq I]
    (is : List I) (G : I → I → Int) (x y : I → Int) (i : I) (d : Int)
    (sym : ∀ j k, G j k=G k j)
    (psd : ∀ v, 0≤pairing is G v v)
    (definite : ∀ v, pairing is G v v=0 → v=(fun _ => 0))
    (nodup : is.Nodup) (hi : i∈is) (hd : 0<d)
    (inverse : ∀ j, j∈is → sumTerms (fun k => G j k*y k) is=d*delta j i) :
    d*(x i*x i)≤pairing is G x x*y i := by
  have eval := inverse_column_evaluation is G x y i d nodup hi inverse
  have diag := inverse_column_evaluation is G y y i d nodup hi inverse
  have hy : 0<pairing is G y y := by
    have hnon := psd y
    by_cases hz : pairing is G y y=0
    · have hzero := definite y hz
      have hh := inverse i hi
      rw [hzero] at hh
      have he : sumTerms (fun k => G i k*0) is=0 :=
        sumTerms_zero _ _ (fun k _ => Int.mul_zero _)
      rw [he] at hh
      simp [delta] at hh
      omega
    · omega
  apply StabilityCoordinateBounds.dual_coordinate is G sym psd x y i d d (y i) hd hd hy eval
  rw [diag,Int.mul_assoc]

end BivectorIdentities
