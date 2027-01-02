import Persistence.ProductCount
import Persistence.BoundaryFlags

/-!
CCXXX §4.1. Count the histories for which one right drop leaves a
specified hyperplane and is immediately followed by the sole left
drop. Lists of subgroups and words are stored in insertion order.
-/
noncomputable section
namespace Persistence.Deformation
open LatticeFiltration PrimeFlags FlagRepresentatives FiniteIncidence
open Module
variable {p k : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Every hyperplane occurs at the first deletion. -/
theorem first_residual (e : FiniteIncidence.Coord p k V) (U : Submodule (ZMod p) V)
    (hk : 1 < k) (hU : finrank (ZMod p) U = k - 1) :
    ∃ L : Chain p k, residualSpace e (observe (prime p) L) 1 = U := by
  have sub : Ordering.below (kernel (matrix e e) k) (space e U) := by
    rw [kernel_empty _ _ le_rfl]
    intro x hx
    change x = 0 at hx
    rw [hx]
    exact (space e U).zero
  obtain ⟨B,h,le,eq,_⟩ := Ordering.extend (prime p) k le_rfl (matrix e e) sub
  have ok : residualSpace e (AdaptiveFlags.toFlag B) h = U := by
    change decode e (kernel B h) = U
    rw [eq,decode_space]
  have size := residual_rank e (AdaptiveFlags.toFlag B) le
  rw [ok,hU] at size
  refine ⟨chainOf B,?_⟩
  rw [observe_matrix,← show h = 1 by omega,ok]

omit [Fact p.Prime] in
private theorem segment_top {S : Intermediate p (Fin k)} {xs : History p (Fin k)} :
    PrimeFlags.Path S xs ↔ Segment (top p _) S xs := by
  induction xs generalizing S with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    rw [PrimeFlags.Path, Segment, ih]
    exact ⟨fun h => ⟨⟨h.1,fun _ _ => trivial⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

omit [Fact p.Prime] in
private theorem penultimate {S T : Intermediate p (Fin k)} {xs : History p (Fin k)}
    (h : Segment T S xs) (ne : xs ≠ []) : state 1 (xs ++ [top p _]) = T := by
  induction xs generalizing S with
  | nil => contradiction
  | cons x xs ih =>
    rw [Segment] at h
    rw [List.cons_append,state,List.length_append,List.length_singleton]
    cases xs with
    | nil => exact h.2
    | cons y ys =>
      rw [ite_eq_right (by simp)]
      exact ih h.2 (by simp)

private theorem truncate (hk : 1 < k) (L : Chain p k) :
    ∃ xs, Segment (state 1 L.val) (bottom p _) xs ∧
      Step (state 1 L.val) (top p _) ∧ L.val = xs ++ [top p _] := by
  have len := (all_fin (prime p) k).size _ L.property
  have ne : L.val ≠ [] := by intro e; rw [e] at len; simp at len; omega
  obtain ⟨xs,X,eq⟩ : ∃ xs X, L.val = xs ++ [X] :=
    ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  have valid := segment_top.mp L.property
  rw [eq] at valid len ⊢
  obtain ⟨T,lo,hi⟩ := segment_split valid
  rw [Segment,Segment] at hi
  obtain ⟨⟨step,_⟩,rfl⟩ := hi
  rw [penultimate lo (by intro h; rw [h] at len; simp at len; omega)]
  exact ⟨xs,lo,step,rfl⟩

private theorem fixed_count (hk : 1 < k) (L : Chain p k) :
    Count (fun K : Chain p k => state 1 K.val = state 1 L.val) (flags p (k-1)) := by
  obtain ⟨xs,lo,step,eq⟩ := truncate hk L
  have len := (all_fin (prime p) k).size _ L.property
  rw [eq,List.length_append,List.length_singleton] at len
  have idx := segment_size lo
  rw [show xs.length = k-1 by omega] at idx
  let T := state 1 L.val
  let Q (ys : History p (Fin k)) (K : Chain p k) := K.val = ys ++ [top p _]
  have singleton (ys : History p (Fin k)) (h : Segment T (bottom p _) ys) : Count (Q ys) 1 := by
    have good : Valid p _ (ys ++ [top p _]) := segment_top.mpr (segment_append h
      (show Segment (top p _) T [top p _] from ⟨⟨step,fun _ _ => trivial⟩,rfl⟩))
    exact (Count.single (⟨_,good⟩ : Chain p k)).congr (fun _ => Subtype.ext_iff)
  have f := (segment_count (prime p) idx).fibers singleton
    (by intro a b _ _ K x y; exact List.append_cancel_right (x.symm.trans y))
  rw [Nat.mul_one] at f
  apply f.congr
  intro K
  constructor
  · rintro ⟨ys,h,hK⟩
    rw [show K.val = _ from hK,penultimate h (by
      have := segment_length (prime p) idx h
      intro e; rw [e] at this; simp at this; omega)]
  intro h
  obtain ⟨ys,y,_,hy⟩ := truncate hk K
  rw [h] at y
  exact ⟨ys,y,hy⟩

theorem hyperplane_count (e : FiniteIncidence.Coord p k V) (U : Submodule (ZMod p) V)
    (hk : 1 < k) (hU : finrank (ZMod p) U = k - 1) :
    Count (fun L : Chain p k => residualSpace e (observe (prime p) L) 1 = U)
      (flags p (k-1)) := by
  obtain ⟨K,hK⟩ := first_residual e U hk hU
  apply (fixed_count hk K).congr
  intro L
  rw [← hK]
  change state 1 L.val = state 1 K.val ↔
    decode e (PrimeFlags.image (state 1 L.val)) = decode e (PrimeFlags.image (state 1 K.val))
  refine ⟨fun h => by rw [h],fun h => ?_⟩
  have eq := congrArg (fun x => PrimeFlags.preimage (space e x)) h
  simpa only [space_decode,preimage_image] using eq

private theorem line_chain : ∃ K : Chain p 1, ∀ L : Chain p 1, L = K := by
  obtain ⟨xs,_,all,size⟩ := (all_fin (prime p) 1).card
  have pos := flags_positive (prime p) 1
  obtain ⟨ys,hy⟩ := List.exists_mem_of_length_pos (size.symm ▸ pos : 0 < xs.length)
  refine ⟨⟨ys,(all _).mp hy⟩,?_⟩
  have single (L : Chain p 1) : L.val = [top p _] := by
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp ((all_fin (prime p) 1).size _ L.property)
    have g := L.property
    rw [ha,PrimeFlags.Path,PrimeFlags.Path] at g
    rw [ha,g.2]
  exact fun L => Subtype.ext ((single L).trans (single _).symm)

variable {r : Fin 2 → ℕ} (e : FiniteIncidence.Coord p (r 1) V) (U : Submodule (ZMod p) V)

/-- The first drop is in the right block. The now exposed hyperplane
is tested at the next step, the only left drop. -/
def exceptional (w : List ℕ) (L : ChainTuple p r) : Prop :=
  w.reverse = 1 :: 0 :: List.replicate (r 1 - 1) 1 ∧
  residualSpace e (observe (prime p) (L 1)) 1 = U

private theorem right_count (left : r 0 = 1) (hk : 1 < r 1) (hU : finrank (ZMod p) U = r 1 - 1) :
    Count (fun L : ChainTuple p r => residualSpace e (observe (prime p) (L 1)) 1 = U)
      (flags p (r 1 - 1)) := by
  obtain ⟨Y,unique⟩ : ∃ Y : Chain p (r 0), ∀ K : Chain p (r 0), K = Y := by
    rw [left]
    exact line_chain
  let Q (K : Chain p (r 1)) (L : ChainTuple p r) := L 1 = K
  have singleton (K : Chain p (r 1)) : Count (Q K) 1 := by
    let L : ChainTuple p r := Fin.cases Y (fun i => Fin.cases K (fun a => Fin.elim0 a) i)
    apply (Count.single L).congr
    intro M
    refine ⟨by rintro rfl; rfl,fun h => ?_⟩
    funext j
    fin_cases j
    · exact unique _
    · exact h
  have f := (hyperplane_count e U hk hU).fibers (Q:=Q) (fun K _ => singleton K)
    (fun _ _ _ _ _ a b => a.symm.trans b)
  rw [Nat.mul_one] at f
  apply f.congr
  intro L
  simp [Q]

omit [Fact p.Prime] in
theorem exceptional_schedule (left : r 0 = 1) (hk : 1 < r 1) :
    Schedule (rankList r) (1 :: 0 :: List.replicate (r 1 - 1) 1).reverse := by
  rw [schedule_counts]
  funext i
  rw [counts,List.count_reverse]
  change _ = rankAt [r 0,r 1] i
  rcases i with _|_|i
  · simp [rankAt,List.count_replicate,left]
  · simp [rankAt]; omega
  · simp [rankAt,List.count_replicate]

private theorem exceptional_pairs (k : ℕ) :
    pairs (1 :: 0 :: List.replicate (k - 1) 1).reverse = k-1 := by
  have zero (n : ℕ) : Packing.increasingPairs (List.replicate n 1) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Packing.increasingPairs,ih]
      simp [List.countP_replicate]
  rw [Packing.pairs_reverse,List.reverse_reverse,Packing.increasingPairs,
    Packing.increasingPairs,zero]
  simp [List.countP_replicate]

theorem exceptional_count (left : r 0 = 1) (hk : 1 < r 1) (hU : finrank (ZMod p) U = r 1 - 1) :
    Count (AmbientEvent (prime p) (exceptional (r:=r) e U)) (flags p (r 1 - 1) * p ^ (r 1 - 1)) := by
  let w := (1 :: 0 :: List.replicate (r 1 - 1) 1).reverse
  have hw : Schedule (rankList r) w := exceptional_schedule left hk
  have c : Count (exceptional (r:=r) e U w) (flags p (r 1 - 1)) := by
    apply (right_count (r:=r) e U left hk hU).congr
    intro L
    simp [exceptional,w]
  have h := tuple_count (prime p) hw c
  rw [show pairs w = _ from exceptional_pairs (r 1)] at h
  apply h.congr
  intro zs
  refine ⟨fun hz => ⟨w,hw,hz⟩,?_⟩
  rintro ⟨u,_,L,hit,joint⟩
  have eq : u = w := by rw [← List.reverse_reverse u,hit.1]
  subst u
  exact ⟨L,hit,joint⟩

private theorem qInt_rat (k : ℕ) :
    (qInt p k : ℚ) * (p - (1:ℚ)) = (p:ℚ)^k - 1 := by
  have hp := (prime p).1.le
  have e := congrArg (fun n : ℕ => (n : ℚ)) (qInt_spec (prime p) k)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one,Nat.cast_pow] at e
  linarith

private theorem qInt_sum (k : ℕ) :
    (qInt p k : ℚ) = ∑ i ∈ Finset.range k, (p:ℚ)^i := by
  have hp : (1:ℚ) < p := by exact_mod_cast (prime p).1
  apply mul_right_cancel₀ (sub_pos.mpr hp).ne'
  rw [qInt_rat,geom_sum_mul]

def loss (p k : ℕ) : ℚ :=
  (p:ℚ)^(k-1) / (∑ i ∈ Finset.range (k+1), (p:ℚ)^i) * ((p-1:ℚ)/((p:ℚ)^k - 1))

theorem loss_pos (hk : 1 < k) : 0 < loss p k := by
  have hp : (1:ℚ) < p := by exact_mod_cast (prime p).1
  have sum : 0 < ∑ i ∈ Finset.range (k+1), (p:ℚ)^i := by
    refine Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have pos := sub_pos.mpr hp
  have den := sub_pos.mpr (one_lt_pow₀ hp (show k ≠ 0 by omega))
  unfold loss
  positivity

theorem loss_ratio (hk : 1 < k) :
    ((flags p (k-1) * p ^ (k-1) : ℕ) : ℚ) / flags p (k+1) = loss p k := by
  have hp : (1:ℚ) < p := by exact_mod_cast (prime p).1
  have lower : (flags p (k-1) : ℚ) ≠ 0 := by exact_mod_cast (flags_positive (prime p) _).ne'
  have nz : (p:ℚ) - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have f : flags p k = flags p (k-1) * qInt p k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using flags_succ p (k-1)
  rw [flags_succ,f,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,loss,← qInt_sum,
    ← qInt_rat, mul_assoc (flags p (k-1) : ℚ), mul_div_mul_left _ _ lower]
  rw [div_mul_eq_div_div,div_mul_eq_div_div,div_right_comm ((p:ℚ)-1),div_self nz,div_right_comm]
  simp only [div_eq_mul_inv,one_mul]

theorem exceptional_probability (left : r 0 = 1) (hk : 1 < r 1)
    (hU : finrank (ZMod p) U = r 1 - 1) {a : ℕ}
    (h : Count (AmbientEvent (prime p) (exceptional (r:=r) e U)) a) :
    (a : ℚ) / flags p (rankList r).sum = loss p (r 1) := by
  have sz : (rankList r).sum = r 1 + 1 := by
    change [r 0,r 1].sum = _
    simp [left,add_comm]
  rw [h.unique (exceptional_count e U left hk hU), sz, loss_ratio hk]

/-- A pointwise loss on common histories gives a subtraction on the
original ambient counts, with every skew lift included. -/
theorem subtract_loss (left : r 0 = 1) (hk : 1 < r 1)
    (hU : finrank (ZMod p) U = r 1 - 1)
    {C D : List ℕ → ChainTuple p r → Prop}
    (sub : ∀ w L, Schedule (rankList r) w → D w L → C w L)
    (diff : ∀ w L, Schedule (rankList r) w →
      (C w L ∧ ¬ D w L ↔ exceptional e U w L))
    {a b : ℕ} (cc : Count (AmbientEvent (prime p) C) a)
    (cd : Count (AmbientEvent (prime p) D) b) :
    (a:ℚ) / flags p (rankList r).sum - (b:ℚ) / flags p (rankList r).sum =
      loss p (r 1) := by
  have ce := exceptional_count e U left hk hU
  have both := cd.disjoint ce (by
    rintro zs ⟨w,hw,L,hd,h⟩ ⟨v,hv,K,extra,g⟩
    obtain ⟨rfl,rfl⟩ := point_unique (prime p) hw hv h g
    exact ((diff _ _ hw).mpr extra).2 hd)
  have size := cc.unique (both.congr (by
    intro zs
    constructor
    · rintro (⟨w,hw,L,hd,h⟩ | ⟨w,hw,L,extra,h⟩)
      · exact ⟨w,hw,L,sub w L hw hd,h⟩
      exact ⟨w,hw,L,((diff _ _ hw).mpr extra).1,h⟩
    rintro ⟨w,hw,L,hc,h⟩
    by_cases hd : D w L
    · exact Or.inl ⟨w,hw,L,hd,h⟩
    exact Or.inr ⟨w,hw,L,(diff _ _ hw).mp ⟨hc,hd⟩,h⟩))
  rw [size,Nat.cast_add,add_div,add_sub_cancel_left]
  exact exceptional_probability e U left hk hU ce

end Persistence.Deformation
