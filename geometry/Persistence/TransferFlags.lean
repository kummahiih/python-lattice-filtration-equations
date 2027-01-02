import Persistence.BoundaryFlags

/-!
CCXXX §7. At an arbitrary deletion time the two grades of ranks one
and k have the same number of internal histories over each possible
right residual. The count includes the two endpoint times.
-/
noncomputable section
namespace Persistence.Payment
open LatticeFiltration PrimeFlags FlagRepresentatives FiniteIncidence Module

variable {p k h : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem path_segment {S : Intermediate p (Fin k)} {xs : History p (Fin k)} :
    PrimeFlags.Path S xs ↔ Segment (top p _) S xs := by
  induction xs generalizing S with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    rw [PrimeFlags.Path, Segment, ih]
    exact ⟨fun h => ⟨⟨h.1,fun _ _ => trivial⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

omit [Fact p.Prime] in
private theorem cut_state {T : Intermediate p (Fin k)} {xs ys : History p (Fin k)}
    (lo : Segment T (bottom p _) xs) (len : ys.length = h) : state h (xs ++ ys) = T := by
  have end_state (zs : History p (Fin k)) (le : zs.length ≤ h) :
      state h zs = bottom p _ := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.length_cons] at le
      rw [state,ite_eq_right (by omega)]
      exact ih (by omega)
  have nonempty (S : Intermediate p (Fin k)) (as : History p (Fin k))
      (hs : Segment T S as) (ne : as ≠ []) : state h (as ++ ys) = T := by
    induction as generalizing S with
    | nil => contradiction
    | cons x as ih =>
      rw [Segment] at hs
      rw [List.cons_append,state,List.length_append,len]
      cases as with
      | nil => simpa [Segment] using hs.2
      | cons y bs =>
        rw [ite_eq_right (by simp)]
        exact ih _ hs.2 (by simp)
  by_cases ne : xs = []
  · subst xs
    rw [List.nil_append,end_state _ len.le]
    exact lo
  exact nonempty _ _ lo ne

private theorem split_chain (le : h ≤ k) (L : Chain p k) :
    ∃ xs ys, Segment (state h L.val) (bottom p _) xs ∧ Segment (top p _) (state h L.val) ys ∧
      xs.length = k-h ∧ ys.length = h ∧ L.val = xs ++ ys := by
  have len := (all_fin (prime p) k).size _ L.property
  have path := path_segment.mp L.property
  obtain ⟨T,lo,hi⟩ := segment_split (a:=L.val.take (k-h)) (b:=L.val.drop (k-h))
    (S:=bottom p _) (T:=top p _) (by rwa [List.take_append_drop])
  have last : (L.val.drop (k-h)).length = h := by rw [List.length_drop,len]; omega
  have eq := cut_state lo last
  rw [List.take_append_drop] at eq
  rw [eq]
  exact ⟨_,_,lo,hi,by rw [List.length_take,len]; omega,last,(List.take_append_drop _ _).symm⟩

private theorem state_count (le : h ≤ k) (L : Chain p k) :
    Count (fun K : Chain p k => state h K.val = state h L.val)
      (flags p (k-h) * flags p h) := by
  obtain ⟨_,_,lo,hi,n,m,_⟩ := split_chain le L
  have a := segment_size lo
  have b := segment_size hi
  rw [n] at a
  rw [m] at b
  let T := state h L.val
  let Q (xs : History p (Fin k)) (K : Chain p k) :=
    ∃ ys, Segment (top p _) T ys ∧ K.val = xs ++ ys
  have after (xs : History p (Fin k)) (x : Segment T (bottom p _) xs) :
      Count (Q xs) (flags p h) := by
    have single (ys : History p (Fin k)) (y : Segment (top p _) T ys) :
        Count (fun K : Chain p k => K.val = xs ++ ys) 1 :=
      (Count.single (⟨_,path_segment.mpr (segment_append x y)⟩ : Chain p k)).congr
        (fun _ => Subtype.ext_iff)
    simpa only [Nat.mul_one] using (segment_count (prime p) b).fibers single
      (fun _ _ _ _ _ e f => List.append_cancel_left (e.symm.trans f))
  apply ((segment_count (prime p) a).fibers after ?_).congr
  · intro K
    constructor
    · rintro ⟨xs,x,ys,y,eq⟩
      rw [eq,cut_state x (segment_length (prime p) b y)]
    intro eq
    obtain ⟨xs,ys,x,y,_,_,e⟩ := split_chain le K
    rw [eq] at x y
    exact ⟨xs,x,ys,y,e⟩
  rintro xs zs x z _ ⟨_,_,e⟩ ⟨_,_,f⟩
  exact List.append_inj_left (e.symm.trans f)
    ((segment_length (prime p) a x).trans (segment_length (prime p) a z).symm)

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Every residual of the required dimension occurs. Extend a basis
from the zero space to the requested space inside a full flag. -/
theorem residual_exists (e : FiniteIncidence.Coord p k V) (U : Submodule (ZMod p) V)
    (le : h ≤ k) (hU : finrank (ZMod p) U = k - h) :
    ∃ L : Chain p k, residualSpace e (observe (prime p) L) h = U := by
  have sub : Ordering.below (kernel (matrix e e) k) (space e U) := by
    rw [kernel_empty _ _ le_rfl]
    intro x hx
    change x = 0 at hx
    rw [hx]
    exact (space e U).zero
  obtain ⟨B,j,bound,eq,_⟩ := Ordering.extend (prime p) k le_rfl (matrix e e) sub
  have ok : residualSpace e (AdaptiveFlags.toFlag B) j = U := by
    change decode e (kernel B j) = U
    rw [eq,decode_space]
  have size := residual_rank e (AdaptiveFlags.toFlag B) bound
  rw [ok,hU] at size
  refine ⟨chainOf B,?_⟩
  rw [observe_matrix,← show j = h by omega,ok]

theorem residual_count (e : FiniteIncidence.Coord p k V) (U : Submodule (ZMod p) V)
    (le : h ≤ k) (hU : finrank (ZMod p) U = k - h) :
    Count (fun L : Chain p k => residualSpace e (observe (prime p) L) h = U)
      (flags p (k-h) * flags p h) := by
  obtain ⟨K,hK⟩ := residual_exists e U le hU
  apply (state_count le K).congr
  intro L
  rw [← hK]
  change state h L.val = state h K.val ↔
    decode e (PrimeFlags.image (state h L.val)) = decode e (PrimeFlags.image (state h K.val))
  refine ⟨fun e => by rw [e],fun g => ?_⟩
  have eq := congrArg (fun x => PrimeFlags.preimage (space e x)) g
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

/-- Adding the unique line chain does not change a fiber's size. -/
theorem tuple_residual_count (e : FiniteIncidence.Coord p k V) (U : Submodule (ZMod p) V)
    (le : h ≤ k) (hU : finrank (ZMod p) U = k - h) :
    Count (fun L : ChainTuple p ![1,k] => residualSpace e (observe (prime p) (L 1)) h = U)
      (flags p (k-h) * flags p h) := by
  obtain ⟨Y,unique⟩ := line_chain (p:=p)
  let Q (K : Chain p k) (L : ChainTuple p ![1,k]) := L 1 = K
  have singleton (K : Chain p k) : Count (Q K) 1 := by
    let L : ChainTuple p ![1,k] := Fin.cases Y (fun i => Fin.cases K (fun a => Fin.elim0 a) i)
    apply (Count.single L).congr
    intro M
    refine ⟨by rintro rfl; rfl,fun x => ?_⟩
    funext j
    fin_cases j
    · exact unique _
    · exact x
  have f := (residual_count e U le hU).fibers (Q:=Q) (fun K _ => singleton K)
    (fun _ _ _ _ _ a b => a.symm.trans b)
  rw [Nat.mul_one] at f
  apply f.congr
  intro L
  exact ⟨fun ⟨_,u,x⟩ => (show L 1 = _ from x).symm ▸ u,fun u => ⟨L 1,u,rfl⟩⟩

end Persistence.Payment
