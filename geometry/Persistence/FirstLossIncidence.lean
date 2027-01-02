import Persistence.TransferFlags

/-!
CCXXX §8. Count hits on a fixed subspace using the quotient by that
subspace. The chains here are the actual histories of a single grade.
-/
noncomputable section
namespace Persistence.FirstLoss
open LatticeFiltration PrimeFlags FlagRepresentatives FiniteIncidence Module Submodule

variable {p m u r : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

private theorem ncard_of_count {X : Type} {P : X → Prop} {n : ℕ} (h : Count P n) :
    {x | P x}.ncard = n := by
  classical
  obtain ⟨xs,nd,all,len⟩ := h
  have eq : {x | P x} = (xs.toFinset : Set X) := by
    ext x
    simp [all]
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd,len]

/-- At fixed codimension the uniform residual count gives the number
of subspaces by division by the common flag fiber. -/
theorem subspace_count (e : FiniteIncidence.Coord p m V) (hu : u ≤ m) :
    Count (fun U : Submodule (ZMod p) V => finrank (ZMod p) U = m-u) (gauss p u (m-u)) := by
  have : Finite V := Finite.of_injective e e.injective
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun U : Submodule (ZMod p) V => (U : Set V))
      (fun _ _ h => SetLike.coe_injective h)
  let s := {U : Submodule (ZMod p) V | finrank (ZMod p) U = m-u}
  have c : Count (fun U : Submodule (ZMod p) V => finrank (ZMod p) U = m-u) s.ncard := by
    have fin := s.toFinite
    refine ⟨fin.toFinset.toList,Finset.nodup_toList _,?_,?_⟩
    · intro U
      rw [Finset.mem_toList,Set.Finite.mem_toFinset]
      exact Iff.rfl
    rw [Finset.length_toList,Set.ncard_eq_toFinset_card s fin]
  have size : finrank (ZMod p) V = m := by rw [e.finrank_eq,finrank_pi,Fintype.card_fin]
  have total := Payment.residual_count e ⊤ (Nat.zero_le m)
    (by rw [finrank_top,size,Nat.sub_zero])
  rw [Nat.sub_zero,show flags p 0 = 1 from rfl,mul_one] at total
  have fibers := c.fibers (Q:=fun U L => residualSpace e (observe (prime p) L) u = U)
    (fun U dim => Payment.residual_count e U hu dim) (fun _ _ _ _ _ a b => a.symm.trans b)
  have eq := fibers.unique (total.congr (by
    intro L
    rw [residual_zero]
    exact iff_of_true rfl ⟨_,residual_rank e _ hu,rfl⟩))
  have card : s.ncard = gauss p u (m-u) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (flags_positive (prime p) (m-u))
      (flags_positive (prime p) u))
    rw [eq,mul_comm (flags p (m-u)),gaussian_normalization (prime p),Nat.add_sub_of_le hu]
  rwa [← card]

private theorem map_rank [FiniteDimensional (ZMod p) V]
    {W X : Submodule (ZMod p) V} (inc : W ≤ X) :
    finrank (ZMod p) (X.map W.mkQ) + finrank (ZMod p) W = finrank (ZMod p) X := by
  have h := (W.mkQ.domRestrict X).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,ker_mkQ,
    ← finrank_map_subtype_eq X _,map_comap_subtype,inf_eq_right.mpr inc] at h
  exact h


/-- Exact number of chains hitting a prescribed rank-r subspace, when
the residual space has enough room for it. -/
theorem hit_count (e : FiniteIncidence.Coord p m V) (hu : u ≤ m)
    (W : Submodule (ZMod p) V) (rk : finrank (ZMod p) W = r) (room : r ≤ m-u) :
    Count (fun L : Chain p m => W ≤ residualSpace e (observe (prime p) L) u)
      (gauss p u (m-u-r) * (flags p (m-u) * flags p u)) := by
  have : FiniteDimensional (ZMod p) V := Module.Finite.of_injective e.toLinearMap e.injective
  have size : finrank (ZMod p) V = m := by rw [e.finrank_eq,finrank_pi,Fintype.card_fin]
  have dim : finrank (ZMod p) (V ⧸ W) = m-r := by
    have := W.finrank_quotient_add_finrank
    omega
  let f := (finBasisOfFinrankEq (ZMod p) (V ⧸ W) dim).equivFun
  have c := subspace_count f (show u ≤ m-r by omega)
  rw [show m-r-u = m-u-r by omega] at c
  have inc (Y : Submodule (ZMod p) (V ⧸ W)) : W ≤ Y.comap W.mkQ := by
    intro x hx
    rw [mem_comap,show W.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hx]
    exact Y.zero_mem
  have rank (Y : Submodule (ZMod p) (V ⧸ W)) (d : finrank (ZMod p) Y = m-u-r) :
      finrank (ZMod p) (Y.comap W.mkQ) = m-u := by
    have h := map_rank (inc Y)
    rw [map_comap_eq_of_surjective W.mkQ_surjective,d,rk] at h
    omega
  have uniq (Y Z : Submodule (ZMod p) (V ⧸ W)) (eq : Y.comap W.mkQ = Z.comap W.mkQ) :
      Y = Z := by
    have := congrArg (fun U : Submodule (ZMod p) V => U.map W.mkQ) eq
    simpa only [map_comap_eq_of_surjective W.mkQ_surjective] using this
  apply (c.fibers (Q:=fun Y L => residualSpace e (observe (prime p) L) u = Y.comap W.mkQ)
    (fun Y d => Payment.residual_count e _ hu (rank Y d))
    (fun Y Z _ _ _ a b => uniq Y Z (a.symm.trans b))).congr
  intro L
  constructor
  · rintro ⟨Y,_,eq⟩
    rw [eq]
    exact inc Y
  intro hit
  refine ⟨(residualSpace e (observe (prime p) L) u).map W.mkQ,?_,?_⟩
  · have h := map_rank hit
    rw [rk,residual_rank e _ hu] at h
    omega
  rw [comap_map_eq,ker_mkQ,sup_eq_left.mpr hit]

private theorem gauss_step (p u k r : ℕ) :
    gauss p u k * (p^u)^r ≤ gauss p u (k+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc,Nat.add_succ]
    apply (Nat.mul_le_mul_right _ ih).trans
    cases u with
    | zero => simp [gauss]
    | succ u =>
      conv_rhs => rw [gauss]
      rw [mul_comm]
      exact Nat.le_add_left _ _


/-- The probability of containing a fixed rank-r space is bounded
by the r-th power of the reciprocal of the index. Includes zero
rank, both endpoint times and impossible inclusions. -/
theorem hit_bound (e : FiniteIncidence.Coord p m V) (hu : u ≤ m)
    (W : Submodule (ZMod p) V) (rk : finrank (ZMod p) W = r) :
    ({L : Chain p m | W ≤ residualSpace e (observe (prime p) L) u}.ncard : ℝ) ≤
      (flags p m : ℝ) / ((p:ℝ)^u)^r := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have : FiniteDimensional (ZMod p) V := Module.Finite.of_injective e.toLinearMap e.injective
  by_cases room : r ≤ m-u
  · rw [ncard_of_count (hit_count e hu W rk room),le_div_iff₀ (by positivity)]
    have step := gauss_step p u (m-u-r) r
    rw [Nat.sub_add_cancel room] at step
    have est := Nat.mul_le_mul_right (flags p (m-u) * flags p u) step
    rw [mul_right_comm,mul_comm (flags p (m-u)),gaussian_normalization (prime p),
      Nat.add_sub_of_le hu] at est
    rw [mul_comm (flags p (m-u))]
    exact_mod_cast est
  have empty : {L : Chain p m | W ≤ residualSpace e (observe (prime p) L) u} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro L hit
    exact room (rk ▸ (finrank_mono hit).trans_eq (residual_rank e _ hu))
  rw [empty,Set.ncard_empty,Nat.cast_zero]
  positivity

end Persistence.FirstLoss
