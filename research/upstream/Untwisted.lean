import RelativeIndex

namespace New.TwistedLattice
open Matrix Submodule

/-- Apply the height lemma to the selected vectors themselves, at twist one.
There is no assertion that the vectors span the target. -/
theorem untwisted_floor {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [One T]
    {L : TwistedLattice V T} {n : ℕ} {y : Fin n → V} {c δ : ℝ}
    (inj : Function.Injective (L.lift 1)) (allow : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime 1)
    (i : LinearIndependent ℂ y) (hδ : L.IndexLe y δ) (hc : L.CovolumeLe y c) :
    0 ≤ c + 2*δ := by
  let z : Fin 0 → V := Fin.elim0
  have j : LinearIndependent ℂ (Sum.elim y z) :=
    (linearIndependent_span i).sumElim_of_quotient z linearIndependent_empty_type
  have ne : (gram ℂ (L.lift 1 ∘ Sum.elim y z)).det ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (j.map_injOn _ inj.injOn)
  have height := heightLe_pow_mul_det_gram (z := z) (θ := fun _ ↦ 1) (γ := fun _ ↦ 1)
    hδ allow (fun _ a ↦ Fin.elim0 a) (fun _ a ↦ Fin.elim0 a)
  simp only [pow_zero, one_mul] at height
  have bound := hc.sumElim (z := z) (h := 0) (fun a ↦ Fin.elim0 a)
  have low := height.neg_le_of_norm_map_le ne bound.norm_map_det_gram_le
  simp only [mul_zero, add_zero] at low
  linarith

end New.TwistedLattice
