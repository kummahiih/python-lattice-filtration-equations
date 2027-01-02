import Persistence.PairIsometry
import Persistence.Failure

/-! A rank-one first grade has exactly one drop. Retention of the old
vertices is automatic before that drop and uses a strict test afterwards. -/
noncomputable section
namespace Persistence.Pair
open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Count)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {S : Submodule ℤ F} [DiscreteTopology S] [IsZLattice ℝ S]
    {p k : ℕ} [Fact p.Prime]

private theorem left (b : Basis (Fin 1) ℤ (shape M)) (C : Chain p 1)
    (rank : finrank ℝ E = 1) {a : ℕ} (ha : a ≤ 1) :
    incoming (realize (shapeMap b) (state a C.val)) ⊤ =
      slope M ⊥ ⊤ + a * Real.logb 2 p := by
  have pos : 0 < finrank ℝ E := rank.symm ▸ Nat.zero_lt_one
  have := finrank_pos_iff.mp pos
  have initial : incoming M ⊤ = slope M ⊥ ⊤ := by
    obtain ⟨U,_,lt,eq,_⟩ := incoming_attained (M:=M) bot_lt_top
    have d := finrank_lt_finrank_of_lt lt
    rw [finrank_top,rank] at d
    rw [← eq,Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ d))]
  obtain ⟨A,rfl⟩ := all_chains (prime p) C
  have one : (chainOf A).val = [PrimeFlags.top p (Fin 1)] := by
    change [PrimeFlags.preimage (kernel A 0)] = _
    rw [kernel_full,← PrimeFlags.image_top,PrimeFlags.preimage_image]
  rw [one]
  rcases Nat.eq_zero_or_pos a with rfl|pos'
  · have eq : realize (shapeMap b) (PrimeFlags.top p (Fin 1)) = M := by
      apply le_antisymm
      · rintro _ ⟨x,_,rfl⟩
        exact (shapeChart b x).property
      intro x hx
      obtain ⟨w,hw⟩ := Packing.onto (shapeChart b) x hx
      exact ⟨w,trivial,hw⟩
    simpa [state,eq] using initial
  · have eq : realize (shapeMap b) (PrimeFlags.bottom p (Fin 1)) = dilate p M := by
      refine (realize_bottom (shapeChart b)).trans ?_
      rw [Split.multiple,dilate,Nat.cast_smul_eq_nsmul]
    rw [show a = 1 by omega]
    simp only [state,List.length_nil,Nat.zero_ne_one,↓reduceIte,eq,Nat.cast_one,one_mul]
    rw [incoming_dilate _ (by exact_mod_cast (Fact.out : p.Prime).pos) pos,initial]

private theorem adjacent (P : Fin 2 → Fin 2 → Prop) :
    (∀ i j : Fin 2, j.val = i.val + 1 → P i j) ↔ P 0 1 := by
  refine ⟨fun h => h 0 1 rfl,fun h i j a => ?_⟩
  rwa [show i = 0 by omega,show j = 1 by omega]

private theorem compare {a : ℕ} (ha : a ≤ 1) {x y g t f : ℝ} (gap : y - x = g)
    (pos : 0 < g) (nonneg : 0 ≤ f) :
    x + a * t < f + y ↔ (a = 1 → t - g < f) := by
  rcases Nat.eq_zero_or_pos a with rfl|hp
  · simp only [Nat.cast_zero,zero_mul,add_zero,Nat.zero_ne_one,false_implies,iff_true]
    linarith
  rw [show a = 1 by omega,Nat.cast_one,one_mul]
  constructor <;> intro h
  · intro _
    linarith
  linarith [h rfl]

/-- Equality of counts for any pair realizing the given means and
right shape. The integral basis is transported by the same isometry. -/
theorem law (z : Profile M 2) (exact : z.Exact) (width : z.width 0 = 1)
    (b : Basis (Fin k) ℤ S) (norm : Adaptation.Normalized S)
    {e : F ≃ₗᵢ[ℝ] (z.piece 1)} (maps : Maps e S (z.normalized 1))
    {gap : ℝ} (g : z.mean 1 - z.mean 0 = gap) (pos : 0 < gap)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Count (Profile.survivors M p) n ↔
      Count (PrimeFlags.AmbientEvent (prime p) (passes b gap p)) n := by
  let l := finBasisOfFinrankEq ℤ _ ((ZLattice.rank ℝ (z.normalized 0)).trans width)
  let B : ∀ i : Fin 2, Basis (Fin (![1,k] i)) ℤ (z.normalized i) :=
    fun i => Fin.cases l (fun j => Fin.cases (b.map maps.transport) (fun t => Fin.elim0 t) j) i
  obtain ⟨c,rep⟩ := Packing.whole (M:=M) p z.F z.mono.monotone z.first z.last ![1,k]
    (fun i => shapeChart (B i))
  rw [z.all_vertices exact p]
  apply count_ambient c (prime p) (fun N => ∀ j, Vertex N (z.F j))
  intro w L zs hw adj
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  have d := Profile.bounded c (ambientState t zs)
  have := discrete_sub d.upper
  have := d.lattice
  have full (j) := d.full.mp (z.full j)
  have ha : (w.reverse.take t).count 0 ≤ 1 := prefix_bound hw 0 t
  have rank : (⊥ : Submodule ℝ F) < ⊤ := by
    have := finrank_pos_iff.mp (e.toLinearEquiv.finrank_eq.symm ▸ z.width_pos 1 :
      0 < finrank ℝ F)
    exact bot_lt_top
  have m (i) : slope (z.grade i) ⊥ ⊤ = z.mean i :=
    onBlock_mean (z.full _) (z.full _) (z.step i).le
  rw [indexed_boundary_tests z.F z.mono z.first z.last full,adjacent,
    last_onBlock (full _) (full _) (z.step 0),first_onBlock (full _) (full _) (z.step 1),
    rep _ 0,rep _ 1,joint_state (prime p) hw adj t 0,joint_state (prime p) hw adj t 1]
  have a := (left l (L 0) width ha).trans (congrArg (· + _) (m 0))
  have r := observed_outgoing (b.map maps.transport) (L 1)
    ((w.reverse.take t).count 1) (z.width_pos 1)
  rw [maps.observed b (L 1) _ rank (z.positive 1),m 1] at r
  exact (Iff.of_eq (congrArg₂ (· < ·) a r)).trans
    (compare ha g pos (first_nonneg norm (preimage_between Fact.out _) rank))

end Persistence.Pair
