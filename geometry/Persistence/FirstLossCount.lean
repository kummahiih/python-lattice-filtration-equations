import Persistence.FirstLossChart
import Persistence.FirstLossReduction
import Persistence.ObstructionWall

/-! CCXXX Theorem 8.2, upper bound. Detect the extra failure on
a common tuple of flags. Count its nonempty fiber of actual histories. -/
noncomputable section
namespace Persistence.FirstLoss
open Module Submodule Adaptation FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Schedule Count AmbientEvent)
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U : Submodule ℝ E} {k n p : ℕ} [Fact p.Prime] {v : Fin k → M} {δ : ℝ}

theorem residual_exists {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (e : FiniteIncidence.Coord p k V) (W : Submodule (ZMod p) V) :
    ∃ (L : Chain p k) (h : ℕ), h ≤ k ∧ residualSpace e (observe (prime p) L) h = W := by
  have sub : Ordering.below (kernel (matrix e e) k) (space e W) := by
    rw [kernel_empty _ _ le_rfl]
    intro x hx
    change x = 0 at hx
    rw [hx]
    exact (space e W).zero
  obtain ⟨B,h,le,eq,_⟩ := Ordering.extend (prime p) k le_rfl (matrix e e) sub
  refine ⟨chainOf B,h,le,?_⟩
  rw [observe_matrix]
  change decode e (kernel B h) = W
  rw [eq,decode_space]

theorem scheduled {h : ℕ} (le : h ≤ k) :
    Schedule [1,k] (Pair.deletion k h).reverse := by
  rw [PrimeFlags.schedule_counts]
  funext i
  rw [PrimeFlags.counts,List.count_reverse]
  rcases i with _|_|i
  · simp [PrimeFlags.rankAt,Pair.deletion,List.count_replicate,List.count_append]
  · simp [PrimeFlags.rankAt,Pair.deletion,List.count_append,le]
  · simp [PrimeFlags.rankAt,Pair.deletion,List.count_replicate,List.count_append]

def cube (hk : 1 < k) (p : ℕ) [Fact p.Prime] (δ : ℝ) :=
  Pair.passes (Deformation.basis hk (le_refl (0:ℝ))) (Real.logb 2 p - δ) p

theorem cube_miss (hk : 1 < k) (nonneg : 0 ≤ δ)
    (small : δ ≤ Deformation.threshold k) (cut : (k : ℝ) * δ < Real.logb 2 p)
    {w : List ℕ} {h : ℕ} (eq : w.reverse = Pair.deletion k h)
    (L : ChainTuple p ![1,k]) (bad : ¬ cube hk p δ w L) :
    ∃ i, (observe (prime p) (L 1)).val h (AdaptiveFlags.axis i) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  let F : AdaptiveFlags.Flag (Fin p) k := observe (prime p) (L 1)
  let W := residualSpace (Deformation.cubeCoord hk p) F h
  have d := preimage_between (Fact.out : p.Prime) W
  have rank : (⊥ : Submodule ℝ (Deformation.Ambient k)) < ⊤ :=
    (Deformation.plane_cheap hk).1.trans_le le_top
  rw [cube,Pair.at_left _ _ rank L eq,sub_sub_cancel,not_lt] at bad
  obtain ⟨X,hx,nz,price,inc⟩ :=
    (cheap_witness (Deformation.normalized hk le_rfl zero_le_one) d (Fact.out : p.Prime)
      rank nonneg (by rwa [finrank_euclideanSpace_fin])).mp bad
  obtain ⟨i,hi⟩ := Deformation.cube_cheap (M:=Deformation.lattice k 0) hk finrank_euclideanSpace_fin rfl
    (Deformation.zero_frame k) hx nz
    (price.trans (mul_le_mul_of_nonneg_right small (by unfold dim; positivity)))
  let x := Deformation.basis hk (le_refl (0:ℝ)) i
  have mem := d.residual x
  rw [preimage_residual Fact.out,residual_mem] at mem
  have ok := mem.mpr (inc ⟨x.property,by rwa [show (x : Deformation.Ambient k) =
    Deformation.v 0 i from Deformation.basis_apply hk _ _]⟩)
  unfold Deformation.cubeCoord x at ok
  rw [Cubic.code_axis] at ok
  exact ⟨i,ok⟩

theorem Config.cover (c : Config n v U δ)
    (small : δ ≤ Deformation.threshold k) (cut : (k : ℝ) * δ < Real.logb 2 p)
    (b : Basis (Fin k) (ZMod p) (ZMod p ⊗[ℤ] M)) (hb : ∀ i, b i = reduce p (v i))
    {w : List ℕ} (hw : Schedule [1,k] w) (L : ChainTuple p ![1,k]) :
    test b.equivFun δ w L → cube c.lower p δ w L := by
  obtain ⟨h,_,eq⟩ := Pair.form hw
  intro good
  by_contra bad
  exact (good h eq).not_ge (c.axis b hb (observe (prime p) (L 1)) h
    (cube_miss c.lower c.nonneg small cut eq L bad))

theorem Config.extra (c : Config n v U δ)
    (small : δ ≤ Deformation.threshold k) (cut : (k : ℝ) * δ < Real.logb 2 p)
    (b : Basis (Fin k) (ZMod p) (ZMod p ⊗[ℤ] M)) (hb : ∀ i, b i = reduce p (v i)) :
    ∃ w, Schedule [1,k] w ∧ ∃ L : ChainTuple p ![1,k],
      cube c.lower p δ w L ∧ ¬test b.equivFun δ w L := by
  let W := (inside M U).baseChange (ZMod p)
  obtain ⟨K,h,le,eq⟩ := residual_exists b.equivFun W
  let Y : Chain p 1 := chainOf (AdaptiveFlags.GL.identity _ _)
  let L : ChainTuple p ![1,k] := Fin.cases Y (fun i => Fin.cases K (fun a => Fin.elim0 a) i)
  let w := (Pair.deletion k h).reverse
  have he : w.reverse = Pair.deletion k h := List.reverse_reverse _
  refine ⟨w,scheduled le,L,?_,?_⟩
  · by_contra fail
    obtain ⟨i,hi⟩ := cube_miss c.lower c.nonneg small cut he L fail
    let j : Fin k := i
    apply c.separate cut j
    change reduce p (v j) ∈ W
    rw [← eq,← hb j,residual_mem,code_axis b j]
    exact hi
  intro good
  have ok : δ < outgoing (preimageGrade (residualSpace b.equivFun (observe (prime p) K) h)) ⊥ :=
    good h he
  rw [eq] at ok
  apply ok.not_ge
  apply (cheap_residual c.normal (Fact.out : p.Prime) W (c.nonzero.trans_le le_top)
    c.nonneg (by rwa [c.rank])).mpr
  exact ⟨U,c.full,c.nonzero,c.price,le_rfl⟩

theorem Config.strict (c : Config n v U δ)
    (small : δ ≤ Deformation.threshold k) (cut : (k : ℝ) * δ < Real.logb 2 p)
    (b : Basis (Fin k) (ZMod p) (ZMod p ⊗[ℤ] M)) (hb : ∀ i, b i = reduce p (v i))
    {a r : ℕ} (cc : Count (AmbientEvent (prime p) (cube c.lower p δ)) a)
    (cs : Count (AmbientEvent (prime p) (test b.equivFun δ)) r) : r < a := by
  obtain ⟨w,hw,L,yes,no⟩ := c.extra small cut b hb
  have sched : Schedule (PrimeFlags.rankList ![1,k]) w := hw
  have paths := (PrimeFlags.joint_law (prime p) (PrimeFlags.point (prime p) L) sched).card
  rw [PrimeFlags.point_count,Nat.one_mul] at paths
  have inc := (cs.disjoint paths (by
    rintro z ⟨u,hu,K,hk,tag⟩ hit
    obtain ⟨rfl,rfl⟩ := PrimeFlags.point_unique (prime p) hu sched tag hit
    exact no hk)).subset_le cc (by
      rintro z (⟨u,hu,K,ok,tag⟩|hit)
      · exact ⟨u,hu,K,c.cover small cut b hb hu K ok,tag⟩
      exact ⟨w,hw,L,yes,hit⟩)
  have pos : 0 < p ^ PrimeFlags.pairs w := pow_pos (Fact.out : p.Prime).pos _
  omega

end Persistence.FirstLoss
