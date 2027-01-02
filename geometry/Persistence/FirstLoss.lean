import Persistence.FirstLossCount

/-!
CCXXX §8. A single-grade configuration produces a strict loss of
survival on actual two-grade lattices. The obstruction holds at every
attained minimizer, and arbitrarily close to the infimum without
assuming compactness or attainment.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module Adaptation FiniteIncidence LatticeFiltration
open PrimeFlags (Count flags)
open Split (Walk multiple)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U : Submodule ℝ E} {k n p : ℕ} [Fact p.Prime] {v : Fin k → M} {δ : ℝ}

def realizes (p k : ℕ) (δ : ℝ) (S : Submodule ℤ E) (M : Submodule ℤ (Pair.Ambient k))
    [DiscreteTopology M] [IsZLattice ℝ M] :=
  ∃ (z : Profile M 2) (e : E ≃ₗᵢ[ℝ] (z.piece 1)),
    z.F = Pair.flag k ∧ z.Exact ∧ z.width 0 = 1 ∧ z.width 1 = k ∧
    z.mean 0 = 0 ∧ z.mean 1 = Real.logb 2 p - δ ∧
    z.normalized 0 = Cubic.cube _ ∧ z.normalized 1 = Pair.image e S

def Obstruction (p k : ℕ) (δ : ℝ) (M : Submodule ℤ E) :=
  ∃ (C : Submodule ℤ (Pair.Ambient k)) (_ : DiscreteTopology C) (_ : IsZLattice ℝ C)
    (S : Submodule ℤ (Pair.Ambient k)) (_ : DiscreteTopology S) (_ : IsZLattice ℝ S)
    (a b f : ℕ),
    realizes p k δ (Deformation.lattice k 0) C ∧ realizes p k δ M S ∧
    Count (Walk C p (multiple p C)) f ∧ Count (Walk S p (multiple p S)) f ∧ 0 < f ∧
    Count (Profile.survivors C p) a ∧ Count (Profile.survivors S p) b ∧
    (b : ℚ) / f < (a : ℚ) / f

theorem Config.obstruction (c : Config n v U δ)
    (small : δ ≤ Deformation.threshold k) (cut : (k : ℝ) * δ < Real.logb 2 p) :
    Obstruction p k δ M := by
  let : Fact (1 < k) := ⟨c.lower⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  have pos : 0 < Real.logb 2 p - δ := sub_pos.mpr
    (lt_of_le_of_lt (le_mul_of_one_le_left c.nonneg (by exact_mod_cast c.lower.le)) cut)
  let B := finBasisOfFinrankEq ℤ M ((ZLattice.rank ℝ M).trans c.rank)
  obtain ⟨C,c₁,c₂,x,e,cF,cE,cL,cR,cl,cr,cu,cv,ccount⟩ :=
    Pair.ambient (Deformation.basis c.lower (le_refl (0:ℝ)))
      (Deformation.normalized c.lower le_rfl zero_le_one) (Nat.zero_lt_of_lt c.lower) pos
  obtain ⟨S,s₁,s₂,y,g,sF,sE,sL,sR,sl,sr,su,sv,scount⟩ :=
    Pair.ambient B c.normal (Nat.zero_lt_of_lt c.lower) pos
  obtain ⟨b,hb⟩ := c.basis_mod cut
  have cc := Packing.count_words (prime p) (cube c.lower p δ)
  have cs := Packing.count_words (prime p) (test b.equivFun δ)
  have matchCount := chart_counts B (c.nonzero.trans_le le_top) b.equivFun δ cs
  have total := PrimeFlags.flags_positive (prime p) (k+1)
  refine ⟨C,c₁,c₂,S,s₁,s₂,_,_,flags p (k+1),⟨x,e,cF,cE,cL,cR,cl,cr,cu,cv⟩,
    ⟨y,g,sF,sE,sL,sR,sl,sr,su,sv⟩,?_,?_,total,(ccount p _).mpr cc,
    (scount p _).mpr matchCount,?_⟩
  · simpa only [Pair.Ambient,finrank_euclideanSpace_fin] using Profile.total_walks C p
  · simpa only [Pair.Ambient,finrank_euclideanSpace_fin] using Profile.total_walks S p
  exact div_lt_div_of_pos_right (by exact_mod_cast c.strict small cut b hb cc cs)
    (by exact_mod_cast total)

theorem Config.minimizer (c : Config n v U (rho n)) (cut : (n : ℝ) * rho n < Real.logb 2 p) :
    Obstruction p k (rho n) M :=
  c.obstruction (upper_bounds c.lower c.upper).2.1
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast c.upper) c.nonneg).trans_lt cut)

def losses (p n : ℕ) : Set ℝ :=
  {δ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
    (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M)
    (k : ℕ) (v : Fin k → M) (U : Submodule ℝ E), Config n v U δ ∧ Obstruction p k δ M}

theorem Config.loss (c : Config n v U δ)
    (small : δ ≤ Deformation.threshold k) (cut : (n : ℝ) * δ < Real.logb 2 p) :
    δ ∈ losses p n :=
  ⟨E,_,_,_,_,_,M,inferInstance,inferInstance,k,v,U,c,
    c.obstruction small ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast c.upper) c.nonneg).trans_lt cut)⟩

/-- No minimizing configuration is postulated. If a near minimizer
overshoots its own wall, replace it by the explicit wall model. -/
theorem arbitrarily_close (hn : 1 < n) (cut : (n : ℝ) * rho n < Real.logb 2 p)
    {ε : ℝ} (larger : rho n < ε) :
    ∃ δ ∈ losses p n, rho n ≤ δ ∧ δ < ε := by
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have lt : rho n < min ε (Real.logb 2 p / n) :=
    lt_min larger ((lt_div_iff₀' pn).mpr cut)
  have ne : (feasible n).Nonempty := by
    let : Fact (1 < n) := ⟨hn⟩
    let : Fact (0 ≤ Deformation.wall n) := ⟨(Deformation.wall_pos hn).le⟩
    exact ⟨_,(wall_config hn le_rfl).mem⟩
  obtain ⟨δ,⟨F,ag,ip,fd,ms,bs,S,d,l,m,u,V,c⟩,price⟩ := exists_lt_of_csInf_lt ne lt
  obtain ⟨below,cheap⟩ := lt_min_iff.mp price
  have budget := (lt_div_iff₀' pn).mp cheap
  rcases le_or_gt δ (Deformation.threshold m) with small|large
  · exact ⟨δ,c.loss small budget,c.bound,below⟩
  let : Fact (1 < m) := ⟨c.lower⟩
  let : Fact (0 ≤ Deformation.wall m) := ⟨(Deformation.wall_pos c.lower).le⟩
  have wall := wall_config c.lower c.upper
  exact ⟨_,wall.loss le_rfl ((mul_lt_mul_of_pos_left large pn).trans budget),
    wall.bound,large.trans below⟩

end Persistence.FirstLoss
