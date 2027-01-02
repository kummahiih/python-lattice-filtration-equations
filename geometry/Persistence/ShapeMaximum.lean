import Persistence.RootBound
import Persistence.RootProfile
import Persistence.ShapeAvoid
import Persistence.ShapeCube

/-!
CCXXIX §8.1. Exact extrema across all realizations. Any common
upper bound on the widths can be used in the small-allowance
condition. In particular one may take their maximum.
-/
noncomputable section
namespace Persistence.Profile
open Module Submodule Adaptation LatticeFiltration FiniteIncidence Packing
open PrimeFlags (Count flags rankList)
open Split (Walk multiple)
open scoped RealInnerProductSpace
variable {n p d : ℕ}

private theorem epsilon_small (hn : 1 ≤ n) :
    (n:ℝ) * (1 / (100*(n:ℝ)^3)) < 1 / 20 ∧ 1 / 20 < cTwo := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have step := pow_le_pow_right₀ t (by decide : 1 ≤ 3)
    rw [pow_one] at step
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have b : (1:ℝ) < 2 := by norm_num
  have e := Real.logb_lt_logb b (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < (4/3)^5)
  rw [Real.logb_self_eq_one b,Real.logb_pow] at e
  norm_num at e
  unfold cTwo
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] (z : Profile M d)
    [Fact p.Prime]

def Near (p n : ℕ) (r : Fin d → ℕ) (g : Fin d → ℝ) :=
  (∀ i, r i ≤ n) ∧ ∀ i j : Fin d, j.val = i.val+1 → vulnerable p g i →
    Real.logb 2 p - g i ≤ 1 / (100*(n:ℝ)^3)

omit [Fact p.Prime] in
private theorem small (near : Near p n z.width z.gap)
    (i j : Fin d) (adj : j.val = i.val+1) (v : vulnerable p z.gap i) :
    max (z.width i : ℝ) (z.width j : ℝ) * (Real.logb 2 p - z.gap i) < 1/20 := by
  have hp := epsilon_small ((z.width_pos i).trans_le (near.1 i))
  refine lt_of_le_of_lt (mul_le_mul ?_ (near.2 i j adj v) (sub_nonneg.mpr v)
    (Nat.cast_nonneg n)) hp.1
  exact_mod_cast max_le (near.1 i) (near.1 j)

omit [Fact p.Prime] in
theorem near_cut (near : Near p n z.width z.gap) : Cutoff p z.width z.gap := by
  intro i j v adj two
  have hp := epsilon_small ((z.width_pos i).trans_le (near.1 i))
  have b : (2:ℝ) ≤ max (z.width i : ℝ) (z.width j : ℝ) := by exact_mod_cast two
  apply (lt_div_iff₀ (by linarith)).mpr
  linarith only [z.small near i j adj v,hp.2,sub_nonneg.mpr v]

def RootShape := ∀ i, ∃ w : Fin (z.width i) → z.piece i, span ℤ (Set.range w) = z.normalized i ∧
  ∀ a b, ⟪w a,w b⟫ = Deformation.scale (z.width i) 1 * ((if a = b then 1 else 0)+1)

theorem root_attains (h : z.Exact) (near : Near p n z.width z.gap) (root : z.RootShape) :
    ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
      (a:ℚ)/f = scheduleProbability p (rankList z.width) (z.avoids p) := by
  apply z.shape_avoid h p
  · intro i j adj v
    have e : (1:ℝ) ≤ Real.logb 2 p := by
      have b : (1:ℝ) < 2 := by norm_num
      rw [← Real.logb_self_eq_one b]
      exact (Real.logb_le_logb b (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).pos)).mpr
        (by exact_mod_cast (Fact.out : p.Prime).two_le)
    exact (z.small near i j adj v).trans_le (by linarith)
  intro i j adj v
  have cap (k : Fin d) (U : Submodule ℝ (z.piece k)) :
      (finrank ℝ U:ℝ) * (Real.logb 2 p - z.gap i) ≤ (n:ℝ) * (1 / (100*(n:ℝ)^3)) :=
    mul_le_mul (by exact_mod_cast (U.finrank_le.trans (near.1 k)))
      (near.2 i j adj v) (sub_nonneg.mpr v) (Nat.cast_nonneg n)
  constructor
  · intro U hu nz lt
    obtain ⟨w,sp,dot⟩ := root i
    have comp : Full (z.normalized i) Uᗮ := by simpa only [dual_dual] using hu.dual
    have eq := normalized_dual_cost (z.semistable h i) comp
    rw [orthogonal_orthogonal] at eq
    rw [eq]
    exact (cap i U).trans_lt (Deformation.root_bound (z.width_pos i) (near.1 i) rfl sp dot comp
      (bot_lt_iff_ne_bot.mpr (mt orthogonal_eq_bot_iff.mp lt.ne))
      (lt_top_iff_ne_top.mpr (mt (orthogonal_eq_top_iff U).mp nz.ne')))
  intro U hu nz lt
  obtain ⟨w,sp,dot⟩ := root j
  exact (cap j U).trans_lt (Deformation.root_bound (z.width_pos j) (near.1 j) rfl sp dot hu nz lt)

theorem shape_upper (p : ℕ) [Fact p.Prime] {q : ℚ} (mem : q ∈ shapeRange z.width z.mean p) :
    q ≤ scheduleProbability p (rankList z.width) (z.meanPass p) ∧
    q ≤ scheduleProbability p (rankList z.width) (z.avoids p) := by
  obtain ⟨V,u,v,f,s,t,S,j,k,y,b,hy,r,m,all,pass,rfl⟩ := mem
  have g := y.same_gap z m
  have e : y.avoids p = z.avoids p := by unfold avoids; rw [g,r]
  have e' : y.meanPass p = z.meanPass p := by unfold meanPass meanAt; rw [m,r]
  obtain ⟨a,l,c,_,ca,_,hm,ha,_⟩ := y.mean_probability hy p
  rw [c.unique all,ca.unique pass,e',r] at hm
  rw [e',e,r] at ha
  exact ⟨hm,hm.trans ha⟩

/-- Both bounds are attained. The root profile realizes the upper
bound, so the mean and avoidance bounds must coincide here. -/
theorem shape_maximum (h : z.Exact) (near : Near p n z.width z.gap) :
    IsGreatest (shapeRange z.width z.mean p)
      (scheduleProbability p (rankList z.width) (z.avoids p)) ∧
    scheduleProbability p (rankList z.width) (z.meanPass p) =
      scheduleProbability p (rankList z.width) (z.avoids p) ∧
    ∃ (S : Submodule ℤ E) (_ : DiscreteTopology S) (_ : IsZLattice ℝ S) (y : Profile S d)
      (a f : ℕ), y.Exact ∧ y.width = z.width ∧ y.mean = z.mean ∧ y.RootShape ∧
      Count (Walk S p (multiple p S)) f ∧ 0 < f ∧ Count (survivors S p) a ∧
      (a:ℚ)/f = scheduleProbability p (rankList z.width) (z.avoids p) := by
  obtain ⟨S,ds,ls,y,hy,r,m,root⟩ := z.root_exists h
  have g := y.same_gap z m
  have ny : Near p n y.width y.gap := by rw [r,g]; exact near
  obtain ⟨a,f,all,pos,ca,eq⟩ := y.root_attains hy ny root
  have e : y.avoids p = z.avoids p := by unfold avoids; rw [g,r]
  rw [r,e] at eq
  have mem : scheduleProbability p (rankList z.width) (z.avoids p) ∈
      shapeRange z.width z.mean p := by
    obtain ⟨b,cb,mb⟩ := y.shape_member hy p
    rw [r,m,cb.unique ca] at mb
    have t := y.total p
    rw [r] at t
    rw [← eq,all.unique t]
    exact mb
  obtain ⟨_,_,_,_,_,_,_,ha,_⟩ := z.mean_probability h p
  exact ⟨⟨mem,fun _ w => (z.shape_upper p w).2⟩,le_antisymm ha (z.shape_upper p mem).1,
    S,ds,ls,y,a,f,hy,r,m,root,all,pos,ca,eq⟩

end Persistence.Profile
