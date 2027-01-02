import Persistence.FirstLoss

/-!
CCXXX §8. The probability radius ranges over arbitrary numbers of
grades. Each strict counterexample supplies its largest nonnegative
allowance, attained at an actual cut. The two-grade construction
supplies members of this set.
-/
noncomputable section
namespace Persistence.FirstLoss
open Module LatticeFiltration
open PrimeFlags (Count)
open Split (Walk multiple)
variable {n p : ℕ} [Fact p.Prime] {δ : ℝ}

def CubicShape {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℤ E) :=
  ∃ (m : ℕ) (b : Basis (Fin m) ℤ M), Orthonormal ℝ (fun i => (b i : E))

def counterexamples (p n : ℕ) : Set ℝ :=
  {δ | 0 ≤ δ ∧
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
      (C : Submodule ℤ E) (_ : DiscreteTopology C) (_ : IsZLattice ℝ C)
      (S : Submodule ℤ E) (_ : DiscreteTopology S) (_ : IsZLattice ℝ S)
      (d : ℕ) (x : Profile C d) (y : Profile S d) (a b f : ℕ),
      x.Exact ∧ y.Exact ∧ x.width = y.width ∧ x.mean = y.mean ∧
      (∀ i, CubicShape (x.normalized i)) ∧ (∀ i, x.width i ≤ n) ∧
      (∀ i j : Fin d, j.val = i.val + 1 → Real.logb 2 p - (x.mean j - x.mean i) ≤ δ) ∧
      (∃ i j : Fin d, j.val = i.val + 1 ∧ Real.logb 2 p - (x.mean j - x.mean i) = δ) ∧
      Count (Walk C p (multiple p C)) f ∧ Count (Walk S p (multiple p S)) f ∧ 0 < f ∧
      Count (Profile.survivors C p) a ∧ Count (Profile.survivors S p) b ∧
      (b : ℚ) / f < (a : ℚ) / f}

omit [Fact p.Prime] in
theorem loss_is_counterexample (loss : δ ∈ losses p n) : δ ∈ counterexamples p n := by
  obtain ⟨E,ag,ip,fd,ms,bs,M,ds,lt,k,v,U,c,obs⟩ := loss
  obtain ⟨C,c₁,c₂,S,s₁,s₂,a,b,f,⟨x,e,_,ex,xl,xr,x₀,x₁,cl,cr⟩,
    ⟨y,g,_,ey,yl,yr,y₀,y₁,_,_⟩,ca,cb,pos,sa,sb,strict⟩ := obs
  refine ⟨c.nonneg,Pair.Ambient k,_,_,_,_,_,C,c₁,c₂,S,s₁,s₂,2,x,y,a,b,f,
    ex,ey,?_,?_,?_,?_,?_,?_,ca,cb,pos,sa,sb,strict⟩
  · funext i
    fin_cases i
    · exact xl.trans yl.symm
    exact xr.trans yr.symm
  · funext i
    fin_cases i
    · exact x₀.trans y₀.symm
    exact x₁.trans y₁.symm
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [cl]
      exact ⟨_,_,Cubic.cube_orthonormal _⟩
    rw [cr]
    let B := Deformation.basis c.lower (le_refl (0:ℝ))
    let h := Pair.maps_image e (Deformation.lattice k 0)
    refine ⟨k,B.map h.transport,?_⟩
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [Basis.map_apply,Basis.map_apply]
    change inner ℝ (e (B i)) (e (B j)) = _
    rw [e.inner_map_map]
    unfold B
    rw [Deformation.basis_apply,Deformation.basis_apply]
    exact orthonormal_iff_ite.mp (Deformation.zero_frame k) i j
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact xl.le.trans (c.lower.le.trans c.upper)
    exact xr.le.trans c.upper
  · intro i j adj
    rw [show i = 0 by omega,show j = 1 by omega,x₀,x₁,sub_zero,sub_sub_cancel]
  exact ⟨0,1,rfl,by rw [x₀,x₁,sub_zero,sub_sub_cancel]⟩

/-- The probability radius is used only when the counterexample set
is nonempty. The theorem supplies that fact too. -/
theorem radius_upper (hn : 1 < n) (cut : (n : ℝ) * rho n < Real.logb 2 p) :
    (counterexamples p n).Nonempty ∧ sInf (counterexamples p n) ≤ rho n := by
  obtain ⟨δ,loss,_,_⟩ := arbitrarily_close hn cut (lt_add_one (rho n))
  refine ⟨⟨_,loss_is_counterexample loss⟩,?_⟩
  by_contra! h
  obtain ⟨η,hit,_,below⟩ := arbitrarily_close hn cut h
  exact below.not_ge (csInf_le ⟨0,fun _ x => x.1⟩ (loss_is_counterexample hit))

end Persistence.FirstLoss
