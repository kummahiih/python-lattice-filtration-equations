import Persistence.ShapeCube
import Persistence.SimplexRadius

/-! CCXXX §§1, 6–7. Radius bounds including the rank-two endpoint.
The lower bound excludes all ambient counterexamples with small
allowances, independently of the flag or the chosen cubic bases. -/
noncomputable section
namespace Persistence.FirstLoss
open FiniteIncidence Adaptation
variable {n p : ℕ} [Fact p.Prime] {δ : ℝ}

theorem obstruction_large (loss : δ ∈ counterexamples p n) :
    2 ≤ n ∧ 6*cTwo / (5*(n:ℝ)-4) ≤ δ := by
  obtain ⟨_,E,ag,ip,fd,ms,bs,C,dc,lc,S,ds,ls,d,x,y,a,b,f,
    hx,hy,r,m,c,cap,budget,_,_,_,pos,ca,cb,lt⟩ := loss
  have g := x.same_gap y m
  have bad : ¬ Cutoff p x.width x.gap := by
    intro cut
    have cc := (x.count_cube hx cut c a).mp ca
    have cut' : Cutoff p y.width y.gap := by rw [← r,← g]; exact cut
    obtain ⟨u,v,cu,cv,le⟩ := y.coordinate_minimum hy cut'
    rw [r,g] at cc
    have ab : a ≤ b := (cc.unique cu).le.trans (le.trans (cv.unique cb).le)
    exact lt.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast ab) (by positivity))
  unfold Cutoff at bad
  push Not at bad
  obtain ⟨i,j,_,adj,two,low⟩ := bad
  have bound := max_le (cap i) (cap j)
  have pl : (2:ℝ) ≤ max (x.width i : ℝ) (x.width j : ℝ) := by exact_mod_cast two
  have pu : max (x.width i : ℝ) (x.width j : ℝ) ≤ (n:ℝ) := by exact_mod_cast bound
  rw [x.gap_at i j adj] at low
  exact ⟨two.trans bound,(div_le_div_of_nonneg_left (by linarith [constants.1])
    (by linarith : 0 < 5 * max (x.width i : ℝ) (x.width j : ℝ) - 4)
    (by linarith)).trans (low.trans (budget i j adj))⟩

theorem radius_one (p : ℕ) [Fact p.Prime] : counterexamples p 1 = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun _ loss => (by decide : ¬ 2 ≤ 1) (obstruction_large loss).1

theorem radius_bounds (p : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    (counterexamples p n).Nonempty ∧
    6*cTwo / (5*(n:ℝ)-4) ≤ sInf (counterexamples p n) ∧
    ∀ k, 2 ≤ k → k ≤ n → circuitConstant k ∈ counterexamples p n ∧
      sInf (counterexamples p n) ≤ circuitConstant k := by
  have ne : (counterexamples p n).Nonempty := ⟨_,(radius_simplex (by decide : 1 < 2) hn).1⟩
  exact ⟨ne,le_csInf ne (fun _ loss => (obstruction_large loss).2),
    fun _ hk kn => radius_simplex hk kn⟩

theorem radius_two (p : ℕ) [Fact p.Prime] :
    IsLeast (counterexamples p 2) cTwo ∧ sInf (counterexamples p 2) = cTwo := by
  have eq : circuitConstant 2 = cTwo := by norm_num [circuitConstant,cTwo]
  have low : IsLeast (counterexamples p 2) cTwo := by
    refine ⟨eq ▸ (radius_simplex (p:=p) (by decide : 1 < 2) (le_refl 2)).1,?_⟩
    intro δ h
    have l := (obstruction_large h).2
    norm_num at l
    linarith
  exact ⟨low,low.csInf_eq⟩

end Persistence.FirstLoss
