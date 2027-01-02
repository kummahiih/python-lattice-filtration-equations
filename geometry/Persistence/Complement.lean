import Persistence.AdjacentMass

/-!
CCXXIX §6. The adjacent-pair bound and the cumulative-rank
complement bound, including strictness with any additional grade.
-/
noncomputable section
namespace Persistence.Profile

open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Schedule rankList Count gauss flags)
open Split (Walk multiple)

variable {p : ℕ} [Fact p.Prime]

private theorem gauss_pos (n m : ℕ) : 0 < gauss p n m := by
  have h := PrimeFlags.flags_positive (prime p) (n+m)
  rw [← PrimeFlags.gaussian_normalization (prime p)] at h
  exact Nat.pos_of_mul_pos_right h

private theorem commute (n m : ℕ) : gauss p n m = gauss p m n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (PrimeFlags.flags_positive (prime p) n)
    (PrimeFlags.flags_positive (prime p) m))
  rw [PrimeFlags.gaussian_normalization (prime p),mul_comm (flags p n),
    PrimeFlags.gaussian_normalization (prime p),add_comm n m]

private theorem bound_strict {n : ℕ} (hn : 0 < n) :
    StrictMono (fun m => 1 - (p:ℚ) ^ (n*m) / gauss p n m) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have step : p^n * gauss p n m < gauss p n (m+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    conv_rhs => rw [gauss]
    exact lt_add_of_pos_left _ (gauss_pos _ _)
  have pos (k) : 0 < (gauss p n k : ℚ) := by exact_mod_cast gauss_pos (p:=p) n k
  have pp : 0 < (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [sub_lt_sub_iff_left,div_lt_div_iff₀ (pos _) (pos _),Nat.mul_succ,pow_add,mul_assoc]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast step) (pow_pos pp _)

private theorem compare_complement {a b n m : ℕ} (pa : 0 < a) (pb : 0 < b)
    (an : a ≤ n) (bm : b ≤ m) :
    1 - (p:ℚ)^(a*b) / gauss p a b ≤ 1 - (p:ℚ)^(n*m) / gauss p n m ∧
    (a < n ∨ b < m → 1 - (p:ℚ)^(a*b) / gauss p a b < 1 - (p:ℚ)^(n*m) / gauss p n m) := by
  have f := bound_strict (p:=p) pb
  have g := bound_strict (p:=p) (pa.trans_le an)
  have mono := f.monotone an
  have strict := fun h : a < n => f h
  dsimp only at mono strict
  rw [commute b a,commute b n,mul_comm b a,mul_comm b n] at mono strict
  exact ⟨mono.trans (g.monotone bm),fun h => h.elim
    (fun l => (strict l).trans_le (g.monotone bm)) (fun l => mono.trans_lt (g l))⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {d : ℕ} (z : Profile M d)

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem avoids_bound (i j : Fin d) (adj : j.val = i.val+1)
    (vul : vulnerable p z.gap i) :
    scheduleProbability p (rankList z.width) (z.avoids p) ≤
      1 - (p:ℚ) ^ (z.width i * z.width j) / gauss p (z.width i) (z.width j) := by
  apply separated_bound (prime p) _ i j adj
  rintro w hw pass ⟨x,y,rfl,out,miss⟩
  have all : (x ++ y).count i.val = z.width i :=
    (congrFun ((PrimeFlags.schedule_counts _ _).mp hw) i.val).trans (rank_entry _ _)
  rw [List.count_append,List.count_eq_zero_of_not_mem out,zero_add] at all
  have h := pass y.reverse.length (by simp) i j adj vul
  rw [List.reverse_append,List.take_left,List.count_reverse,List.count_reverse,all,adj,
    List.count_eq_zero_of_not_mem miss] at h
  exact h rfl rfl

/-- Cumulative rank r is the rank of the actual old span at the tested
boundary. The adjacent estimate is strictly stronger with a third grade. -/
theorem complement_bound (h : z.Exact) (i j : Fin d) (adj : j.val = i.val+1)
    (vul : vulnerable p z.gap i) :
    let r := finrank ℝ (z.F i.succ)
    let m := finrank ℝ E - r
    ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
      (a : ℚ) / f ≤ 1 - (p:ℚ) ^ (z.width i * z.width j) / gauss p (z.width i) (z.width j) ∧
      (a : ℚ) / f ≤ 1 - (p:ℚ) ^ (r * m) / gauss p r m ∧
      (2 < d → (a : ℚ) / f < 1 - (p:ℚ) ^ (r * m) / gauss p r m) := by
  intro r m
  obtain ⟨a,f,all,pos,good,_,hi,ok,_⟩ := z.mean_probability h p
  have pair := hi.trans (ok.trans (z.avoids_bound i j adj vul))
  have tie : j.castSucc = i.succ := Fin.ext adj
  have left : z.width i + finrank ℝ (z.F i.castSucc) = r := block_rank (z.step i).le
  have right : z.width j + r = finrank ℝ (z.F j.succ) := by
    have e : z.width j + finrank ℝ (z.F j.castSucc) = finrank ℝ (z.F j.succ) :=
      block_rank (z.step j).le
    rwa [tie] at e
  have top : finrank ℝ (z.F j.succ) ≤ finrank ℝ E := Submodule.finrank_le _
  have bound := compare_complement (p:=p) (z.width_pos i) (z.width_pos j)
    (show z.width i ≤ r by omega) (show z.width j ≤ m by omega)
  refine ⟨a,f,all,pos,good,pair,pair.trans bound.1,fun more => pair.trans_lt (bound.2 ?_)⟩
  by_cases start : i.val = 0
  · have edge : j.succ < Fin.last d := by change j.val+1 < d; omega
    have lt := finrank_lt_finrank_of_lt (z.mono edge)
    rw [z.last,finrank_top] at lt
    omega
  have edge : 0 < i.castSucc := by change 0 < i.val; omega
  have lt := finrank_lt_finrank_of_lt (z.mono edge)
  rw [z.first,finrank_bot] at lt
  omega

end Persistence.Profile
