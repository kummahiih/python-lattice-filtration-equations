import Persistence.FlagReplay
import Persistence.PriceTests

/-! CCXXX Theorem 10.1. Bind the executable finite reference sums to
walks in every Euclidean realization of the same rational profile. -/
namespace Persistence.Replay
open LatticeFiltration FlagRepresentatives FiniteIncidence Profile
open PrimeFlags (rankList flags Count)
open Split (Walk multiple)
variable {d : ℕ}

structure Result where
  lo : ℚ
  hi : ℚ
  cubic : Bool
  deriving DecidableEq

def Result.exact (c : Result) := decide (c.lo = c.hi)

def run (p : ℕ) [Fact p.Prime] (r : Fin d → ℕ) (A : Fin d → ℚ) : Result :=
  ⟨lower p r A,upper p r A,decide (∀ i, exposed r A p i → certified r A p i)⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {A : Fin d → ℚ} (z : Profile M d) (h : z.Exact) (data : z.BoundInput A)
    (p : ℕ) [Fact p.Prime]

def Sound (z : Profile M d) (p : ℕ) (A : Fin d → ℚ) (c : Result) : Prop :=
  ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
    c.lo ≤ (a:ℚ) / f ∧ (a:ℚ) / f ≤ c.hi ∧
    (c.exact = true → (a:ℚ) / f = c.lo) ∧
    (c.cubic = true → ∃ b : ℕ, Count (Walk z.competitor p (multiple p z.competitor)) f ∧
      Count (survivors z.competitor p) b ∧ (b:ℚ) / f = c.lo ∧
      ∃ y : Profile z.competitor d, y.Exact ∧ y.F = z.F ∧ y.mean = z.mean ∧
        y.width = z.width ∧ y.BoundInput A ∧ y.normalized = cubes y.spaces)

include h data

private theorem tested (n : ℕ) :
    Count (survivors M p) n ↔ Count (z.tested p (exposed z.width A p)) n := by
  rw [z.vulnerable_iff h p]
  have eq : z.tested p (vulnerable p z.gap) = z.tested p (exposed z.width A p) := by
    funext ns
    apply propext
    unfold Profile.tested
    apply and_congr_right
    intro _
    apply forall_congr'
    intro N
    apply forall_congr'
    intro _
    exact ⟨fun pass i j e a => pass i j ((z.exposed_iff h data p i j a).mp e) a,
      fun pass i j e a => pass i j ((z.exposed_iff h data p i j a).mpr e) a⟩
  rw [eq]

theorem sound : Sound z p A (run p z.width A) := by
  have pos (i j : Fin d) (adj : j.val = i.val + 1) : 0 < z.gap i := by
    rw [z.gap_at i j adj]
    exact sub_pos.mpr (z.increasing h (by omega))
  have q := z.qualifies_certified h data p
  let risk := exposed z.width A p
  obtain ⟨l,a,left,right,le⟩ := mixed_lower (z.semistable h) z.positive (chart z.basis p) q pos risk
  have eq := left.unique (good_count A)
  have yes := (tested z h data p a).mpr ((z.count_tested z.basis p risk a).mpr right)
  have low : (run p z.width A).lo ≤ (a:ℚ) / flags p (rankList z.width).sum := by
    change lower p z.width A ≤ _
    rw [lower,← eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have hi : (a:ℚ) / flags p (rankList z.width).sum ≤ (run p z.width A).hi := by
    obtain ⟨b,f,total,_,seen,_,bound,_⟩ := z.mean_probability h p
    rw [yes.unique seen, (z.total p).unique total]
    change _ ≤ upper p z.width A
    rwa [upper_eq,z.upperTest_eq h data p]
  refine ⟨a,_,z.total p,PrimeFlags.flags_positive (prime p) _,yes,low,hi,?_,?_⟩
  · intro same
    exact le_antisymm (hi.trans_eq (of_decide_eq_true same).symm) low
  intro flag
  have all : ∀ i, risk i → certified z.width A p i := of_decide_eq_true flag
  have cube := mixed_cubic z.positive q (risk:=risk) (fun i _ v _ => all i v)
  rw [cube] at left
  have ok := (z.count_reference h p risk l).mpr left
  have survive := (tested (z.reference h) (z.reference_exact h) (z.reference_input h data) p l).mpr ok
  exact ⟨l,(z.reference h).total p,survive,by rw [eq]; rfl,
    z.reference h,z.reference_exact h,rfl,z.reference_mean h,rfl,z.reference_input h data,
    z.reference_shape h⟩

end Persistence.Replay
