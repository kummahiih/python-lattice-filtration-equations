import Persistence.PaymentMatrix
import Persistence.Transfer
import Persistence.ColumnComparison
import Persistence.Tail
import Persistence.PairAmbient
import Persistence.AmbientTests

/-!
CCXXX §7. The simplex gives strictly lower survival probability
on actual walks for every prime. Each scheduled word has a weak
comparison. The word with k-1 earlier right drops is strict.
-/
noncomputable section
namespace Persistence.Payment
open Module Adaptation FiniteIncidence LatticeFiltration
open PrimeFlags (ChainTuple Schedule Count AmbientEvent flags)
open Split (Walk multiple)
variable {k p : ℕ} [Fact p.Prime] [NeZero k]

/-- Count the uniform internal tuples conditional on a scheduled word. -/
theorem conditional (hk : 1 < k) {w : List ℕ} (hw : Schedule [1,k] w) :
    ∃ a b, Count (cube hk p w) a ∧ Count (simplex k p w) b ∧ b ≤ a ∧
      (w.reverse = Pair.deletion k (k-1) → b < a) := by
  classical
  have count (P : ChainTuple p ![1,k] → Prop) :=
    PrimeFlags.count_predicate (Packing.tuples (prime p) ![1,k]).toList
      (Finset.nodup_toList _) (fun L => Finset.mem_toList.mpr (Packing.mem_tuples _ L)) P
  have cc := count (cube hk p w)
  have cs := count (simplex k p w)
  refine ⟨_,_,cc,cs,?_,?_⟩
  · by_cases cut : (k : ℝ) * circuitConstant k < Real.logb 2 p
    · exact cs.subset_le cc (cover hk cut hw)
    let m := ⌊(k:ℝ) * circuitConstant k / Real.logb 2 p⌋₊
    have hm : 1 ≤ m := by
      have pl : 0 < Real.logb 2 p := Real.logb_pos (by norm_num)
        (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      apply Nat.le_floor
      rw [Nat.cast_one,le_div_iff₀ pl,one_mul]
      exact le_of_not_gt cut
    obtain ⟨h,le,word⟩ := Pair.form hw
    rcases le_or_gt h m with low|high
    · exact cs.subset_le cc fun L good => (early hk hm rfl le low word L good).elim
    by_cases slack : h+5 ≤ k
    · exact transfer le _ _ _ _ cs cc (Compete m (needed k p)) Extra
        (fun L v _ => on_columns hk hm rfl word L v)
        (columns _ hm high slack (tail hk hm rfl high))
    exact cs.subset_le cc (late hk hm rfl le (by omega) word)
  intro eq
  have sub := final_cover (p:=p) hk eq
  obtain ⟨L,yes,no⟩ := extra (p:=p) hk eq
  apply (cs.disjoint (Count.single L) (by rintro _ a rfl; exact no a)).subset_le cc
  rintro X (h|rfl)
  · exact sub X h
  exact yes

omit [NeZero k] in
theorem strict_schedule (k : ℕ) :
    Schedule [1,k] (Pair.deletion k (k-1)).reverse := by
  rw [PrimeFlags.schedule_counts]
  funext i
  rw [PrimeFlags.counts,List.count_reverse]
  rcases i with _|_|i
  · simp [PrimeFlags.rankAt,Pair.deletion,List.count_replicate,List.count_append]
  · simp [PrimeFlags.rankAt,Pair.deletion,List.count_append]
  · simp [PrimeFlags.rankAt,Pair.deletion,List.count_replicate,List.count_append]

theorem strict_count (hk : 1 < k)
    {a b : ℕ} (cc : Count (AmbientEvent (prime p) (cube hk p)) a)
    (cs : Count (AmbientEvent (prime p) (simplex k p)) b) : b < a := by
  let w := (Pair.deletion k (k-1)).reverse
  have hw : Schedule (PrimeFlags.rankList ![1,k]) w := strict_schedule k
  obtain ⟨L,_,no⟩ := extra (p:=p) hk (List.reverse_reverse _)
  have paths := (PrimeFlags.joint_law (prime p) (PrimeFlags.point (prime p) L) hw).card
  rw [PrimeFlags.point_count,Nat.one_mul] at paths
  let R (v : List ℕ) (K : ChainTuple p ![1,k]) := simplex k p v K ∨ (v = w ∧ K = L)
  have cmp : PrimeFlags.NoMore (AmbientEvent (prime p) R)
      (AmbientEvent (prime p) (cube hk p)) := by
    apply PrimeFlags.recombine
    intro v hv
    obtain ⟨x,y,c,s,le,strict⟩ := conditional (p:=p) hk hv
    by_cases e : v = w
    · subst v
      have add := s.disjoint (Count.single L) (by rintro _ a rfl; exact no a)
      exact ⟨y+1,x,add.congr (by intro K; simp [R]),c,strict (List.reverse_reverse _)⟩
    exact ⟨y,x,s.congr (by intro K; simp [R,e]),c,le⟩
  obtain ⟨i,j,r,t,le⟩ := cmp
  have inc := (cs.disjoint paths (by
    rintro z ⟨v,hv,K,hk,tag⟩ hit
    obtain ⟨rfl,rfl⟩ := PrimeFlags.point_unique (prime p) hv hw tag hit
    exact no hk)).subset_le r (by
      rintro z (⟨v,hv,K,ok,tag⟩|hit)
      · exact ⟨v,hv,K,Or.inl ok,tag⟩
      exact ⟨w,hw,L,Or.inr ⟨rfl,rfl⟩,hit⟩)
  have := t.unique cc
  have pos : 0 < p ^ PrimeFlags.pairs w := pow_pos (Fact.out : p.Prime).pos _
  omega

/-- Both shapes have the same location, widths and slopes of the
canonical vertices. The normalized right lattice is specified up to
linear isometry. -/
def realizes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p k : ℕ) (S : Submodule ℤ E) (M : Submodule ℤ (Pair.Ambient k))
    [DiscreteTopology M] [IsZLattice ℝ M] :=
  ∃ (z : Profile M 2) (e : E ≃ₗᵢ[ℝ] (z.piece 1)),
    z.F = Pair.flag k ∧ z.Exact ∧ z.width 0 = 1 ∧ z.width 1 = k ∧
    z.mean 0 = 0 ∧ z.mean 1 = Real.logb 2 p - circuitConstant k ∧
    z.normalized 0 = Cubic.cube _ ∧ z.normalized 1 = Pair.image e S

def Obstruction (p k : ℕ) :=
  ∃ (C : Submodule ℤ (Pair.Ambient k)) (_ : DiscreteTopology C) (_ : IsZLattice ℝ C)
    (S : Submodule ℤ (Pair.Ambient k)) (_ : DiscreteTopology S) (_ : IsZLattice ℝ S)
    (a b f : ℕ),
    realizes p k (Deformation.lattice k 0) C ∧ realizes p k (Simplex.lattice k) S ∧
    Count (Walk C p (multiple p C)) f ∧ Count (Walk S p (multiple p S)) f ∧ 0 < f ∧
    Count (Profile.survivors C p) a ∧ Count (Profile.survivors S p) b ∧
    (b : ℚ) / f < (a : ℚ) / f

omit [NeZero k] in
theorem obstruction (hk : 1 < k) :
    Obstruction p k := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (0 ≤ (0:ℝ)) := ⟨le_rfl⟩
  let : NeZero k := ⟨by omega⟩
  have pos := sub_pos.mpr (constant_lt (p:=p) hk)
  obtain ⟨C,c₁,c₂,x,e,cF,cE,cL,cR,cl,cr,cu,cv,c⟩ :=
    Pair.ambient (Deformation.basis hk (le_refl (0:ℝ)))
      (Deformation.normalized hk le_rfl zero_le_one) (by omega) pos
  obtain ⟨S,s₁,s₂,y,g,sF,sE,sL,sR,sl,sr,su,sv,s⟩ :=
    Pair.ambient (vertexBasis k) (Simplex.normalized k) (by omega) pos
  have cc := Packing.count_words (prime p) (cube hk p)
  have cs := Packing.count_words (prime p) (simplex k p)
  have total := PrimeFlags.flags_positive (prime p) (k+1)
  refine ⟨C,c₁,c₂,S,s₁,s₂,_,_,flags p (k+1),⟨x,e,cF,cE,cL,cR,cl,cr,cu,cv⟩,
    ⟨y,g,sF,sE,sL,sR,sl,sr,su,sv⟩,?_,?_,total,(c p _).mpr cc,(s p _).mpr cs,?_⟩
  · simpa only [Pair.Ambient,finrank_euclideanSpace_fin] using Profile.total_walks C p
  · simpa only [Pair.Ambient,finrank_euclideanSpace_fin] using Profile.total_walks S p
  exact div_lt_div_of_pos_right (by exact_mod_cast strict_count hk cc cs)
    (by exact_mod_cast total)

end Persistence.Payment
