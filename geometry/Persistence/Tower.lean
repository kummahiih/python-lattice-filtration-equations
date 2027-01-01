import Persistence.Pack
import Persistence.OnGrades
import Persistence.OnBlock

/-! Arrange all prescribed quotient coordinates in one integral basis.
The assertion holds on the entire modulus interval, independently of
the word or any random choice. -/
noncomputable section
namespace Persistence.Packing
open Module Submodule LatticeFiltration.PrimeFlags Persistence.FiniteIncidence
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U V W : Submodule ℝ E} {I J : Type} {p d : ℕ}

theorem arrange (p : ℕ) (F : Fin (d+1) → Submodule ℝ E) (mono : Monotone F)
    (last : F (Fin.last d) = ⊤) (r : Fin d → ℕ)
    (a : ∀ i, Chart (quotient M (F i.castSucc) (F i.succ)) (Fin (r i))) :
    ∃ c : Chart (quotient M (F 0) ⊤) (Blocks (rankList r)),
      ∀ S : Intermediate p (Blocks (rankList r)), ∀ i : Fin d,
        quotient (realize (flat c) S) (F i.castSucc) (F i.succ) =
          realize (flat (a i)) (onGrade r S i) := by
  induction d with
  | zero =>
    obtain ⟨c⟩ := final_chart (M := M) last
    exact ⟨c,fun _ i => i.elim0⟩
  | succ d ih =>
    let T := fun i : Fin (d+1) => F i.succ
    let s := fun i : Fin d => r i.succ
    have mt : Monotone T := fun _ _ h => mono (Fin.succ_le_succ_iff.mpr h)
    obtain ⟨b,hb⟩ := ih T mt last s (fun i => a i.succ)
    have : Finite (Blocks (rankList s)) := finite_blocks _
    have uv : F 0 ≤ T 0 := mono (Fin.zero_le _)
    obtain ⟨c,hc⟩ := attach (p := p) uv (change (a 0) (toCoord (r 0))) b
    refine ⟨c,?_⟩
    intro S i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hc S).1.trans (realize_change (a 0) (toCoord (r 0)) _)
    · have h := hb (second (I := LatticeFiltration.PrimeFlags.Coord (r 0)) S) j
      rw [← (hc S).2] at h
      rw [successive _ (mt (Fin.zero_le j.castSucc)) (mt (Fin.castSucc_le_succ j))] at h
      exact h


def expand (uv : U ≤ V) : onBlock M U V ≃ₗ[ℤ] quotient M U V :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨x.val.val,x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : quotient M U V => z.val) h)), by
      intro y
      have m : (y : E) ∈ block U V := by
        obtain ⟨z,hz,e⟩ := quotient_mem.mp y.2
        rw [← e]
        exact (mem_block uv).mpr hz.2
      exact ⟨⟨⟨y.val,m⟩,y.2⟩,rfl⟩⟩

theorem in_block (uv : U ≤ V) (b : Chart (onBlock M U V) I)
    (S : Intermediate p I) (e : quotient N U V = realize (flat (b.trans (expand uv))) S) :
    onBlock N U V = realize (flat b) S := by
  ext x
  change x.val ∈ quotient N U V ↔ _
  rw [e]
  constructor
  · rintro ⟨z,hz,eq⟩
    exact ⟨z,hz,Subtype.ext eq⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,rfl⟩

theorem whole (p : ℕ) (F : Fin (d+1) → Submodule ℝ E) (mono : Monotone F)
    (first : F 0 = ⊥) (last : F (Fin.last d) = ⊤) (r : Fin d → ℕ)
    (b : ∀ i, Chart (onBlock M (F i.castSucc) (F i.succ)) (Fin (r i))) :
    ∃ c : Chart M (Blocks (rankList r)),
      ∀ S : Intermediate p (Blocks (rankList r)), ∀ i : Fin d,
        onBlock (realize (flat c) S) (F i.castSucc) (F i.succ) =
          realize (flat (b i)) (onGrade r S i) := by
  have eq : quotient M (F 0) ⊤ = M := by
    rw [first,bottom_quotient]
    ext x
    simp [sect]
  have uv (i : Fin d) : F i.castSucc ≤ F i.succ := mono (Fin.castSucc_le_succ i)
  obtain ⟨a,ha⟩ := arrange (M := M) p F mono last r (fun i => (b i).trans (expand (uv i)))
  exact ⟨a.trans (LinearEquiv.ofEq _ _ eq),fun S i => in_block (uv i) (b i) _ (ha S i)⟩

end Persistence.Packing
