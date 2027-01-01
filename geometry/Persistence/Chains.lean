import Persistence.Coordinates
import Persistence.Index
import Persistence.Endpoints

/-! Transport of the embedded subgroup experiment, including skew lifts. -/
noncomputable section
namespace Persistence
open Module Submodule LatticeFiltration.PrimeFlags
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M N : Submodule ℤ E} {U : Submodule ℝ E} {I J : Type} {p : ℕ}

namespace Split
variable (s : Split M U I J)

theorem section_eq (Z : Mixed p I J) :
    sect (realize s.linMap Z) U = realize s.left (first Z) := by
  ext z
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,h⟩
    obtain ⟨x,y,rfl⟩ := decompose w
    obtain rfl := (s.cut x y).mp h
    exact ⟨x,hw,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨_,hx,rfl⟩,(s.cut x origin).mpr rfl⟩

theorem projected_eq (Z : Mixed p I J) :
    quotient (realize s.linMap Z) U ⊤ = realize s.right (second Z) := by
  ext z
  constructor
  · intro h
    obtain ⟨_,⟨⟨w,hw,rfl⟩,_⟩,rfl⟩ := quotient_mem.mp h
    obtain ⟨x,y,rfl⟩ := decompose w
    exact ⟨y,⟨x,hw⟩,(s.right_eq x y).symm⟩
  · rintro ⟨y,⟨x,h⟩,rfl⟩
    exact quotient_mem.mpr ⟨_,⟨⟨_,h,rfl⟩,mem_top⟩,s.right_eq x y⟩


theorem decode (d : Between M N p) : realize s.linMap (s.encode d) = N := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w,h,rfl⟩
    exact h
  · intro z hz
    obtain ⟨w,rfl⟩ := s.span z (d.upper hz)
    exact ⟨w,hz,rfl⟩

theorem bounded (hp : 0 < p) (Z : Mixed p I J) : Between M (realize s.linMap Z) p := by
  refine ⟨hp,?_,?_⟩
  · intro z hz
    obtain ⟨w,rfl⟩ := s.span z hz
    rw [← map_nsmul,mem_realize_apply s.inj]
    have e : LatticeFiltration.PrimeFlags.mul (p : ℤ) w = p • w := by
      funext i; simp [LatticeFiltration.PrimeFlags.mul]
    rw [← e]
    exact Z.multiples w
  · rintro _ ⟨w,h,rfl⟩
    exact (s.e w).property

theorem realizes_injective : Function.Injective (realize (p := p) s.linMap) := by
  intro X Y eq
  apply LatticeFiltration.PrimeFlags.ext
  intro x
  rw [← mem_realize_apply s.inj,← mem_realize_apply s.inj,eq]

def interval (hp : 0 < p) : Mixed p I J ≃ {N // Between M N p} where
  toFun Z := ⟨_,s.bounded hp Z⟩
  invFun N := s.encode N.2
  left_inv _ := s.realizes_injective (s.decode _)
  right_inv _ := Subtype.ext (s.decode _)


theorem full_range :
    realize s.linMap (LatticeFiltration.PrimeFlags.top p _) = M := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    exact (s.e x).property
  · intro z hz
    obtain ⟨w,rfl⟩ := s.span z hz
    exact ⟨w,trivial,rfl⟩

def multiple (p : ℕ) (M : Submodule ℤ E) :=
  M.map (p • (LinearMap.id : E →ₗ[ℤ] E))

theorem bottom_range :
    realize s.linMap (bottom p _) = multiple p M := by
  apply le_antisymm
  · rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    refine ⟨_,(s.e w).property,?_⟩
    change p • s.linMap w = _
    rw [← map_nsmul]
    congr 1
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,rfl⟩ := s.span z hz
    refine ⟨_,⟨w,rfl⟩,?_⟩
    change _ = p • s.linMap w
    rw [← map_nsmul]
    congr 1

/-- Ascending order, omitting the fixed bottom. No basis appears here. -/
def Walk (M : Submodule ℤ E) (p : ℕ) : Submodule ℤ E → List (Submodule ℤ E) → Prop
  | N, [] => N = M
  | N, L :: tail => N ≤ L ∧ N.toAddSubgroup.relIndex L.toAddSubgroup = p ∧ Walk M p L tail

theorem path_iff (hp : 0 < p) (Z : Mixed p I J) (zs : List (Mixed p I J)) :
    Path Z zs ↔ Walk M p (realize s.linMap Z) (zs.map (realize s.linMap)) := by
  induction zs generalizing Z with
  | nil =>
    simp only [LatticeFiltration.PrimeFlags.Path,List.map_nil,Walk]
    exact ⟨fun h => h ▸ s.full_range,fun h => s.realizes_injective (h.trans s.full_range.symm)⟩
  | cons Y ys ih =>
    simp only [LatticeFiltration.PrimeFlags.Path,List.map_cons,Walk,Step,index_iff_relIndex s.inj hp,ih,and_assoc]

theorem walks (hp : 0 < p) (Z : Mixed p I J) (ns : List (Submodule ℤ E)) :
    Walk M p (realize s.linMap Z) ns ↔
      ∃ zs, Path Z zs ∧ zs.map (realize s.linMap) = ns := by
  constructor
  · intro h
    induction ns generalizing Z with
    | nil =>
      exact ⟨[],(s.path_iff hp Z []).mpr h,rfl⟩
    | cons N ns ih =>
      have ends (T : Submodule ℤ E) (xs) (a : Walk M p T xs) : T ≤ M := by
        clear ih h
        induction xs generalizing T with
        | nil => exact le_of_eq a
        | cons R _ k => exact a.1.trans (k R a.2.2)
      have d : Between M N p :=
        ⟨hp,fun z hz => h.1 ((s.bounded hp Z).lower z hz),ends _ _ h.2.2⟩
      obtain ⟨zs,_,eq⟩ := ih (s.encode d) (by rw [s.decode]; exact h.2.2)
      refine ⟨s.encode d :: zs,(s.path_iff hp Z _).mpr ?_,?_⟩
      · rwa [List.map_cons,s.decode,eq]
      · rw [List.map_cons,s.decode,eq]
  · rintro ⟨zs,h,rfl⟩
    exact (s.path_iff hp Z zs).mp h


theorem all_walks (hp : 0 < p) (ns : List (Submodule ℤ E)) :
    Walk M p (multiple p M) ns ↔
      ∃ zs, Valid p (I ⊕ J) zs ∧ zs.map (realize s.linMap) = ns := by
  rw [← s.bottom_range]
  exact s.walks hp _ ns

theorem transport {k : ℕ} {P : List (Mixed p I J) → Prop} (h : Count P k) :
    Count (fun ns => ∃ zs, P zs ∧ zs.map (realize s.linMap) = ns) k := by
  obtain ⟨r,nodup,all,size⟩ := h
  refine ⟨r.map (List.map (realize s.linMap)),
    nodup.map (List.map_injective_iff.mpr s.realizes_injective),?_,by simpa using size⟩
  intro ns
  simp only [List.mem_map,all]

theorem count_walks {m : ℕ} {ns : List ℕ} (a : Split M U (Coord m) (Blocks ns))
    (hp : LatticeFiltration.PrimeFlags.Prime p) :
    Count (Walk M p (multiple p M)) (flags p (m :: ns).sum) := by
  have count := (all_blocks hp (m :: ns)).card
  exact (a.transport count).congr (fun ns => (a.all_walks (Nat.zero_lt_of_lt hp.1) ns).symm)

theorem weighted_walks {m : ℕ} {ns w : List ℕ} (a : Split M U (Coord m) (Blocks ns))
    (hp : LatticeFiltration.PrimeFlags.Prime p) (c : Selection p (m :: ns))
    (hw : Schedule (m :: ns) w) :
    Count (fun ls => Walk M p (multiple p M) ls ∧
      ∃ zs, joint w c zs ∧ zs.map (realize a.linMap) = ls) (selected c * p ^ pairs w) := by
  have h := joint_law hp c hw
  refine (a.transport h.card).congr (fun ls => ⟨fun x => ⟨?_,x⟩,And.right⟩)
  obtain ⟨zs,ok,rfl⟩ := x
  exact (a.all_walks (Nat.zero_lt_of_lt hp.1) _).mpr ⟨zs,h.valid zs ok,rfl⟩

end Split
end Persistence
