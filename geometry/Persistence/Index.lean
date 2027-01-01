import Mathlib.Algebra.Module.ZLattice.Covolume
import LatticeFiltration.PrimeFlags

/-!
The actual index in an integral coordinate lattice. Cosets represented
by coordinate differences correspond to the ordinary quotient of the
larger realized subgroup by the smaller one.
-/
namespace Persistence
open LatticeFiltration.PrimeFlags

variable {I E : Type} [AddCommGroup E] [Module ℤ E] {p : ℕ}

def realize (f : (I → ℤ) →ₗ[ℤ] E) (S : Intermediate p I) : Submodule ℤ E where
  carrier := {y | ∃ x, S.mem x ∧ f x = y}
  zero_mem' := ⟨0,S.zero,map_zero f⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,S.add hx hy,map_add f x y⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    refine ⟨a • x,S.scale hx a,?_⟩
    exact f.map_smul' a x

theorem mem_realize {f : (I → ℤ) →ₗ[ℤ] E} {S : Intermediate p I} {y : E} :
    y ∈ realize f S ↔ ∃ x, S.mem x ∧ f x = y := Iff.rfl

variable {f : (I → ℤ) →ₗ[ℤ] E} {S T : Intermediate p I} {n : ℕ}

theorem mem_realize_apply (hf : Function.Injective f) (S : Intermediate p I) (x : Vec I) :
    f x ∈ realize f S ↔ S.mem x := by
  rw [mem_realize]
  exact ⟨fun ⟨_,hy,e⟩ => hf e ▸ hy, fun h => ⟨x,h,rfl⟩⟩

theorem incl_iff_le (hf : Function.Injective f) :
    Incl S T ↔ realize f S ≤ realize f T := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact ⟨x,h hx,rfl⟩
  · exact fun h x hx => (mem_realize_apply hf T x).mp (h ⟨x,hx,rfl⟩)

private abbrev Coset (f : (I → ℤ) →ₗ[ℤ] E) (S T : Intermediate p I) :=
  (realize f T).toAddSubgroup ⧸
    (realize f S).toAddSubgroup.addSubgroupOf (realize f T).toAddSubgroup

private noncomputable def cls (f : (I → ℤ) →ₗ[ℤ] E) (S T : Intermediate p I) (x : Vec I) :
    Coset f S T := by
  classical
  exact if hx : T.mem x then
    QuotientAddGroup.mk (⟨f x, ⟨x,hx,rfl⟩⟩ : (realize f T).toAddSubgroup)
  else 0

private theorem eq_cls (hf : Function.Injective f) {x y : Vec I}
    (hx : T.mem x) (hy : T.mem y) :
    cls f S T x = cls f S T y ↔ S.mem (diff x y) := by
  classical
  unfold cls
  rw [dite_eq_left hx,dite_eq_left hy,QuotientAddGroup.eq_iff_sub_mem]
  change f x - f y ∈ realize f S ↔ _
  rw [← map_sub]
  exact mem_realize_apply hf S (x-y)

private theorem represents (f : (I → ℤ) →ₗ[ℤ] E) (S T : Intermediate p I)
    (c : Coset f S T) : ∃ x, T.mem x ∧ cls f S T x = c := by
  classical
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨x,hx,e⟩ := mem_realize.mp t.property
  refine ⟨x,hx,?_⟩
  rw [cls,dite_eq_left hx]
  exact congrArg QuotientAddGroup.mk (Subtype.ext e)

/-- For positive index, enumerating distinct cosets in integral
coordinates is equivalent to the subgroup index in the ambient module.
The positivity excludes the zero value reserved for infinite index. -/
theorem index_iff_relIndex (hf : Function.Injective f) (hn : 0 < n) :
    Index S T n ↔ realize f S ≤ realize f T ∧
      (realize f S).toAddSubgroup.relIndex (realize f T).toAddSubgroup = n := by
  classical
  rw [Index, incl_iff_le hf]
  refine and_congr_right fun _ => ?_
  change (∃ r, Reps S T r ∧ r.length = n) ↔ Nat.card (Coset f S T) = n
  constructor
  · rintro ⟨r,hr,rfl⟩
    have nd : (r.map (cls f S T)).Nodup := by
      apply List.pairwise_map.mpr
      exact hr.apart.imp_of_mem fun {x y} hx hy sep e =>
        sep ((eq_cls hf (hr.inside x hx) (hr.inside y hy)).mp e)
    have all : ∀ c, c ∈ r.map (cls f S T) := by
      intro c
      obtain ⟨x,hx,rfl⟩ := represents f S T c
      obtain ⟨y,hy,same⟩ := hr.cover x hx
      exact List.mem_map.mpr ⟨y,hy,((eq_cls hf hx (hr.inside y hy)).mpr same).symm⟩
    let := Fintype.ofList _ all
    have e : (r.map (cls f S T)).toFinset = Finset.univ := by ext c; simp [all]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← e, List.toFinset_card_of_nodup nd,
      List.length_map]
  · intro h
    have : Finite (Coset f S T) := Nat.finite_of_card_ne_zero (h.symm ▸ hn.ne')
    let := Fintype.ofFinite (Coset f S T)
    choose pick inside pick_eq using represents f S T
    let L := (Finset.univ : Finset (Coset f S T)).toList
    refine ⟨L.map pick, ⟨?_,?_,?_⟩, ?_⟩
    · intro x hx
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
      exact inside c
    · intro x hx
      refine ⟨pick (cls f S T x), List.mem_map.mpr ⟨_, by simp [L],rfl⟩,?_⟩
      exact (eq_cls hf hx (inside _)).mp (pick_eq _).symm
    · apply List.pairwise_map.mpr
      have nd : L.Nodup := Finset.nodup_toList _
      refine nd.imp fun {a b} ne same => ne ?_
      have e := (eq_cls hf (inside a) (inside b)).mpr same
      rwa [pick_eq,pick_eq] at e
    · rw [Nat.card_eq_fintype_card] at h
      simpa [L] using h

end Persistence
