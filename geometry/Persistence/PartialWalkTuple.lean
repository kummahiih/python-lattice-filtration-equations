import Persistence.PartialTransport

/-!
CCXXIX Proposition 9.1. Start from any tuple of actual partial paths
with the same number of steps. Build the allocation and compute the
mass, with or without the geometric tests, directly from that tuple.
-/
noncomputable section
namespace Persistence.Packing
open LatticeFiltration PrimeFlags FiniteIncidence
variable {d p k : ℕ} {r : Fin d → ℕ}

/-- Row sums in insertion order. Each column includes zero entries. -/
def rowTotals (k : ℕ) : {d : ℕ} → (Fin d → List ℕ) → List ℕ
  | 0, _ => List.replicate k 0
  | d+1, a => List.zipWith (· + ·) (a 0) (rowTotals k (fun i : Fin d => a i.succ))

/-- Each later grade insertion pays for the strictly future insertions
in the earlier grade. Equal-time pairs contribute nothing. -/
def skewExponent (k : ℕ) : {d : ℕ} → (Fin d → List ℕ) → ℕ
  | 0, _ => 0
  | d+1, a => skewExponent k (fun i : Fin d => a i.succ) +
      offDiagonal (a 0) (rowTotals k (fun i : Fin d => a i.succ))

theorem length_rowTotals (a : Fin d → List ℕ) (len : ∀ i, (a i).length = k) :
    (rowTotals k a).length = k := by
  induction d with
  | zero => simp [rowTotals]
  | succ d ih =>
    rw [rowTotals,List.length_zipWith,ih _ (fun i => len i.succ),len,min_self]

/-- Every independently chosen tuple defines a legal allocation. -/
theorem allocate_paths (a : Fin d → List ℕ) (len : ∀ i, (a i).length = k)
    (L : ∀ i, History p (PrimeFlags.Coord (r i)))
    (path : ∀ i, GradedPath (bottom p _) (L i) (a i)) :
    ∃ D : Allocation p (rankList r) (rowTotals k a) (skewExponent k a),
      ∀ zs, realizes D zs → ∀ i, zs.map (fun S => onGrade r S i) =
        (L i).map (reorder (toCoord (r i)).reverse) := by
  induction d with
  | zero => exact ⟨.nil k,fun _ _ i => Fin.elim0 i⟩
  | succ d ih =>
    let r' := fun i : Fin d => r i.succ
    let a' := fun i : Fin d => a i.succ
    have length' : ∀ i, (a' i).length = k := fun i => len i.succ
    obtain ⟨D,hit⟩ := ih (r:=r') a' length' (fun i => L i.succ) (fun i => path i.succ)
    have l := (len 0).trans (length_rowTotals a' length').symm
    refine ⟨.cons (path 0) l D,?_⟩
    intro zs ok i
    change Nested (bottom p _) zs ∧ zs.map first = L 0 ∧ realizes D (zs.map second) at ok
    cases i using Fin.cases with
    | zero =>
      have e := congrArg (List.map (reorder (toCoord (r 0)).reverse)) ok.2.1
      erw [List.map_map] at e
      exact e
    | succ i =>
      have e := hit (zs.map second) ok.2.2 i
      erw [List.map_map] at e
      exact e

end Persistence.Packing

namespace Persistence.Profile
open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (Allocation History Blocks rankList GradedPath Count realizes)
open Split (multiple)
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {d p k : ℕ} (z : Profile M d) [Fact p.Prime]

/-- Proposition 9.1 for arbitrary prescribed walks in the actual marked
pieces. Their local indices determine both the global indices and the
power of p. No ambient lift or compatibility premise is required. -/
theorem prescribed_paths (C : z.LocalPaths) (a : Fin d → List ℕ)
    (len : ∀ i, (a i).length = k)
    (path : ∀ i, partialWalk (z.grade i) p (multiple p (z.grade i)) (C i) (a i)) :
    let ds := rowTotals k a
    let t := skewExponent k a
    Count (fun ns => partialWalk M p (multiple p M) ns ds ∧ z.projectedPaths ns = C) (p ^ t) ∧
    Count (fun ns => z.partialRetained p ds ns ∧ z.projectedPaths ns = C)
      (if z.partialPass p C then p ^ t else 0) := by
  let b := fun i => shapeChart (z.basis i)
  let f := fun i => Packing.change (b i) (PrimeFlags.toCoord (z.width i))
  choose L valid mapL using fun i => (partial_iff (f i) _ _).mp (path i)
  obtain ⟨D,same⟩ := allocate_paths (r:=z.width) a len L valid
  obtain ⟨c,rep⟩ := z.represents z.basis p
  obtain ⟨xs,_,all,size⟩ := PrimeFlags.allocation_multiplicity (prime p) D
  have pos := pow_pos (Fact.out : p.Prime).pos (skewExponent k a)
  cases xs with
  | nil => simp at size; omega
  | cons zs xs =>
    have h := (all _).mp List.mem_cons_self
    have eq : z.projectedPaths (zs.map (realize (flat c))) = C := by
      funext i
      rw [projectedPaths,List.map_map,← mapL i]
      let g := realize (p:=p) (flat (b i))
      calc
        _ = (zs.map (fun S => onGrade z.width S i)).map g := by
          rw [List.map_map]
          exact List.map_congr_left (fun S _ => rep S i)
        _ = _ := by
          rw [same _ h i,List.map_map]
          exact List.map_congr_left (fun S _ =>
            (realize_change (b i) (PrimeFlags.toCoord (z.width i)) S).symm)
    have card := z.partial_multiplicity c rep D h
    dsimp only at card
    rw [eq] at card
    exact card

private theorem degree_total {I : Type} {n : ℕ} {a : List ℕ}
    (all : PrimeFlags.AllPaths p I n) {xs : History p I}
    (h : GradedPath (PrimeFlags.bottom p _) xs a) : a.sum = n := by
  obtain ⟨ys,_,hit,size⟩ := all.card
  have pos := PrimeFlags.flags_positive (prime p) n
  cases ys with
  | nil => simp at size; omega
  | cons zs ys =>
    have ok := (hit _).mp List.mem_cons_self
    have e := PrimeFlags.index_unique (PrimeFlags.graded_index h) (PrimeFlags.path_index ok)
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le e).trans (all.size _ ok)

/-- Column sums and the total exponent follow from the actual endpoints. -/
theorem prescribed_totals (C : z.LocalPaths) (a : Fin d → List ℕ)
    (len : ∀ i, (a i).length = k)
    (path : ∀ i, partialWalk (z.grade i) p (multiple p (z.grade i)) (C i) (a i)) :
    (∀ i, (a i).sum = z.width i) ∧ (rowTotals k a).sum = finrank ℝ E := by
  constructor
  · intro i
    let c := Packing.change (shapeChart (z.basis i)) (PrimeFlags.toCoord (z.width i))
    obtain ⟨xs,h,_⟩ := (partial_iff c _ _).mp (path i)
    exact degree_total (PrimeFlags.all_coordinates (prime p) _) h
  obtain ⟨xs,_,hit,size⟩ := (z.prescribed_paths C a len path).1
  have pos := pow_pos (Fact.out : p.Prime).pos (skewExponent k a)
  cases xs with
  | nil => simp at size; omega
  | cons ns xs =>
    obtain ⟨c,_⟩ := z.represents z.basis p
    have walk := ((hit _).mp List.mem_cons_self).1
    obtain ⟨zs,h,_⟩ := (partial_iff c _ _).mp walk
    exact (degree_total (PrimeFlags.all_blocks (prime p) _) h).trans z.dimension

private theorem reverse_mass (ds : List ℕ) :
    PrimeFlags.multinomial p ds.reverse = PrimeFlags.multinomial p ds := by
  have prod (xs : List ℕ) : PrimeFlags.internal p xs = (xs.map (PrimeFlags.flags p)).prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [PrimeFlags.internal,ih,List.map_cons,List.prod_cons]
  rw [PrimeFlags.gaussian_quotient (prime p),PrimeFlags.gaussian_quotient (prime p),
    List.sum_reverse,prod,prod,List.map_reverse,List.prod_reverse]

/-- With the prescribed drop sizes in deletion order the denominator
is the same Gaussian multinomial. -/
theorem partial_drops (ds : List ℕ) (sum : finrank ℝ E = ds.sum)
    (p : ℕ) [Fact p.Prime] (z : Profile M d) :
    Count (fun ns => partialWalk M p (multiple p M) ns ds.reverse)
      (PrimeFlags.multinomial p ds) := by
  rw [← reverse_mass]
  exact partial_total p (sum.trans (List.sum_reverse ds).symm) z

end Persistence.Profile
