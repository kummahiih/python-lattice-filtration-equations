import LatticeFiltration.Sieve.Filters
import LatticeFiltration.DivisibilityMinimum

/-! Lower bounds for *every* valid deletion. Products refer to occurrences
    in the upstream positive term language, including nested products. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite
open GraphAlgebra DivisibilityMinimum

def arc (X : Expr) (x y : Nat) := X.graph.edges (.atom x) (.atom y)
def DivEdge (x y : Nat) := adj x y = 1

/-- An admissible sieve can choose any proper non-unit divisor.
    It may keep additional divisibility edges. -/
structure SieveTerm (N : Nat) (X : Expr) : Prop where
  valid : ∀ i j, arc X i j → DivEdge i j
  mark : ∀ n, 1 < n → n ≤ N → ¬ Prime n →
    ∃ i, 1 < i ∧ i < n ∧ i ∣ n ∧ arc X i n

def BothWays (X : Expr) := ∀ i j, arc X i j → arc X j i

def Active (N p : Nat) := Prime p ∧ p*p ≤ N

def up (p : Nat) : Edge := (p,p*p)
def back (p : Nat) : Edge := (p*p,p)

theorem private_square {N : Nat} {X : Expr} (s : SieveTerm N X)
    {p : Nat} (a : Active N p) : arc X p (p*p) := by
  have hp := a.1
  have pp := hp.1
  have lt := mul_lt pp pp
  obtain ⟨i,hi,lt',d,e⟩ := s.mark _ (by omega) a.2 (composite pp pp)
  obtain ⟨q,hq,dq⟩ := primeDivisor i hi
  have qp : q = p := by
    rcases prime_mul hq (Nat.dvd_trans dq d) with t|t <;> exact prime_dvd hq hp t
  subst q
  obtain ⟨j,rfl⟩ := dq
  have jd := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) d
  rcases hp.2 _ jd with h|h
  · simpa [h] using e
  · rw [h] at lt'; omega

theorem no_PP {p q : Nat} (hp : Prime p) (hq : Prime q) : ¬ DivEdge p q := by
  unfold DivEdge adj
  split
  next t =>
    rcases t with ⟨ne,d|d⟩
    · exact (ne (prime_dvd hp hq d)).elim
    · exact (ne (prime_dvd hq hp d).symm).elim
  simp

theorem no_PS {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q) :
    ¬ DivEdge p (q*q) := by
  have l := mul_lt hq.1 hq.1
  have qq := hq.1
  unfold DivEdge adj
  split
  next t =>
    rcases t.2 with d|d
    · rcases prime_mul hp d with h|h <;> exact (ne (prime_dvd hp hq h)).elim
    rcases hp.2 _ d with e|e
    · omega
    · exact (composite hq.1 hq.1 (e.symm ▸ hp)).elim
  simp

theorem rev_edge {i j : Nat} (a : DivEdge i j) : DivEdge j i := by
  unfold DivEdge adj at *
  grind

theorem forward_set {ps : List Nat} (nd : ps.Nodup) (pr : ∀ p ∈ ps, Prime p) :
    (ps.map up).Pairwise (apart DivEdge) := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih nd.2 (by intro q h; exact pr q (by simp [h]))⟩
    intro b hb h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact no_PS (pr p (by simp)) (pr q (by simp [hq]))
      (by intro e; exact nd.1 (e.symm ▸ hq)) h.1

def doubleSet (ps : List Nat) := ps.map up ++ ps.map back

theorem double_set {ps : List Nat} (nd : ps.Nodup) (pr : ∀ p ∈ ps, Prime p) :
    (doubleSet ps).Pairwise (apart DivEdge) := by
  have h := forward_set nd pr
  rw [doubleSet,List.pairwise_append]
  refine ⟨h,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp h).imp
    intro p q hh bad
    exact hh ⟨rev_edge bad.2,rev_edge bad.1⟩
  intro a ha b hb bad
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  exact no_PP (pr p hp) (pr q hq) bad.1

theorem pack_bound {N : Nat} {X : Expr} (s : SieveTerm N X)
    (w : List Edge) (hw : w.Pairwise (apart DivEdge))
    (ok : ∀ e ∈ w, arc X e.1 e.2) : w.length ≤ X.products := by
  rw [← length_eq]
  exact packing DivEdge X.rectangles
    (fun r hr i j h => s.valid i j ((rectangle_semantics X i j).mpr ⟨r,hr,h⟩)) w hw
    (fun e he => (rectangle_semantics X _ _).mp (ok e he))

theorem lower_one {N : Nat} {X : Expr} (s : SieveTerm N X)
    {ps : List Nat} (nd : ps.Nodup) (act : ∀ p ∈ ps, Active N p) :
    ps.length ≤ X.products := by
  have a := forward_set nd (fun p h => (act p h).1)
  have t := pack_bound s _ a (by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact private_square s (act p hp))
  simpa using t

theorem contains_double {N : Nat} {X : Expr} (s : SieveTerm N X) (b : BothWays X)
    {ps : List Nat} (act : ∀ p ∈ ps, Active N p) :
    ∀ e ∈ doubleSet ps, arc X e.1 e.2 := by
  intro e he
  rcases List.mem_append.mp he with f|r
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp f
    exact private_square s (act p hp)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp r
  exact b _ _ (private_square s (act p hp))

theorem lower_two {N : Nat} {X : Expr} (s : SieveTerm N X) (b : BothWays X)
    {ps : List Nat} (nd : ps.Nodup) (act : ∀ p ∈ ps, Active N p) :
    2*ps.length ≤ X.products := by
  have h := double_set nd (fun p h => (act p h).1)
  have t := pack_bound s _ h (contains_double s b act)
  simp only [doubleSet,List.length_append,List.length_map] at t
  omega

/-- Two forced hub arcs add two products. It suffices to exhibit any
    prime above the square root joined to the hub. -/
theorem lower_frame {N : Nat} {X : Expr} (s : SieveTerm N X) (b : BothWays X)
    {ps : List Nat} (nd : ps.Nodup) (act : ∀ p ∈ ps, Active N p)
    {r : Nat} (hr : Prime r) (large : N < r*r) (edge : arc X 1 r) :
    2*ps.length + 2 ≤ X.products := by
  have avoid : ∀ e ∈ doubleSet ps, ¬ DivEdge r e.1 ∧ ¬ DivEdge r e.2 := by
    have pair : ∀ p ∈ ps, ¬ DivEdge r p ∧ ¬ DivEdge r (p*p) := by
      intro p hp
      have u := act p hp
      have ne : r ≠ p := fun eq => Nat.not_lt_of_ge u.2 (eq ▸ large)
      exact ⟨no_PP hr u.1,no_PS hr u.1 ne⟩
    intro e he
    rcases List.mem_append.mp he with f|g
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp f
      exact pair p hp
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp g
    exact And.symm (pair p hp)
  have pw : ((1,r)::(r,1)::doubleSet ps).Pairwise (apart DivEdge) := by
    rw [List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,?_,double_set nd (fun p h => (act p h).1)⟩
    · intro e he t
      rcases List.mem_cons.mp he with he|he
      · subst e; exact no_PP hr hr t.2
      exact (avoid e he).1 (rev_edge t.2)
    intro e he t
    exact (avoid e he).2 t.1
  have t := pack_bound s _ pw (by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact edge
    · exact b _ _ edge
    exact contains_double s b act e he)
  simp only [doubleSet,List.length_cons,List.length_append,List.length_map] at t
  omega

end Sieve.Prune
