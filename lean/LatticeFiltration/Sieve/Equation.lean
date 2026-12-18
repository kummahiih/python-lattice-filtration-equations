import LatticeFiltration.Sieve.Packing

/-! A constructive upper bound in exactly the syntax used by the
    repository. R may be any allocation among active prime divisors. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite
open GraphAlgebra DivisibilityMinimum

def Body (N i : Nat) := 1 < i ∧ i ≤ N

/-- All active rows are available. Targets may even overlap. -/
def Allowed (N : Nat) (R : Nat → Nat → Prop) : Prop :=
  (∀ p n, R p n → Active N p ∧ Body N n ∧ p < n ∧ p ∣ n) ∧
  (∀ n, Body N n → ¬ Prime n → ∃ p, R p n)

def assigned (N p n : Nat) := n ≤ N ∧ Strike p n

theorem standard (N : Nat) : Allowed N (assigned N) := by
  constructor
  · rintro p n ⟨b,h⟩
    obtain ⟨hp,_,d,sq,lt⟩ := strike_info h
    exact ⟨⟨hp,by omega⟩,⟨h.1,b⟩,lt,d⟩
  intro n hn c
  exact ⟨_,hn.2,(unique_strike hn.1 c).1⟩

/-- Alternatives exist because every composite can independently
    choose any active prime divisor. -/
def Complete (N : Nat) (ps : List Nat) := ∀ p, p ∈ ps ↔ Active N p

def ports (f : Nat → Prop) : Expr :=
  .group (fun p => match p with
    | .atom i => f i
    | _ => False)

def star (R : Nat → Nat → Prop) (p : Nat) (two : Bool) : Expr :=
  let center := ports (fun i => i = p)
  let outward := Expr.connect center (ports (R p))
  if two then .connect outward center else outward

/-- The extra group supplies both ordinary interfaces at zero products. -/
def middleTerm (N : Nat) (R : Nat → Nat → Prop) (two : Bool) : List Nat → Expr
  | [] => ports (Body N)
  | p :: ps => .plus (star R p two) (middleTerm N R two ps)

def framed (N : Nat) (R : Nat → Nat → Prop) (ps : List Nat) :=
  Expr.connect (.connect DivisibilityMinimum.hub (middleTerm N R true ps))
    DivisibilityMinimum.hub

theorem costs (N : Nat) (R : Nat → Nat → Prop) (ps : List Nat) :
    (middleTerm N R false ps).products = ps.length ∧
    (middleTerm N R true ps).products = 2*ps.length ∧
    (framed N R ps).products = 2*ps.length+2 := by
  have t : (middleTerm N R false ps).products = ps.length ∧
      (middleTerm N R true ps).products = 2*ps.length := by
    induction ps with
    | nil => exact ⟨rfl,rfl⟩
    | cons p ps ih =>
      simp only [middleTerm,Expr.products,List.length_cons,ih.1,ih.2]
      rw [show (star R p false).products = 1 from rfl,
          show (star R p true).products = 2 from rfl]
      omega
  exact ⟨t.1,t.2,by simp [framed,DivisibilityMinimum.hub,Expr.products,t.2]⟩

theorem active_body {N p : Nat} (a : Active N p) : Body N p := by
  have t := mul_lt a.1.1 a.1.1
  exact ⟨a.1.1,Nat.le_trans (Nat.le_of_lt t) a.2⟩

theorem mid_edges (N : Nat) (R : Nat → Nat → Prop) (two : Bool)
    (ps : List Nat) (i j : Nat) :
    arc (middleTerm N R two ps) i j ↔
      (i ∈ ps ∧ R i j) ∨ (two = true ∧ j ∈ ps ∧ R j i) := by
  induction ps with
  | nil => simp [arc,middleTerm,ports,Expr.graph,C,emptyEdges]
  | cons p ps ih =>
    have e : arc (middleTerm N R two (p::ps)) i j ↔
        arc (star R p two) i j ∨ arc (middleTerm N R two ps) i j := Iff.rfl
    rw [e,ih]
    cases two <;> simp [arc,star,ports,Expr.graph,C,Graph.mul,emptyEdges] <;> grind

theorem interface {N : Nat} {R : Nat → Nat → Prop} (a : Allowed N R)
    {ps : List Nat} (ok : ∀ p ∈ ps, Active N p) (two : Bool) (x : Port Nat) :
    ((middleTerm N R two ps).graph.sinks x ↔ ∃ i, Body N i ∧ x = .atom i) ∧
    ((middleTerm N R two ps).graph.sources x ↔ ∃ i, Body N i ∧ x = .atom i) := by
  induction ps with
  | nil => cases x <;> simp [middleTerm,ports,Expr.graph,C]
  | cons p ps ih =>
    have t := ih (fun q h => ok q (by simp [h]))
    have h := active_body (ok p (by simp))
    have v : ∀ i, R p i → Body N i := fun i f => (a.1 p i f).2.1
    simp only [middleTerm,Expr.graph,Graph.add,t.1,t.2]
    cases two <;> cases x <;>
      simp [star,ports,Expr.graph,C,Graph.mul] <;> grind

theorem built {N : Nat} {R : Nat → Nat → Prop} {ps : List Nat}
    (a : Allowed N R) (all : Complete N ps) (two : Bool) (i j : Nat) :
    arc (middleTerm N R two ps) i j ↔ R i j ∨ (two = true ∧ R j i) := by
  rw [mid_edges,all,all]
  have u := a.1 i j
  have v := a.1 j i
  grind

theorem frame_edges {N : Nat} {R : Nat → Nat → Prop} {ps : List Nat}
    (a : Allowed N R) (all : Complete N ps) (i j : Nat) :
    arc (framed N R ps) i j ↔ R i j ∨ R j i ∨ (i = 1 ∧ Body N j) ∨ (Body N i ∧ j = 1) := by
  have ok := fun p h => (all p).mp h
  have u := (interface a ok true (.atom j)).1
  have v := (interface a ok true (.atom i)).2
  have f := (interface a ok true .identity).2
  have e := built a all true i j
  let M := (middleTerm N R true ps).graph
  change M.edges (.atom i) (.atom j) ↔ _ at e
  change M.sinks _ ↔ _ at u
  change M.sources _ ↔ _ at v f
  change ((DivisibilityMinimum.hub.graph.mul M).mul
    DivisibilityMinimum.hub.graph).edges (.atom i) (.atom j) ↔ _
  simp [DivisibilityMinimum.hub,Expr.graph,C,Graph.mul,emptyEdges,e,u,v,f]
  <;> grind

theorem frame_ports {N : Nat} {R : Nat → Nat → Prop} {ps : List Nat} (hn : 1 ≤ N)
    (a : Allowed N R) (all : Complete N ps) (x : Port Nat) :
    ((framed N R ps).graph.sinks x ↔ ∃ i, 1 ≤ i ∧ i ≤ N ∧ x = .atom i) ∧
    ((framed N R ps).graph.sources x ↔ ∃ i, 1 ≤ i ∧ i ≤ N ∧ x = .atom i) := by
  have ok := fun p h => (all p).mp h
  let M := (middleTerm N R true ps).graph
  have t := interface a ok true x
  have f := interface a ok true .identity
  change (M.sinks x ↔ _) ∧ (M.sources x ↔ _) at t
  change (M.sinks _ ↔ _) ∧ (M.sources _ ↔ _) at f
  change (((DivisibilityMinimum.hub.graph.mul M).mul
    DivisibilityMinimum.hub.graph).sinks x ↔ _) ∧
    (((DivisibilityMinimum.hub.graph.mul M).mul
    DivisibilityMinimum.hub.graph).sources x ↔ _)
  simp only [DivisibilityMinimum.hub,Expr.graph,C,Graph.mul,t.1,t.2,f.1,f.2]
  cases x <;> simp [Body] <;> omega

theorem minimum_one {N : Nat} {ps : List Nat} {X : Expr}
    (nd : ps.Nodup) (all : Complete N ps) (R : Nat → Nat → Prop)
    (s : SieveTerm N X) : (middleTerm N R false ps).products ≤ X.products := by
  rw [(costs N R ps).1]
  exact lower_one s nd (fun p h => (all p).mp h)

theorem minimum_two {N : Nat} {ps : List Nat} {X : Expr}
    (nd : ps.Nodup) (all : Complete N ps) (R : Nat → Nat → Prop)
    (s : SieveTerm N X) (b : BothWays X) :
    (middleTerm N R true ps).products ≤ X.products := by
  rw [(costs N R ps).2.1]
  exact lower_two s b nd (fun p h => (all p).mp h)

theorem minimum_frame {N : Nat} {ps : List Nat} {X : Expr}
    (nd : ps.Nodup) (all : Complete N ps) (R : Nat → Nat → Prop)
    (s : SieveTerm N X) (b : BothWays X)
    {r : Nat} (hr : Prime r) (large : N < r*r) (edge : arc X 1 r) :
    (framed N R ps).products ≤ X.products := by
  rw [(costs N R ps).2.2]
  exact lower_frame s b nd (fun p h => (all p).mp h) hr large edge


theorem row_valid {N : Nat} {R : Nat → Nat → Prop} (a : Allowed N R)
    {i j : Nat} (e : R i j) : DivEdge i j := by
  obtain ⟨_,_,l,d⟩ := a.1 i j e
  rw [DivEdge,adj,ite_eq_left ⟨Nat.ne_of_lt l,Or.inl d⟩]

theorem mid_realized {N : Nat} {R : Nat → Nat → Prop} {ps : List Nat}
    (a : Allowed N R) (all : Complete N ps) (two : Bool) :
    SieveTerm N (middleTerm N R two ps) := by
  constructor
  · intro i j h
    rcases (built a all two i j).mp h with t|t
    · exact row_valid a t
    · exact rev_edge (row_valid a t.2)
  intro n hn bn hc
  obtain ⟨p,h⟩ := a.2 n ⟨hn,bn⟩ hc
  obtain ⟨u,_,l,d⟩ := a.1 p n h
  exact ⟨p,u.1.1,l,d,(built a all two p n).mpr (Or.inl h)⟩

theorem two_symm {N : Nat} {R : Nat → Nat → Prop} {ps : List Nat}
    (a : Allowed N R) (all : Complete N ps) :
    BothWays (middleTerm N R true ps) := by
  intro i j
  rw [built a all,built a all]
  grind

theorem framed_realized {N : Nat} {R : Nat → Nat → Prop} {ps : List Nat}
    (a : Allowed N R) (all : Complete N ps) :
    SieveTerm N (framed N R ps) ∧ BothWays (framed N R ps) ∧
    ∀ r, Body N r → arc (framed N R ps) 1 r := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j h
    rcases (frame_edges a all i j).mp h with e|e|⟨rfl,t⟩|⟨t,rfl⟩
    · exact row_valid a e
    · exact rev_edge (row_valid a e)
    · rw [DivEdge,adj,ite_eq_left ⟨Nat.ne_of_lt t.1,Or.inl (Nat.one_dvd _)⟩]
    rw [DivEdge,adj,ite_eq_left ⟨Ne.symm (Nat.ne_of_lt t.1),Or.inr (Nat.one_dvd _)⟩]
  · intro n hn bn hc
    obtain ⟨p,h⟩ := a.2 n ⟨hn,bn⟩ hc
    obtain ⟨u,_,l,d⟩ := a.1 p n h
    exact ⟨p,u.1.1,l,d,(frame_edges a all p n).mpr (Or.inl h)⟩
  · intro i j
    rw [frame_edges a all,frame_edges a all]
    grind
  intro r h
  exact (frame_edges a all 1 r).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩)))

open Classical in
noncomputable def centers (N : Nat) :=
  (List.range (N+1)).filter (fun i => decide (Active N i))

theorem center_list (N : Nat) : (centers N).Nodup ∧ Complete N (centers N) := by
  refine ⟨List.nodup_range.filter _,?_⟩
  intro i
  simp only [centers,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun a => ⟨Nat.lt_succ_of_le (active_body a).2,a⟩⟩

/-- An end-to-end optimizer using only principal filter ranks. -/
def fromRanks (N i n : Nat) :=
  Body N n ∧ i ≠ n ∧ Wins (fun j => N/j) i n

theorem ranks_agree (N : Nat) : fromRanks N = assigned N := by
  funext i n
  apply propext
  constructor
  · rintro ⟨h,ne,w⟩
    exact ⟨h.2,h.1,(by_rank h.1 h.2).mp w,ne⟩
  rintro ⟨b,h,e,ne⟩
  exact ⟨⟨h,b⟩,ne,(by_rank h b).mpr e⟩

theorem flag_agrees {N i n : Nat} (hN : 56 ≤ N) :
    fromRanks N i n ↔ Body N n ∧ i ≠ n ∧ Wins (D N) i n := by
  rw [ranks_agree]
  constructor
  · rintro ⟨b,h,e,ne⟩
    exact ⟨⟨h,b⟩,ne,(by_flag hN h b).mpr e⟩
  rintro ⟨h,ne,w⟩
  exact ⟨h.2,h.1,(by_flag hN h.1 h.2).mp w,ne⟩

theorem optimize (N : Nat) :
    let T := middleTerm N (fromRanks N) false (centers N)
    SieveTerm N T ∧ T.products = (centers N).length ∧
      ∀ X, SieveTerm N X → T.products ≤ X.products := by
  have a : Allowed N (fromRanks N) := (ranks_agree N).symm ▸ standard N
  obtain ⟨nd,all⟩ := center_list N
  exact ⟨mid_realized a all false,(costs _ _ _).1,fun _ s => minimum_one nd all _ s⟩

theorem optimize_frame {N r : Nat} (hr : Prime r) (br : r ≤ N) (large : N < r*r) :
    let T := framed N (fromRanks N) (centers N)
    SieveTerm N T ∧ BothWays T ∧ (∀ i, Body N i → arc T 1 i) ∧
    T.products = 2*(centers N).length + 2 ∧
    ∀ X, SieveTerm N X → BothWays X → (∀ i, Body N i → arc X 1 i) →
      T.products ≤ X.products := by
  have a : Allowed N (fromRanks N) := (ranks_agree N).symm ▸ standard N
  obtain ⟨nd,all⟩ := center_list N
  obtain ⟨s,b,h⟩ := framed_realized a all
  exact ⟨s,b,h,(costs _ _ _).2.2,fun _ t y z =>
    minimum_frame nd all _ t y hr large (z r ⟨hr.1,br⟩)⟩

end Sieve.Prune
