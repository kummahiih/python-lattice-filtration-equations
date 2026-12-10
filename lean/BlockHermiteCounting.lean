import HermiteDeterminant

/-! Block decomposition of the actual recursive Hermite charts.
Every later column has an independently bounded leading-block lift.
The split/join maps expose this bijection before counting it. -/

namespace BlockHermiteCounting

open GeneralHermite

@[reducible] def Cross (m : Nat) : Nat → Type
  | 0 => Unit
  | n+1 => Cross m n × Vec m

def joinVec {m : Nat} : (n : Nat) → Vec m → Vec n → Vec (m+n)
  | 0, x, _ => x
  | n+1, x, y => (joinVec n x y.1,y.2)

def splitVec {m : Nat} : (n : Nat) → Vec (m+n) → Vec m × Vec n
  | 0, x => (x,())
  | n+1, x =>
    let p := splitVec n x.1
    (p.1,(p.2,x.2))

theorem split_join_vec {m : Nat} (n : Nat) (x : Vec m) (y : Vec n) :
    splitVec n (joinVec n x y) = (x,y) := by
  induction n with
  | zero => cases y; rfl
  | succ n ih =>
    change ( (splitVec n (joinVec n x y.1)).1,
      ((splitVec n (joinVec n x y.1)).2,y.2)) = (x,y)
    rw [ih y.1]
    rfl

theorem join_split_vec {m : Nat} (n : Nat) (x : Vec (m+n)) :
    joinVec n (splitVec n x).1 (splitVec n x).2=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (joinVec n (splitVec n x.1).1 (splitVec n x.1).2,x.2)=x
    exact Prod.ext (ih x.1) rfl

def joinChart {m : Nat} (A : Chart m) :
    {n : Nat} → Chart n → Cross m n → Chart (m+n)
  | 0, .empty, _ => A
  | n+1, .step B b d, C => .step (joinChart A B C.1) (joinVec n C.2 b) d

structure Parts (m n : Nat) where
  left : Chart m
  right : Chart n
  cross : Cross m n

def splitChart {m : Nat} : (n : Nat) → Chart (m+n) → Parts m n
  | 0, H => ⟨H,.empty,()⟩
  | n+1, .step H b d =>
    let p := splitChart n H
    let v := splitVec n b
    ⟨p.left,.step p.right v.2 d,(p.cross,v.1)⟩

theorem split_join_chart {m : Nat} (A : Chart m) {n : Nat}
    (B : Chart n) (C : Cross m n) :
    splitChart n (joinChart A B C)=⟨A,B,C⟩ := by
  induction B with
  | empty => cases C; rfl
  | @step n B b d ih =>
    change (let p := splitChart n (joinChart A B C.1)
            let v := splitVec n (joinVec n C.2 b)
            (⟨p.left,.step p.right v.2 d,(p.cross,v.1)⟩ : Parts m (n+1))) =
      ⟨A,.step B b d,C⟩
    rw [ih C.1,split_join_vec]
    rfl

theorem join_split_chart {m : Nat} (n : Nat) (H : Chart (m+n)) :
    joinChart (splitChart n H).left (splitChart n H).right
      (splitChart n H).cross = H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases H with
    | step H b d =>
      change Chart.step
        (joinChart (splitChart n H).left (splitChart n H).right (splitChart n H).cross)
        (joinVec n (splitVec n b).1 (splitVec n b).2) d =
        Chart.step H b d
      rw [ih H,join_split_vec]

/-- Equality of full charts determines both diagonal blocks and all
cross-block column residues. -/
theorem join_injective {m n : Nat} (A A' : Chart m) (B B' : Chart n)
    (C C' : Cross m n) (h : joinChart A B C=joinChart A' B' C') :
    A=A' ∧ B=B' ∧ C=C' := by
  have he := congrArg (splitChart (m := m) n) h
  rw [split_join_chart,split_join_chart] at he
  exact ⟨congrArg Parts.left he,congrArg Parts.right he,congrArg Parts.cross he⟩

def CrossBounded {m : Nat} (A : Chart m) :
    {n : Nat} → Cross m n → Prop
  | 0, _ => True
  | _+1, C => CrossBounded A C.1 ∧ bounded A C.2

/-- Row bounds separate exactly into bounds in the two diagonal blocks. -/
theorem bounded_join {m : Nat} (A : Chart m) {n : Nat}
    (B : Chart n) (C : Cross m n) (x : Vec m) (y : Vec n) :
    bounded (joinChart A B C) (joinVec n x y) ↔ bounded A x ∧ bounded B y := by
  induction B with
  | empty =>
    change bounded A x ↔ bounded A x ∧ True
    simp
  | @step n B b d ih =>
    change (bounded (joinChart A B C.1) (joinVec n x y.1) ∧
        0≤y.2 ∧ y.2<d) ↔ bounded A x ∧ bounded B y.1 ∧ 0≤y.2 ∧ y.2<d
    rw [ih C.1 y.1]
    constructor
    · rintro ⟨⟨ha,hb⟩,hl,hh⟩
      exact ⟨ha,hb,hl,hh⟩
    · rintro ⟨ha,hb,hl,hh⟩
      exact ⟨⟨ha,hb⟩,hl,hh⟩

/-- A joined chart is normalized if and only if both diagonal charts
are normalized and all leading lifts are bounded. -/
theorem normal_join {m : Nat} (A : Chart m) {n : Nat}
    (B : Chart n) (C : Cross m n) :
    Normal (joinChart A B C) ↔ Normal A ∧ Normal B ∧ CrossBounded A C := by
  induction B with
  | empty =>
    change Normal A ↔ Normal A ∧ True ∧ True
    simp
  | @step n B b d ih =>
    change (Normal (joinChart A B C.1) ∧
      bounded (joinChart A B C.1) (joinVec n C.2 b) ∧ 0<d) ↔
      Normal A ∧ (Normal B ∧ bounded B b ∧ 0<d) ∧
        (CrossBounded A C.1 ∧ bounded A C.2)
    rw [ih C.1,bounded_join]
    constructor
    · rintro ⟨⟨ha,hb,hc⟩,⟨hx,hy⟩,hd⟩
      exact ⟨ha,⟨hb,hy,hd⟩,hc,hx⟩
    · rintro ⟨ha,⟨hb,hy,hd⟩,hc,hx⟩
      exact ⟨⟨ha,hb,hc⟩,⟨hx,hy⟩,hd⟩

theorem pivot_join {m : Nat} (A : Chart m) {n : Nat}
    (B : Chart n) (C : Cross m n) :
    pivotProduct (joinChart A B C)=pivotProduct A*pivotProduct B := by
  induction B with
  | empty => change pivotProduct A=pivotProduct A*1; simp
  | @step n B b d ih =>
    change d.toNat*pivotProduct (joinChart A B C.1)=
      pivotProduct A*(d.toNat*pivotProduct B)
    rw [ih C.1]
    ac_rfl

/-- Full charts at a block cut really are in bijection with their
two diagonal charts and bounded cross residues. -/
theorem normalized_decomposition {m n : Nat} (H : Chart (m+n)) (h : Normal H) :
    ∃ p : Parts m n, Normal p.left ∧ Normal p.right ∧
      CrossBounded p.left p.cross ∧ joinChart p.left p.right p.cross=H ∧
      pivotProduct H=pivotProduct p.left*pivotProduct p.right := by
  let p := splitChart (m := m) n H
  have he : joinChart p.left p.right p.cross=H := join_split_chart n H
  have hn : Normal (joinChart p.left p.right p.cross) := he.symm ▸ h
  obtain ⟨ha,hb,hc⟩ := (normal_join p.left p.right p.cross).mp hn
  exact ⟨p,ha,hb,hc,he,he ▸ pivot_join p.left p.right p.cross⟩

/-- Cartesian choices, with no quotienting by isometry. -/
def pairs {X Y : Type} (ys : List Y) : List X → List (X × Y)
  | [] => []
  | x::xs => ys.map (fun y => (x,y)) ++ pairs ys xs

theorem mem_pairs {X Y : Type} (xs : List X) (ys : List Y) (x : X) (y : Y) :
    (x,y) ∈ pairs ys xs ↔ x ∈ xs ∧ y ∈ ys := by
  induction xs with
  | nil => simp [pairs]
  | cons z zs ih =>
    change (x,y) ∈ (ys.map (fun v => (z,v)) ++ pairs ys zs) ↔ x ∈ z::zs ∧ y ∈ ys
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨v,hv,he⟩ := List.mem_map.mp h
        have hx : z=x := congrArg Prod.fst he
        have hy : v=y := congrArg Prod.snd he
        exact ⟨List.mem_cons.mpr (Or.inl hx.symm),hy ▸ hv⟩
      · obtain ⟨hx,hy⟩ := ih.mp h
        exact ⟨List.mem_cons.mpr (Or.inr hx),hy⟩
    · rintro ⟨hx,hy⟩
      rcases List.mem_cons.mp hx with hx | hx
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y,hy,Prod.ext hx.symm rfl⟩))
      · exact List.mem_append.mpr (Or.inr (ih.mpr ⟨hx,hy⟩))

theorem pairs_length {X Y : Type} (xs : List X) (ys : List Y) :
    (pairs ys xs).length=ys.length*xs.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih => simp [pairs,ih,Nat.mul_succ,Nat.add_comm]

theorem map_injective_nodup {X Y : Type} (f : X → Y) (xs : List X)
    (inj : ∀ a b, f a=f b → a=b) (h : xs.Nodup) : (xs.map f).Nodup := by
  change (xs.map f).Pairwise (fun a b => a≠b)
  rw [List.pairwise_map]
  change xs.Pairwise (fun a b => a≠b) at h
  apply List.Pairwise.imp _ h
  intro a b hab he
  exact hab (inj a b he)

theorem pairs_nodup {X Y : Type} (xs : List X) (ys : List Y)
    (hx : xs.Nodup) (hy : ys.Nodup) : (pairs ys xs).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp hx
    change (ys.map (fun y => (x,y)) ++ pairs ys xs).Nodup
    refine List.nodup_append.mpr ⟨map_injective_nodup _ _ (fun a b h => congrArg Prod.snd h) hy,
      ih htail,?_⟩
    intro a ha b hb he
    subst b
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp ha
    exact hnot ((mem_pairs xs ys x y).mp hb).1

def crossChoices {m : Nat} (A : Chart m) : (n : Nat) → List (Cross m n)
  | 0 => [()]
  | n+1 => pairs (labels A) (crossChoices A n)

theorem cross_complete {m : Nat} (A : Chart m) (n : Nat) (C : Cross m n) :
    C ∈ crossChoices A n ↔ CrossBounded A C := by
  induction n with
  | zero =>
    cases C
    change () ∈ ([()] : List (Cross m 0)) ↔ True
    exact ⟨fun _ => trivial,fun _ => List.mem_cons_self⟩
  | succ n ih =>
    change (C.1,C.2) ∈ pairs (labels A) (crossChoices A n) ↔
      CrossBounded A C.1 ∧ bounded A C.2
    rw [mem_pairs,ih,labels_complete]

theorem cross_nodup {m : Nat} (A : Chart m) (n : Nat) :
    (crossChoices A n).Nodup := by
  induction n with
  | zero =>
    change ([()] : List (Cross m 0)).Nodup
    exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.Pairwise.nil⟩
  | succ n ih =>
    change (pairs (labels A) (crossChoices A n)).Nodup
    exact pairs_nodup _ _ ih (labels_nodup A)

theorem cross_count {m : Nat} (A : Chart m) (n : Nat) :
    (crossChoices A n).length=(pivotProduct A)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pairs (labels A) (crossChoices A n)).length=(pivotProduct A)^(n+1)
    rw [pairs_length,quotient_count,ih,Nat.pow_succ,Nat.mul_comm]

def lifts {m n : Nat} (A : Chart m) (B : Chart n) : List (Chart (m+n)) :=
  (crossChoices A n).map (joinChart A B)

theorem lifts_complete {m n : Nat} (A : Chart m) (B : Chart n) (H : Chart (m+n))
    (ha : Normal A) (hb : Normal B) :
    H ∈ lifts A B ↔ Normal H ∧ (splitChart n H).left=A ∧ (splitChart n H).right=B := by
  constructor
  · intro hm
    obtain ⟨C,hC,he⟩ := List.mem_map.mp hm
    rw [← he]
    have hn := (normal_join A B C).mpr ⟨ha,hb,(cross_complete A n C).mp hC⟩
    rw [split_join_chart]
    exact ⟨hn,rfl,rfl⟩
  · rintro ⟨hn,hA,hB⟩
    let p := splitChart (m := m) n H
    have he := join_split_chart (m := m) n H
    have hnorm : Normal (joinChart p.left p.right p.cross) := he.symm ▸ hn
    have hC := (normal_join p.left p.right p.cross).mp hnorm
    change p.left=A at hA
    change p.right=B at hB
    rw [hA] at hC
    change joinChart p.left p.right p.cross=H at he
    rw [hA,hB] at he
    exact List.mem_map.mpr ⟨p.cross,(cross_complete A n p.cross).mpr hC.2.2,he⟩

theorem lifts_nodup {m n : Nat} (A : Chart m) (B : Chart n) :
    (lifts A B).Nodup := by
  apply map_injective_nodup
  · intro C D h
    exact (join_injective A A B B C D h).2.2
  · exact cross_nodup A n

theorem lifts_count {m n : Nat} (A : Chart m) (B : Chart n) :
    (lifts A B).length=(pivotProduct A)^n := by
  change ((crossChoices A n).map (joinChart A B)).length=(pivotProduct A)^n
  rw [List.length_map,cross_count]

/-- Fixed actual diagonal blocks give exactly q^n distinct normalized
lifts, all of index q times the tail index. -/
theorem fixed_blocks {m n : Nat} (A : Chart m) (B : Chart n)
    (ha : Normal A) (hb : Normal B) :
    (lifts A B).Nodup ∧ (lifts A B).length=(pivotProduct A)^n ∧
      (∀ H, H ∈ lifts A B ↔ Normal H ∧
        (splitChart n H).left=A ∧ (splitChart n H).right=B) ∧
      (∀ H, H ∈ lifts A B → pivotProduct H=pivotProduct A*pivotProduct B) := by
  refine ⟨lifts_nodup A B,lifts_count A B,fun H => lifts_complete A B H ha hb,?_⟩
  intro H h
  obtain ⟨C,hC,he⟩ := List.mem_map.mp h
  rw [← he,pivot_join]

end BlockHermiteCounting
