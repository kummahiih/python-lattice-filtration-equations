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

end BlockHermiteCounting
