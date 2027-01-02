import Persistence.Scaling

/-! CCXXIX §4. Rational homotheties and integral containment bounds.
The minimum is taken over actual rescalings of the second lattice.
The distance is used only on commensurable pairs. -/
noncomputable section
namespace Persistence.Escape
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N K : Submodule ℤ E} {m n : ℕ}

def Fits (M N : Submodule ℤ E) (m : ℕ) : Prop :=
  ∃ q : ℚ, 0 < q ∧ Between M (dilate (q : ℝ) N) m

def Related (M N : Submodule ℤ E) := ∃ m, Fits M N m

def Similar (M N : Submodule ℤ E) := ∃ q : ℚ, 0 < q ∧ dilate (q : ℝ) N = M

def spread (M N : Submodule ℤ E) : ℕ := by
  classical
  exact if h : Related M N then Nat.find h else 0

def distance (M N : Submodule ℤ E) := Real.logb 2 (spread M N)

theorem one_dilate (M : Submodule ℤ E) : dilate 1 M = M := by
  rw [dilate,one_smul,Submodule.map_id]

theorem mul_dilate (M : Submodule ℤ E) (a b : ℝ) :
    dilate (a*b) M = dilate a (dilate b M) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨b • y,⟨y,hy,rfl⟩,(mul_smul a b y).symm⟩
  rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨y,hy,mul_smul a b y⟩

theorem unscaled (d : Between M N m) : Fits M N m :=
  ⟨1,by norm_num,by rwa [Rat.cast_one,one_dilate]⟩

theorem Fits.pos (f : Fits M N m) : 0 < m := by
  obtain ⟨_,_,d⟩ := f
  exact d.pos

theorem reverse {a : ℚ} (ha : 0 < a) (d : Between M (dilate a N) m) :
    Between N (dilate (↑(m/a : ℚ)) M) m := by
  have p := d.pos
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  refine ⟨p,?_,?_⟩
  · intro y hy
    refine ⟨(a:ℝ) • y,d.upper ⟨y,hy,rfl⟩,?_⟩
    rw [Rat.cast_div,Rat.cast_natCast,LinearMap.smul_apply,LinearMap.id_apply,← mul_smul,div_mul_cancel₀ _ ap.ne',
      Nat.cast_smul_eq_nsmul]
  rintro _ ⟨x,hx,rfl⟩
  rw [← smul_mem_dilate ap,Rat.cast_div,Rat.cast_natCast,LinearMap.smul_apply,LinearMap.id_apply,← mul_smul,
    mul_div_cancel₀ _ ap.ne',Nat.cast_smul_eq_nsmul]
  exact d.lower _ hx

theorem Fits.symm (f : Fits M N m) : Fits N M m := by
  obtain ⟨a,ha,d⟩ := f
  have := d.pos
  exact ⟨m/a,by positivity,reverse ha d⟩

theorem Fits.trans (f : Fits M N m) (g : Fits N K n) : Fits M K (m*n) := by
  obtain ⟨a,ha,d⟩ := f
  obtain ⟨b,hb,e⟩ := g
  refine ⟨a*b,mul_pos ha hb,?_⟩
  rw [Rat.cast_mul,mul_dilate]
  have k := e.dilate a
  refine ⟨mul_pos d.pos e.pos,?_,k.upper.trans d.upper⟩
  intro x hx
  rw [mul_comm,mul_smul]
  exact k.lower _ (d.lower _ hx)

theorem Related.symm (f : Related M N) : Related N M := by
  obtain ⟨m,d⟩ := f
  exact ⟨m,d.symm⟩

theorem Related.trans (f : Related M N) (g : Related N K) : Related M K := by
  obtain ⟨m,d⟩ := f
  obtain ⟨n,e⟩ := g
  exact ⟨m*n,d.trans e⟩

theorem Related.attained (f : Related M N) : Fits M N (spread M N) := by
  classical
  rw [spread,dite_eq_left f]
  exact Nat.find_spec f

theorem Fits.bound (f : Fits M N n) : spread M N ≤ n := by
  classical
  have h : Related M N := ⟨n,f⟩
  rw [spread,dite_eq_left h]
  exact Nat.find_min' h f

theorem spread_symm (f : Related M N) : spread M N = spread N M :=
  le_antisymm f.symm.attained.symm.bound f.attained.symm.bound

theorem symm (f : Related M N) : distance M N = distance N M := by
  rw [distance,distance,spread_symm f]

theorem triangle (f : Related M N) (g : Related N K) :
    distance M K ≤ distance M N + distance N K := by
  have d := f.attained.trans g.attained
  unfold distance
  rw [← Real.logb_mul (Nat.cast_pos.mpr f.attained.pos).ne'
    (Nat.cast_pos.mpr g.attained.pos).ne',← Nat.cast_mul]
  exact (Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr (f.trans g).attained.pos)
    (Nat.cast_pos.mpr d.pos)).mpr (Nat.cast_le.mpr d.bound)

theorem similar_iff : Similar M N ↔ Fits M N 1 := by
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,by rw [e]; exact ⟨Nat.one_pos,by simp,le_rfl⟩⟩
  rintro ⟨a,ha,d⟩
  exact ⟨a,ha,le_antisymm d.upper (fun x hx => by simpa using d.lower x hx)⟩

theorem zero_iff (f : Related M N) : distance M N = 0 ↔ Similar M N := by
  have hp := f.attained.pos
  rw [distance,← Real.logb_one (b:=2),
    (Real.strictMonoOn_logb (by norm_num : (1:ℝ) < 2)).eq_iff_eq
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hp)) (Set.mem_Ioi.mpr zero_lt_one),
    Nat.cast_eq_one,similar_iff]
  exact ⟨fun h => h ▸ f.attained,fun d => le_antisymm d.bound hp⟩

theorem class_invariant {M' N' : Submodule ℤ E} (h : Similar M M')
    (g : Similar N N') (f : Related M N) : distance M' N' = distance M N := by
  have u := similar_iff.mp h
  have v := similar_iff.mp g
  have ff : Related M' N' := ⟨_,(u.symm.trans f.attained).trans v⟩
  apply congrArg (fun m : ℕ => Real.logb 2 m)
  exact le_antisymm (by simpa using ((u.symm.trans f.attained).trans v).bound)
    (by simpa using ((u.trans ff.attained).trans v.symm).bound)

end Persistence.Escape
