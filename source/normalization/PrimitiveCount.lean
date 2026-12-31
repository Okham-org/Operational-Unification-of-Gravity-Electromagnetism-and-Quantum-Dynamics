import ActionDensity

/- Count calibration for a family sharing I. The reference capacity B and
   the accuracy of the ratio measurements are independent hypotheses. -/
noncomputable section
namespace PrimitiveCount

variable {ι : Type*} {o : ι} {N M : ι → ℕ} {L U : ι → ℝ} {B : ℕ}

def Primitive (N : ι → ℕ) : Prop := ∀ d : ℕ, (∀ i, d ∣ N i) → d = 1

def ratio (N : ι → ℕ) (o i : ι) := (N i : ℝ) / N o

def Fit (o : ι) (L U : ι → ℝ) (N : ι → ℕ) : Prop :=
  (∀ i, 0 < N i) ∧ ∀ i, L i ≤ ratio N o i ∧ ratio N o i ≤ U i

theorem repeat_ratio (N : ι → ℕ) (o i : ι) {k : ℕ} (hk : 0 < k) :
    ratio (fun j => k * N j) o i = ratio N o i := by
  simp only [ratio, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity)

/-- A least possible reference count yields a primitive family, even
    with infinitely many preparations and interval-valued observations. -/
theorem normalize (h : Fit o L U N) :
    ∃ n, Fit o L U n ∧ Primitive n ∧ n o ≤ N o := by
  classical
  have ex : ∃ t : ℕ, ∃ n, Fit o L U n ∧ n o = t := ⟨_,N,h,rfl⟩
  obtain ⟨n,f,e⟩ := Nat.find_spec ex
  have small : ∀ m, Fit o L U m → n o ≤ m o := by
    intro m fm
    rw [e]
    exact Nat.find_min' ex ⟨m,fm,rfl⟩
  refine ⟨n,f,?_,small N h⟩
  intro d hd
  have pd := Nat.pos_of_dvd_of_pos (hd o) (f.1 o)
  let m := fun i => n i / d
  have fm : Fit o L U m := by
    refine ⟨fun i => Nat.div_pos (Nat.le_of_dvd (f.1 i) (hd i)) pd,fun i => ?_⟩
    have eq : (fun j => d * m j) = n := funext fun j => Nat.mul_div_cancel' (hd j)
    rw [← repeat_ratio m o i pd,eq]
    exact f.2 i
  by_contra ne
  exact (not_lt_of_ge (small m fm)) (Nat.div_lt_self (f.1 o) (by omega))

/-- The ratios of a primitive count family determine every alternative
    up to one positive integer. No Bézout witness needs to be supplied. -/
theorem multiples (pn : 0 < N o) (pm : 0 < M o) (pr : Primitive N)
    (eq : ∀ i, ratio N o i = ratio M o i) :
    ∃ k : ℕ, 0 < k ∧ M = fun i => k * N i := by
  have cross : ∀ i, M o * N i = N o * M i := by
    intro i
    have e := (div_eq_div_iff (by positivity : (N o : ℝ) ≠ 0)
      (by positivity : (M o : ℝ) ≠ 0)).mp (eq i)
    rw [mul_comm,mul_comm (M i : ℝ)] at e
    exact_mod_cast e
  let d := Nat.gcd (N o) (M o)
  have pd : 0 < d := Nat.gcd_pos_of_pos_left _ pn
  have a : d * (N o / d) = N o := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have b : d * (M o / d) = M o := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have one : N o / d = 1 := by
    apply pr
    intro i
    apply (Nat.coprime_div_gcd_div_gcd pd).dvd_of_dvd_mul_left
    refine ⟨M i, Nat.eq_of_mul_eq_mul_left pd ?_⟩
    rw [← mul_assoc,← mul_assoc,b,a,cross]
  rw [one,mul_one] at a
  obtain ⟨k,hk⟩ : N o ∣ M o := by rw [← a]; exact Nat.gcd_dvd_right _ _
  refine ⟨k,Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hk; omega),?_⟩
  funext i
  apply Nat.eq_of_mul_eq_mul_left pn
  rw [← cross,← mul_assoc,hk]

/-- Every distinct pair of fractions with positive denominators at most
    B is separated by at least 1/(B(B−1)) when B ≥ 2. -/
def gap (B : ℕ) : ℝ := 1 / ((B : ℝ) * (B - 1 : ℕ))

theorem separation {p q a b : ℕ} (hb : 2 ≤ B) (pa : 0 < a) (pb : 0 < b)
    (haB : a ≤ B) (hbB : b ≤ B) (lt : (p : ℝ) / a < (q : ℝ) / b) :
    gap B ≤ (q : ℝ) / b - (p : ℝ) / a := by
  unfold gap
  by_cases e : a = b
  · subst b
    have t : p < q := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < a)).mp lt
    have u : (p:ℝ) + 1 ≤ q := by exact_mod_cast Nat.add_one_le_of_lt t
    have bound : a ≤ B * (B - 1) := haB.trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [← sub_div]
    exact (one_div_le_one_div_of_le (by positivity : (0:ℝ) < a)
      (by exact_mod_cast bound)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have t : p * b < q * a := by
      exact_mod_cast (div_lt_div_iff₀ (by positivity : (0:ℝ) < a)
        (by positivity : (0:ℝ) < b)).mp lt
    have u : (p:ℝ)*b + 1 ≤ (q:ℝ)*a := by exact_mod_cast Nat.add_one_le_of_lt t
    have bound : a*b ≤ B*(B-1) := by
      rcases lt_or_gt_of_ne e with lt|gt
      · rw [mul_comm a]; exact Nat.mul_le_mul hbB (by omega)
      · exact Nat.mul_le_mul haB (by omega)
    apply (one_div_le_one_div_of_le (by positivity : (0:ℝ) < (a:ℝ)*b)
      (by exact_mod_cast bound)).trans
    field_simp
    linarith

theorem sharp (hb : 2 ≤ B) :
    (1:ℝ) / (B - 1 : ℕ) - 1 / (B : ℝ) = gap B := by
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have pp : (0:ℝ) < ((B-1:ℕ) : ℝ) := by exact_mod_cast (show 0 < B-1 by omega)
  unfold gap
  field_simp
  rw [Nat.cast_sub (by omega : 1 ≤ B),Nat.cast_one]
  ring

/-- A bound on just one preparation suffices. The exact number of
    admissible multiples is floor(B / N o). -/
theorem bounded (hb : 2 ≤ B) (f : Fit o L U N) (pr : Primitive N) (cap : N o ≤ B)
    (width : ∀ i, U i - L i < gap B) :
    (Fit o L U M ∧ M o ≤ B) ↔
      ∃ k : ℕ, 0 < k ∧ k ≤ B / N o ∧ M = fun i => k * N i := by
  constructor
  · rintro ⟨g,b⟩
    have eq : ∀ i, ratio N o i = ratio M o i := by
      intro i
      rcases lt_trichotomy (ratio N o i) (ratio M o i) with lt|eq|gt
      · have d : gap B ≤ ratio M o i - ratio N o i :=
          separation hb (f.1 o) (g.1 o) cap b lt
        exact False.elim ((width i).not_ge (d.trans (sub_le_sub (g.2 i).2 (f.2 i).1)))
      · exact eq
      · have d : gap B ≤ ratio N o i - ratio M o i :=
          separation hb (g.1 o) (f.1 o) b cap gt
        exact False.elim ((width i).not_ge (d.trans (sub_le_sub (f.2 i).2 (g.2 i).1)))
    obtain ⟨k,hk,rfl⟩ := multiples (f.1 o) (g.1 o) pr eq
    exact ⟨k,hk,(Nat.le_div_iff_mul_le (f.1 o)).mpr b,rfl⟩
  · rintro ⟨k,hk,hb,rfl⟩
    refine ⟨⟨fun i => Nat.mul_pos hk (f.1 i),fun i => ?_⟩,
      (Nat.le_div_iff_mul_le (f.1 o)).mp hb⟩
    rw [repeat_ratio N o i hk]
    exact f.2 i

/-- A candidate occupying over half the capacity rules out every
    nontrivial multiple, without requiring the true counts to be primitive. -/
theorem unique (hb : 2 ≤ B) (f : Fit o L U N) (pr : Primitive N) (cap : N o ≤ B)
    (width : ∀ i, U i - L i < gap B) (large : B < 2 * N o)
    (g : Fit o L U M) (b : M o ≤ B) : M = N := by
  obtain ⟨k,hk,h,rfl⟩ := (bounded hb f pr cap width).mp ⟨g,b⟩
  have sm : k < 2 := by
    by_contra! h2
    exact large.not_ge ((Nat.mul_le_mul_right _ h2).trans ((Nat.le_div_iff_mul_le (f.1 o)).mp h))
  simp [show k = 1 by omega]

/-- Integer identities for scale changes. -/
theorem contrast (x y : ℤ) : x - (y - x) - (y - x) = 3*x - 2*y := by
  have a (u v : ℤ) : u - v - v = u - (v + v) := by omega
  have b (u v : ℤ) : (v - u) + (v - u) = (v + v) - (u + u) := by omega
  have c (u v w : ℤ) : u - (v - w) = u + w - v := by omega
  rw [a,b,c]
  omega

theorem primitive_contrast (a b : ι)
    (h : (N a:ℤ) - (N b - (N a:ℤ)) - (N b - (N a:ℤ)) = 1) :
    Primitive N := by
  intro d hd
  rw [contrast] at h
  have da : (d:ℤ) ∣ (N a:ℤ) := by exact_mod_cast hd a
  have db : (d:ℤ) ∣ (N b:ℤ) := by exact_mod_cast hd b
  have dvd : (d:ℤ) ∣ 3*(N a:ℤ) - 2*(N b:ℤ) :=
    dvd_sub (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right db _)
  rw [h] at dvd
  exact Nat.dvd_one.mp (by exact_mod_cast dvd)

/-- Synthetic data. Only the reference count is capped. -/
theorem five_seven {m : Bool → ℕ} (p : ∀ i, 0 < m i) (b : m false ≤ 8)
    (h : 279/200 ≤ ratio m false true ∧ ratio m false true ≤ 281/200) :
    m false = 5 ∧ m true = 7 := by
  let n : Bool → ℕ := fun i => if i then 7 else 5
  let l : Bool → ℝ := fun i => if i then 279/200 else 1
  let u : Bool → ℝ := fun i => if i then 281/200 else 1
  have pr : Primitive n := primitive_contrast false true (by norm_num [n])
  have f : Fit false l u n := by
    constructor <;> intro i <;> cases i <;> norm_num [n,l,u,ratio]
  have g : Fit false l u m := by
    refine ⟨p,?_⟩
    intro i
    cases i
    · have pm := p false
      simp [l,u,ratio,div_self (by positivity : (m false : ℝ) ≠ 0)]
    · exact h
  have w : ∀ i, u i - l i < gap 8 := by
    intro i
    cases i <;> norm_num [l,u,gap]
  have e := unique (by decide : 2 ≤ 8) f pr (by decide) w (by decide) g b
  rw [e]
  exact ⟨rfl,rfl⟩

variable {Y : ι → ℝ} {ħ I J c G χ : ℝ}

/-- Here Y i denotes V i / T i. This ratio uses no gravitational coupling. -/
def Matter (Y : ι → ℝ) (ħ I : ℝ) (N : ι → ℕ) : Prop :=
  0 < I ∧ ActionDensity.fits Y (ħ/I) N

theorem from_weight {T V : ι → ℝ} (hh : 0 < ħ) (hi : 0 < I)
    (ht : ∀ i, 0 < T i) (hv : ∀ i, 0 < V i) (pn : ∀ i, 0 < N i)
    (h : ∀ i, I = ActionDensity.weight ħ (T i) (V i) (N i)) :
    Matter (fun i => V i / T i) ħ I N := by
  refine ⟨hi,div_pos hh hi,fun i => ⟨pn i,?_⟩⟩
  have t := ht i
  have v := hv i
  have n := pn i
  rw [h i,ActionDensity.weight]
  field_simp

theorem read_ratio (f : Matter Y ħ I N) (o i : ι) :
    Y i / Y o = ratio N o i := by
  rw [(f.2.2 i).2,(f.2.2 o).2,ratio]
  exact mul_div_mul_left _ _ f.2.1.ne'

/-- With fixed, exact readings, the primitive solution gives the least
    admissible I. Integer multiples exhaust all possibilities. -/
theorem fixed (o : ι) (f : Matter Y ħ I N) (pr : Primitive N) :
    Matter Y ħ J M ↔ ∃ k : ℕ, 0 < k ∧ J = (k:ℝ)*I ∧ M = fun i => k*N i := by
  constructor
  · intro g
    have pn := (f.2.2 o).1
    have pm := (g.2.2 o).1
    obtain ⟨k,hk,rfl⟩ := multiples pn pm pr fun i =>
      (read_ratio f o i).symm.trans (read_ratio g o i)
    refine ⟨k,hk,?_,rfl⟩
    have e := (f.2.2 o).2.symm.trans (g.2.2 o).2
    have hh : 0 < ħ := (div_pos_iff_of_pos_right f.1).mp f.2.1
    have pi := f.1
    have pj := g.1
    rw [Nat.cast_mul] at e
    field_simp at e
    linarith
  · rintro ⟨k,hk,rfl,rfl⟩
    refine ⟨mul_pos (by positivity) f.1,?_⟩
    rw [mul_comm (k:ℝ),← div_div]
    exact ActionDensity.replicate f.2 hk

/-- Existence and uniqueness of a primitive calibration from any exact fit. -/
theorem canonical (o : ι) (f : Matter Y ħ I N) :
    ∃! q : ℝ × (ι → ℕ), Matter Y ħ q.1 q.2 ∧ Primitive q.2 := by
  let R := fun i => Y i / Y o
  have h : Fit o R R N := by
    refine ⟨fun i => (f.2.2 i).1,fun i => ?_⟩
    exact ⟨(read_ratio f o i).le,(read_ratio f o i).ge⟩
  obtain ⟨n,g,pr,_⟩ := normalize h
  have pn := g.1 o
  have py : 0 < Y o := by
    rw [(f.2.2 o).2]
    exact mul_pos f.2.1 (by have := (f.2.2 o).1; positivity)
  have hh : 0 < ħ := (div_pos_iff_of_pos_right f.1).mp f.2.1
  let j := ħ * (n o:ℝ) / Y o
  have pj : 0 < j := by unfold j; positivity
  have gf : Matter Y ħ j n := by
    refine ⟨pj,div_pos hh pj, fun i => ⟨g.1 i,?_⟩⟩
    have e : Y i / Y o = (n i:ℝ) / n o := le_antisymm (g.2 i).1 (g.2 i).2
    unfold j
    field_simp at e ⊢
    linarith
  refine ⟨(j,n),⟨gf,pr⟩,?_⟩
  rintro ⟨j',m⟩ ⟨g',pr'⟩
  obtain ⟨k,_,rfl,rfl⟩ := (fixed o gf pr).mp g'
  have one : k = 1 := pr' k fun i => dvd_mul_right _ _
  simp [one]

/-- After count identification one absolute reading fixes I. Newton's
    coupling additionally requires the gravitational correspondence. -/
theorem calibrate (f : Matter Y ħ I N) (o : ι) :
    I = ħ * (N o : ℝ) / Y o ∧
    (NewtonBridge.fit c G I χ ↔ G = c^2*χ*Y o / (8*Real.pi*ħ*(N o:ℝ))) := by
  have hh : 0 < ħ := (div_pos_iff_of_pos_right f.1).mp f.2.1
  have pn := (f.2.2 o).1
  have pi := f.1
  rw [(f.2.2 o).2,NewtonBridge.calibrated pi,NewtonBridge.estimate]
  constructor
  · field_simp
  · rw [eq_comm]
    field_simp

theorem interval {a b : ℝ} (f : Matter Y ħ I N) (o : ι)
    (pa : 0 < a) (lo : a ≤ Y o) (hi : Y o ≤ b) (pχ : 0 ≤ χ)
    (fit : NewtonBridge.fit c G I χ) :
    ħ * (N o:ℝ) / b ≤ I ∧ I ≤ ħ * (N o:ℝ) / a ∧
    c^2*χ*a / (8*Real.pi*ħ*(N o:ℝ)) ≤ G ∧ G ≤ c^2*χ*b / (8*Real.pi*ħ*(N o:ℝ)) := by
  obtain ⟨ei,eg⟩ := calibrate (c:=c) (G:=G) (χ:=χ) f o
  have hh : 0 < ħ := (div_pos_iff_of_pos_right f.1).mp f.2.1
  rw [eg.mp fit,ei]
  exact ⟨div_le_div_of_nonneg_left (by positivity) (pa.trans_le lo) hi,
    div_le_div_of_nonneg_left (by positivity) pa lo,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo (by positivity)) (by positivity),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)⟩

end PrimitiveCount
