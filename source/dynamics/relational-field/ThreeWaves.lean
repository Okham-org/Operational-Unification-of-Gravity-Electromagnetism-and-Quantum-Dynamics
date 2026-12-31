import MaxwellXYZ
import Qubit

/-! Three transverse harmonics on orthogonal axes. The coupling to the
    quantum states uses half-period spatial differences of the total
    field. This projection is nonlocal. -/
noncomputable section
namespace ThreeWaves
open MaxwellXYZ

abbrev Signal := ℝ → ℝ → ℝ

def form (a b : Signal) : Field := fun t x y z =>
  ![b t y + a t z, a t x + b t z, b t x + a t y]

def C (t r : ℝ) := Real.cos (4*t-3*r)
def S (t r : ℝ) := Real.sin (4*t-3*r)
def A : Field := form C S
def E : Field := -(dT A)
def B : Field := curl A
def J : Field := form (fun t r => -Qubit.source1 (3*r) t) (fun t r => -Qubit.source2 (3*r) t)

theorem current : J = form (fun t r => -7*C t r) (fun t r => -7*S t r) := by
  simp only [J,Qubit.source1_eq,Qubit.source2_eq,C,S,neg_mul]

theorem source (t x y z : ℝ) (i : Fin 3) : J t x y z i = -7 * A t x y z i := by
  rw [current]
  fin_cases i <;> simp [form,A] <;> ring

theorem dc (t r : ℝ) : HasDerivAt (fun s => C s r) (-4*S t r) t := by
  have hd := (((hasDerivAt_id' t).const_mul 4).sub_const (3*r)).cos
  convert hd using 1
  all_goals first | rfl | (unfold S; ring)

theorem ds (t r : ℝ) : HasDerivAt (fun s => S s r) (4*C t r) t := by
  have hd := (((hasDerivAt_id' t).const_mul 4).sub_const (3*r)).sin
  convert hd using 1
  all_goals first | rfl | (unfold C; ring)

theorem dc_space (t r : ℝ) : HasDerivAt (C t) (3*S t r) r := by
  have hd := (((hasDerivAt_id' r).const_mul 3).const_sub (4*t)).cos
  convert hd using 1
  · rfl
  · unfold S
    ring

theorem ds_space (t r : ℝ) : HasDerivAt (S t) (-3*C t r) r := by
  have hd := (((hasDerivAt_id' r).const_mul 3).const_sub (4*t)).sin
  convert hd using 1
  · rfl
  · unfold C
    ring

variable (a b u v : Signal)

theorem divergence (t x y z : ℝ) : div (form a b) t x y z = 0 := by
  simp [div,form,dX,dY,dZ]

theorem time_deriv
    (ha : ∀ t r, HasDerivAt (fun s => a s r) (u t r) t)
    (hb : ∀ t r, HasDerivAt (fun s => b s r) (v t r) t)
    (t x y z : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => form a b s x y z i) (form u v t x y z i) t := by
  fin_cases i
  · exact (hb t y).add (ha t z)
  · exact (ha t x).add (hb t z)
  · exact (hb t x).add (ha t y)

theorem time
    (ha : ∀ t r, HasDerivAt (fun s => a s r) (u t r) t)
    (hb : ∀ t r, HasDerivAt (fun s => b s r) (v t r) t) :
    dT (form a b) = form u v := by
  funext t x y z i
  exact (time_deriv a b u v ha hb t x y z i).deriv

theorem rotation
    (ha : ∀ t r, HasDerivAt (a t) (u t r) r)
    (hb : ∀ t r, HasDerivAt (b t) (v t r) r) :
    curl (form a b) = form (fun t r => -v t r) u := by
  funext t x y z i
  fin_cases i
  · change deriv (fun s => b t x + a t s) y - deriv (fun s => a t x + b t s) z = _
    rw [((ha t y).const_add _).deriv, ((hb t z).const_add _).deriv]
    rfl
  · change deriv (fun s => b t y + a t s) z - deriv (fun s => b t s + a t y) x = _
    rw [((ha t z).const_add _).deriv, ((hb t x).add_const _).deriv]
    simp [form]
    ring
  · change deriv (fun s => a t s + b t z) x - deriv (fun s => b t s + a t z) y = _
    rw [((ha t x).add_const _).deriv, ((hb t y).add_const _).deriv]
    simp [form]
    ring

theorem electric : E = form (fun t r => 4*S t r) (fun t r => -4*C t r) := by
  rw [E,A,time C S (fun t r => -4*S t r) (fun t r => 4*C t r) dc ds]
  funext t x y z i
  fin_cases i <;> simp [form] <;> ring

theorem magnetic : B = form (fun t r => 3*C t r) (fun t r => 3*S t r) := by
  rw [B,A,rotation C S (fun t r => 3*S t r) (fun t r => -3*C t r) dc_space ds_space]
  simp only [neg_mul,neg_neg]

theorem maxwell (t x y z : ℝ) :
    div E t x y z = 0 ∧ div B t x y z = 0 ∧ curl E t x y z + dT B t x y z = 0 ∧
    curl B t x y z - dT E t x y z = J t x y z ∧ div J t x y z = 0 := by
  rw [electric,magnetic,current]
  refine ⟨divergence _ _ _ _ _ _,divergence _ _ _ _ _ _,?_,?_,divergence _ _ _ _ _ _⟩
  · rw [rotation _ _ (fun t r => 4*(-3*C t r)) (fun t r => -4*(3*S t r))
          (fun t r => (ds_space t r).const_mul 4) (fun t r => (dc_space t r).const_mul (-4)),
        time _ _ (fun t r => 3*(-4*S t r)) (fun t r => 3*(4*C t r))
          (fun t r => (dc t r).const_mul 3) (fun t r => (ds t r).const_mul 3)]
    funext i
    fin_cases i <;> simp [form] <;> ring
  · rw [rotation _ _ (fun t r => 3*(3*S t r)) (fun t r => 3*(-3*C t r))
          (fun t r => (dc_space t r).const_mul 3) (fun t r => (ds_space t r).const_mul 3),
        time _ _ (fun t r => 4*(4*C t r)) (fun t r => -4*(-4*S t r))
          (fun t r => (ds t r).const_mul 4) (fun t r => (dc t r).const_mul (-4))]
    funext i
    fin_cases i <;> simp [form] <;> ring

theorem derivatives_at_origin :
    dX A 0 0 0 0 = ![0,0,-3] ∧ dY A 0 0 0 0 = ![-3,0,0] ∧ dZ A 0 0 0 0 = ![0,-3,0] := by
  have hc := dc_space 0 0
  have hs := ds_space 0 0
  simp only [C,S,mul_zero,sub_zero,Real.sin_zero,Real.cos_zero,mul_one] at hc hs
  have hC : HasDerivAt (C 0) 0 0 := hc
  have hS : HasDerivAt (S 0) (-3) 0 := hs
  refine ⟨?_,?_,?_⟩
  · funext i
    fin_cases i
    · exact (hasDerivAt_const (0:ℝ) (S 0 0+C 0 0)).deriv
    · exact (hC.add_const (S 0 0)).deriv
    · exact (hS.add_const (C 0 0)).deriv
  · funext i
    fin_cases i
    · exact (hS.add_const (C 0 0)).deriv
    · exact (hasDerivAt_const (0:ℝ) (C 0 0+S 0 0)).deriv
    · exact (hC.const_add (S 0 0)).deriv
  · funext i
    fin_cases i
    · exact (hC.const_add (S 0 0)).deriv
    · exact (hS.const_add (C 0 0)).deriv
    · exact (hasDerivAt_const (0:ℝ) (S 0 0+C 0 0)).deriv

/-- The spatial differential has trivial kernel. -/
theorem rank_three (x y z : ℝ)
    (h : x • dX A 0 0 0 0 + y • dY A 0 0 0 0 + z • dZ A 0 0 0 0 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨hx,hy,hz⟩ := derivatives_at_origin
  rw [hx,hy,hz] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp at h0 h1 h2
  exact ⟨h2,h0,h1⟩

/-- The summed field does local work at the origin although each single
    circular mode does zero work alone. -/
theorem power_origin : dot (E 0 0 0 0) (J 0 0 0 0) = 84 := by
  rw [electric,current]
  norm_num [dot,form,S,C]

theorem current_rate : HasDerivAt (fun t => dot (J t 0 0 0) (J t 0 0 0)) 1176 0 := by
  rw [current]
  have h := time_deriv (fun t r => -7*C t r) (fun t r => -7*S t r)
    (fun t r => -7*(-4*S t r)) (fun t r => -7*(4*C t r))
    (fun t r => (dc t r).const_mul (-7)) (fun t r => (ds t r).const_mul (-7)) 0 0 0 0
  have dh := (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
  convert dh using 1
  · rfl
  · norm_num [form,S,C]

theorem current_varies : ∃ t : ℝ, dot (J t 0 0 0) (J t 0 0 0) ≠ dot (J 0 0 0 0) (J 0 0 0 0) := by
  by_contra! h
  have hm := current_rate
  rw [funext h] at hm
  have := hm.unique (hasDerivAt_const 0 _)
  norm_num at this

def projectX (F : Field) : Field := fun t x y z i =>
  (F t x y z i - F t (x + Real.pi/3) y z i) / 2
def projectY (F : Field) : Field := fun t x y z i =>
  (F t x y z i - F t x (y + Real.pi/3) z i) / 2
def projectZ (F : Field) : Field := fun t x y z i =>
  (F t x y z i - F t x y (z + Real.pi/3) i) / 2

theorem shift_C (t r : ℝ) : C t (r+Real.pi/3) = -C t r := by
  unfold C
  rw [show 4*t-3*(r+Real.pi/3) = (4*t-3*r)-Real.pi by ring,Real.cos_sub_pi]

theorem shift_S (t r : ℝ) : S t (r+Real.pi/3) = -S t r := by
  unfold S
  rw [show 4*t-3*(r+Real.pi/3) = (4*t-3*r)-Real.pi by ring,Real.sin_sub_pi]

theorem separateX (t x y z : ℝ) : projectX A t x y z = ![0,C t x,S t x] := by
  funext i
  fin_cases i <;> simp [projectX,A,form,shift_C,shift_S]

theorem separateY (t x y z : ℝ) : projectY A t x y z = ![S t y,0,C t y] := by
  funext i
  fin_cases i <;> simp [projectY,A,form,shift_C,shift_S]

theorem separateZ (t x y z : ℝ) : projectZ A t x y z = ![C t z,S t z,0] := by
  funext i
  fin_cases i <;> simp [projectZ,A,form,shift_C,shift_S]

theorem reconstruct (t x y z : ℝ) :
    projectX A t x y z + projectY A t x y z + projectZ A t x y z = A t x y z := by
  rw [separateX,separateY,separateZ]
  funext i
  fin_cases i <;> simp [A,form]

def HX (F : Field) (t x y z : ℝ) :=
  Qubit.H (projectX F t x y z 1) (projectX F t x y z 2)
def HY (F : Field) (t x y z : ℝ) :=
  Qubit.H (projectY F t x y z 2) (projectY F t x y z 0)
def HZ (F : Field) (t x y z : ℝ) :=
  Qubit.H (projectZ F t x y z 0) (projectZ F t x y z 1)

/-- States evolve with the three projections of the same total potential.
    Their expectations are the current used in maxwell above. -/
theorem schrodinger (t x y z : ℝ) :
    Complex.I • (Qubit.p (3*x)).vel t = HX A t x y z ((Qubit.p (3*x)).pos t) ∧
    Complex.I • (Qubit.p (3*y)).vel t = HY A t x y z ((Qubit.p (3*y)).pos t) ∧
    Complex.I • (Qubit.p (3*z)).vel t = HZ A t x y z ((Qubit.p (3*z)).pos t) := by
  rw [HX,HY,HZ,separateX,separateY,separateZ]
  exact ⟨Qubit.evolves _ _,Qubit.evolves _ _,Qubit.evolves _ _⟩

end ThreeWaves
