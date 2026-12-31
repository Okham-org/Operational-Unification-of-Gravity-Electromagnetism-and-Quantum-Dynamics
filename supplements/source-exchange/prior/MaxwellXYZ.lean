import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Continuum Maxwell equations on Minkowski spacetime in rationalized units.
    The helical family has one spatial wave vector k=(1,2,2). All derivatives
    are ordinary coordinate derivatives, not a differentiation table. -/
noncomputable section
namespace MaxwellXYZ

abbrev V := Fin 3 → ℝ
abbrev Field := ℝ → ℝ → ℝ → ℝ → V

def e : V := ![2/3,1/3,-2/3]
def f : V := ![-2/3,2/3,-1/3]
def space (x y z : ℝ) := x + 2*y + 2*z
def θ (t x y z : ℝ) := 4*t - space x y z

def dT (F : Field) : Field := fun t x y z i => deriv (fun s => F s x y z i) t
def dX (F : Field) : Field := fun t x y z i => deriv (fun s => F t s y z i) x
def dY (F : Field) : Field := fun t x y z i => deriv (fun s => F t x s z i) y
def dZ (F : Field) : Field := fun t x y z i => deriv (fun s => F t x y s i) z

def div (F : Field) (t x y z : ℝ) :=
  dX F t x y z 0 + dY F t x y z 1 + dZ F t x y z 2

def curl (F : Field) : Field := fun t x y z =>
  ![dY F t x y z 2 - dZ F t x y z 1,
    dZ F t x y z 0 - dX F t x y z 2,
    dX F t x y z 1 - dY F t x y z 0]

def box (F : Field) : Field := dT (dT F) - dX (dX F) - dY (dY F) - dZ (dZ F)

def profile (a b s : ℝ) (i : Fin 3) :=
  e i * (a * Real.cos s + b * Real.sin s) + f i * (b * Real.cos s - a * Real.sin s)

def plane (a b : ℝ → ℝ) : Field := fun t x y z => profile (a t) (b t) (space x y z)

theorem profile_space (a b : ℝ) (s : ℝ → ℝ) (x r : ℝ) (hs : HasDerivAt s r x) (i : Fin 3) :
    HasDerivAt (fun y => profile a b (s y) i) (profile (r*b) (-(r*a)) (s x) i) x := by
  have hc := hs.cos
  have hn := hs.sin
  unfold profile
  convert (((hc.const_mul a).add (hn.const_mul b)).const_mul (e i)).add
    (((hc.const_mul b).sub (hn.const_mul a)).const_mul (f i)) using 1
  ring

variable (a b : ℝ → ℝ)

theorem plane_time (t x y z u v : ℝ) (ha : HasDerivAt a u t) (hb : HasDerivAt b v t)
    (i : Fin 3) : HasDerivAt (fun s => plane a b s x y z i)
      (profile u v (space x y z) i) t := by
  let c := Real.cos (space x y z)
  let d := Real.sin (space x y z)
  exact (((ha.mul_const c).add (hb.mul_const d)).const_mul (e i)).add
    (((hb.mul_const c).sub (ha.mul_const d)).const_mul (f i))

theorem plane_x : dX (plane a b) = plane b (-a) := by
  funext t x y z i
  have h : HasDerivAt (fun s => space s y z) 1 x :=
    ((hasDerivAt_id' x).add_const (2*y)).add_const (2*z)
  have e' := (profile_space (a t) (b t) _ _ _ h i).deriv
  simp only [one_mul] at e'
  exact e'

theorem plane_y : dY (plane a b) = plane (fun t => 2*b t) (fun t => -(2*a t)) := by
  funext t x y z i
  have h : HasDerivAt (fun s => space x s z) 2 y := by
    simpa only [space,mul_one] using
      ((((hasDerivAt_id' y).const_mul 2).const_add x).add_const (2*z))
  exact (profile_space (a t) (b t) _ _ _ h i).deriv

theorem plane_z : dZ (plane a b) = plane (fun t => 2*b t) (fun t => -(2*a t)) := by
  funext t x y z i
  have h : HasDerivAt (fun s => space x y s) 2 z := by
    simpa only [space,mul_one] using
      (((hasDerivAt_id' z).const_mul 2).const_add (x + 2*y))
  exact (profile_space (a t) (b t) _ _ _ h i).deriv

theorem plane_div (t x y z : ℝ) : div (plane a b) t x y z = 0 := by
  rw [div,plane_x,plane_y,plane_z]
  simp [plane,profile,e,f]
  ring

theorem plane_curl : curl (plane a b) = plane (fun t => 3*a t) (fun t => 3*b t) := by
  unfold curl
  rw [plane_x,plane_y,plane_z]
  funext t x y z i
  fin_cases i <;> simp [plane,profile,e,f] <;> ring

def A : Field := fun t x y z i => e i * Real.cos (θ t x y z) + f i * Real.sin (θ t x y z)
def E : Field := -(dT A)
def B : Field := curl A
def J : Field := fun t x y z i => -7 * A t x y z i
def c (t : ℝ) := Real.cos (4*t)
def s (t : ℝ) := Real.sin (4*t)

theorem wave : A = plane c s := by
  funext t x y z i
  simp only [A, θ, Real.cos_sub, Real.sin_sub, plane,profile,c,s]

theorem dc (t : ℝ) : HasDerivAt c (-4*s t) t := by
  convert ((hasDerivAt_id' t).const_mul 4).cos using 1
  · rfl
  · unfold s
    ring

theorem ds (t : ℝ) : HasDerivAt s (4*c t) t := by
  convert ((hasDerivAt_id' t).const_mul 4).sin using 1
  · rfl
  · unfold c
    ring

theorem electric : E = plane (fun t => 4*s t) (fun t => -4*c t) := by
  rw [E,wave]
  funext t x y z i
  simp only [Pi.neg_apply,dT,(plane_time c s t x y z _ _ (dc t) (ds t) i).deriv]
  simp only [plane,profile]
  ring

theorem magnetic : B = plane (fun t => 3*c t) (fun t => 3*s t) := by
  rw [B,wave,plane_curl]

theorem current : J = plane (fun t => -7*c t) (fun t => -7*s t) := by
  funext t x y z i
  rw [J,wave]
  simp only [plane,profile]
  ring

theorem dTA : dT A = plane (fun t => -4*s t) (fun t => 4*c t) := by
  rw [wave]
  funext t x y z i
  exact (plane_time c s t x y z _ _ (dc t) (ds t) i).deriv

theorem dTE : dT E = plane (fun t => 4*(4*c t)) (fun t => -4*(-4*s t)) := by
  rw [electric]
  funext t x y z i
  exact (plane_time _ _ t x y z _ _ ((ds t).const_mul 4) ((dc t).const_mul (-4)) i).deriv

theorem dTB : dT B = plane (fun t => 3*(-4*s t)) (fun t => 3*(4*c t)) := by
  rw [magnetic]
  funext t x y z i
  exact (plane_time _ _ t x y z _ _ ((dc t).const_mul 3) ((ds t).const_mul 3) i).deriv

theorem dTTA : dT (dT A) = plane (fun t => -4*(4*c t)) (fun t => 4*(-4*s t)) := by
  rw [dTA]
  funext t x y z i
  exact (plane_time _ _ t x y z _ _ ((ds t).const_mul (-4)) ((dc t).const_mul 4) i).deriv

theorem dAlembert : box A = J := by
  rw [box,dTTA,wave,plane_x,plane_x,plane_y,plane_y,plane_z,plane_z,current]
  funext t x y z i
  simp only [plane,profile,Pi.sub_apply,Pi.neg_apply]
  ring

theorem maxwell (t x y z : ℝ) :
    div E t x y z = 0 ∧ div B t x y z = 0 ∧ curl E t x y z + dT B t x y z = 0 ∧
    curl B t x y z - dT E t x y z = J t x y z ∧ div J t x y z = 0 := by
  rw [dTE,dTB,electric,magnetic,current,plane_curl,plane_curl]
  refine ⟨plane_div _ _ _ _ _ _,plane_div _ _ _ _ _ _,?_,?_,plane_div _ _ _ _ _ _⟩
  · funext i
    simp only [plane,profile,Pi.add_apply,Pi.zero_apply]
    ring
  · funext i
    simp only [plane,profile,Pi.sub_apply]
    ring

def dot (u v : V) := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem orthogonal : dot e e = 1 ∧ dot f f = 1 ∧ dot e f = 0 := by
  norm_num [dot,e,f]

theorem dot_frame (u v U W : ℝ) :
    dot (fun i => e i*u + f i*v) (fun i => e i*U + f i*W) = u*U + v*W := by
  simp [dot,e,f]
  ring

theorem dot_plane (a b u v : ℝ → ℝ) (t x y z : ℝ) :
    dot (plane a b t x y z) (plane u v t x y z) = a t*u t + b t*v t := by
  unfold plane profile
  rw [dot_frame]
  linear_combination (a t*u t + b t*v t) * (Real.sin_sq_add_cos_sq (space x y z))

theorem no_work (t x y z : ℝ) : dot (E t x y z) (J t x y z) = 0 := by
  rw [electric,current,dot_plane]
  ring

theorem source_norm (t x y z : ℝ) : dot (J t x y z) (J t x y z) = 49 := by
  rw [current,dot_plane]
  unfold s c
  linear_combination 49 * (Real.sin_sq_add_cos_sq (4*t))

theorem source_nonzero (t x y z : ℝ) : J t x y z ≠ 0 := by
  intro hj
  have he := source_norm t x y z
  simp [hj,dot] at he

theorem source_changes : J 0 0 0 0 ≠ J (Real.pi/4) 0 0 0 := by
  intro hj
  have hv := congrFun hj 0
  have ht : 4*(Real.pi / 4) = Real.pi := by ring
  norm_num [J,A,θ,space,e,f,ht] at hv

end MaxwellXYZ
