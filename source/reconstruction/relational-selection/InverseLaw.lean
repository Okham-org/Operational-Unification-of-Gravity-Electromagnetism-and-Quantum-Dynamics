import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Inverse problem for the state-dependent part V of the density K − V in
§17.15. The frame, variables and composition laws below are additional
hypotheses. The kinetic, electromagnetic and gravitational densities are not
classified. Bloch readings are extended linearly to allow traceless tests.
-/
noncomputable section
namespace InverseLaw

open Filter Topology

/-- A signed scalar response admitting exact doubling of increments and a
derivative only at zero is affine. No smoothness elsewhere is imposed. -/
theorem affine_of_doubling {f : ℝ → ℝ}
    (scale : ∀ t, f (2*t) - f 0 = 2 * (f t - f 0))
    (regular : DifferentiableAt ℝ f 0) (t : ℝ) :
    f t = f 0 + t * (f 1 - f 0) := by
  have affine (x : ℝ) : f x = f 0 + x * deriv f 0 := by
    by_cases hx : x = 0
    · simp [hx]
    let r : ℕ → ℝ := fun n => (1/2:ℝ)^n * x
    have nz (n : ℕ) : r n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hx
    have conv : Tendsto r atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall nz⟩
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
          (by norm_num)).mul_const x
    have same (n : ℕ) : slope f 0 (r n) = slope f 0 x := by
      induction n with
      | zero => simp [r]
      | succ n ih =>
        refine Eq.trans ?_ ih
        have h : 2*r (n+1) = r n := by unfold r; rw [pow_succ]; ring
        rw [slope_def_field,slope_def_field,← h,scale,sub_zero,sub_zero]
        field_simp [nz (n+1)]
    have val := regular.hasDerivAt.tendsto_slope.comp conv
    have dt : deriv f 0 = slope f 0 x := tendsto_nhds_unique val
      (show Tendsto (slope f 0 ∘ r) atTop (𝓝 (slope f 0 x)) from by
        simpa only [Function.comp_def,same] using
          (tendsto_const_nhds (x := slope f 0 x) (f := (atTop : Filter ℕ))))
    rw [dt,slope_def_field,sub_zero]
    field_simp
    ring
  rw [affine t,affine 1]
  ring

/-- Arguments N,R,x,y,u,v,z in that order. Only positive lapse and scale
are physical. K, the fixed kinetic term, is excluded. -/
abbrev Potential := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- Clock density, change of spatial units, simultaneous planar rotations
and linear response in the traceless state coordinates on one field axis. -/
structure Frame (V : Potential) : Prop where
  clock : ∀ N R x y u v z k : ℝ, 0 < N → 0 < R → 0 < k →
    V (k*N) R x y u v z = k * V N R x y u v z
  length : ∀ R x y u v z k : ℝ, 0 < R → 0 < k →
    V 1 (k*R) (k*x) (k*y) u v z = V 1 R x y u v z
  rotate : ∀ x y u v z c s : ℝ, c^2+s^2 = 1 →
    V 1 1 (c*x-s*y) (s*x+c*y) (c*u-s*v) (s*u+c*v) z = V 1 1 x y u v z
  state : ∀ t u v z : ℝ, V 1 1 t 0 u v z =
    u * V 1 1 t 0 1 0 0 + v * V 1 1 t 0 0 1 0 + z * V 1 1 t 0 0 0 1

def Doubling (V : Potential) : Prop :=
  ∀ t u v z, V 1 1 (2*t) 0 u v z - V 1 1 0 0 u v z =
    2 * (V 1 1 t 0 u v z - V 1 1 0 0 u v z)

def Regular (V : Potential) : Prop :=
  ∀ u v z, DifferentiableAt ℝ (fun t => V 1 1 t 0 u v z) 0

def Mirror (V : Potential) : Prop :=
  ∀ x y u v z, V 1 1 x (-y) u (-v) z = V 1 1 x y u v z

/-- No preference for a handed response has yet been imposed. -/
def family (m g h : ℝ) : Potential :=
  fun N R x y u v z => N * (m*z + (g*(x*u+y*v) + h*(x*v-y*u))/R)

def Represents (V : Potential) (m g h : ℝ) : Prop :=
  ∀ N R x y u v z, 0 < N → 0 < R → V N R x y u v z = family m g h N R x y u v z

def mass (V : Potential) := V 1 1 0 0 0 0 1
def direct (V : Potential) := V 1 1 1 0 1 0 0
def handed (V : Potential) := V 1 1 1 0 0 1 0

variable {V : Potential}

/-- Independent changes of clock and spatial units determine the extension
to arbitrary lapse from one reference frame, including off the line N = R. -/
theorem units (a : Frame V) (N R x y u v z : ℝ) (n : 0 < N) (r : 0 < R) :
    V N R x y u v z = N * V 1 1 (x/R) (y/R) u v z := by
  have C := a.clock 1 R x y u v z N one_pos r n
  have S := a.length 1 (x/R) (y/R) u v z R one_pos r
  rw [mul_one] at C S
  rw [mul_div_cancel₀ _ r.ne',mul_div_cancel₀ _ r.ne'] at S
  rw [C,S]

theorem axis (a : Frame V) (d : Doubling V) (b : Regular V) (t u v z : ℝ) :
    V 1 1 t 0 u v z = mass V*z + t*(direct V*u + handed V*v) := by
  have aff (w i j k : ℝ) : V 1 1 w 0 i j k = V 1 1 0 0 i j k +
      w * (V 1 1 1 0 i j k - V 1 1 0 0 i j k) :=
    affine_of_doubling (fun t => d t i j k) (b i j k) w
  have turn (w i j k : ℝ) : V 1 1 (-w) 0 (-i) (-j) k = V 1 1 w 0 i j k := by
    simpa using a.rotate w 0 i j k (-1) 0 (by norm_num)
  have ex : V 1 1 0 0 1 0 0 = 0 := by
    have eq := turn 0 1 0 0
    rw [neg_zero,a.state 0 (-1) 0 0] at eq
    linarith
  have ey : V 1 1 0 0 0 1 0 = 0 := by
    have eq := turn 0 0 1 0
    rw [neg_zero,a.state 0 0 (-1) 0] at eq
    linarith
  have ez : V 1 1 1 0 0 0 1 = V 1 1 0 0 0 0 1 := by
    have eq := turn 1 0 0 1
    rw [neg_zero,aff (-1) 0 0 1] at eq
    linarith
  rw [aff t u v z,a.state 0 u v z,a.state 1 u v z,ex,ey,ez]
  unfold mass direct handed
  ring


/-- The basis tests fix all couplings uniquely, but give no numerical
prediction without data or further laws. -/
theorem readout {m g h : ℝ} (p : Represents V m g h) :
    mass V = m ∧ direct V = g ∧ handed V = h := by
  refine ⟨?_,?_,?_⟩
  · simpa [family,mass] using p 1 1 0 0 0 0 1 one_pos one_pos
  · simpa [family,direct] using p 1 1 1 0 1 0 0 one_pos one_pos
  · simpa [family,handed] using p 1 1 1 0 0 1 0 one_pos one_pos

theorem classify (a : Frame V) (d : Doubling V) (b : Regular V) :
    Represents V (mass V) (direct V) (handed V) := by
  have ref (x y u v z : ℝ) : V 1 1 x y u v z = mass V*z +
      (direct V*(x*u + y*v) + handed V*(x*v-y*u)) := by
    by_cases zero : x^2 + y^2 = 0
    · have X : x = 0 := by nlinarith [sq_nonneg y]
      have Y : y = 0 := by nlinarith [sq_nonneg x]
      rw [X,Y,axis a d b]
      ring
    let r := Real.sqrt (x^2 + y^2)
    have nn : 0 ≤ x^2 + y^2 := by positivity
    have rr : 0 < r := Real.sqrt_pos_of_pos (lt_of_le_of_ne nn (Ne.symm zero))
    have sq : r^2 = x^2 + y^2 := Real.sq_sqrt nn
    have unit : (x/r)^2 + (-y/r)^2 = 1 := by field_simp; linarith
    have rot := a.rotate x y u v z (x/r) (-y/r) unit
    have X : x/r*x - -y/r*y = r := by field_simp; linarith
    have Y : -y/r*x + x/r*y = 0 := by ring
    rw [← rot,X,Y,axis a d b]
    field_simp
    ring
  intro N R x y u v z n r
  rw [units a N R x y u v z n r,ref]
  unfold family
  ring

/-- Symmetry under one reflection is equivalent to zero handed coupling. -/
theorem mirror_iff {m g h : ℝ} (p : Represents V m g h) : Mirror V ↔ h = 0 := by
  constructor
  · intro test
    have t := test 1 0 0 1 0
    simp only [p 1 1 _ _ _ _ _ one_pos one_pos,family] at t
    linarith
  · intro zero x y u v z
    simp only [p 1 1 _ _ _ _ _ one_pos one_pos,family,zero]
    ring

/-- Reflected readings isolate the parity-even part and the size of the
parity-odd response. This includes the degenerate case x*v = y*u. -/
theorem reflection_test {m g h : ℝ} (p : Represents V m g h) (x y u v z : ℝ) :
    let A := V 1 1 x y u v z
    let B := V 1 1 x (-y) u (-v) z
    let E := m*z + g*(x*u+y*v)
    (A+B)/2 = E ∧ max A B = E + |h*(x*v-y*u)| := by
  dsimp only
  simp only [p 1 1 _ _ _ _ _ one_pos one_pos,family]
  constructor
  · ring
  · rw [abs_eq_max_neg,← max_add_add_left]
    congr 1 <;> ring

/-- The v0.10 density K − V follows on every allowed background. -/
theorem recovered (a : Frame V) (d : Doubling V) (b : Regular V) (j : Mirror V)
    (K N R x y u v z : ℝ) (n : 0 < N) (r : 0 < R) :
    K - V N R x y u v z = K - N * (mass V*z + direct V*(x*u+y*v)/R) := by
  have p := classify a d b
  rw [p N R x y u v z n r,family,(mirror_iff p).mp j]
  ring

/-- Every triple realizes the assumptions without mirror symmetry. -/
theorem realize (m g h : ℝ) :
    Frame (family m g h) ∧ Doubling (family m g h) ∧ Regular (family m g h) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intros; unfold family; ring
  · intro R x y u v z k r c
    unfold family
    field_simp
  · intro x y u v z c s unit
    have dot : (c*x-s*y)*(c*u-s*v) + (s*x+c*y)*(s*u+c*v) = x*u+y*v := by
      linear_combination (x*u+y*v) * unit
    have cross : (c*x-s*y)*(s*u+c*v) - (s*x+c*y)*(c*u-s*v) = x*v-y*u := by
      linear_combination (x*v-y*u) * unit
    rw [family,dot,cross,family]
  · intros; unfold family; ring
  · intro t u v z; unfold family; ring
  · intro u v z
    simp only [family,div_one,one_mul]
    fun_prop

theorem independent (m g : ℝ) :
    Frame (family m g 0) ∧ Doubling (family m g 0) ∧ Regular (family m g 0) ∧
    Mirror (family m g 0) ∧ Represents (family m g 0) m g 0 := by
  obtain ⟨a,d,b⟩ := realize m g 0
  have p : Represents (family m g 0) m g 0 := by unfold Represents; intros; rfl
  exact ⟨a,d,b,(mirror_iff p).mpr rfl,p⟩

theorem no_mirror :
    ∃ V, Frame V ∧ Doubling V ∧ Regular V ∧ ¬ Mirror V ∧
      ∀ m g, ¬ Represents V m g 0 := by
  obtain ⟨a,d,b⟩ := realize 0 0 1
  have p : Represents (family 0 0 1) 0 0 1 := by unfold Represents; intros; rfl
  have j : ¬ Mirror (family 0 0 1) := fun t => one_ne_zero ((mirror_iff p).mp t)
  exact ⟨_,a,d,b,j,fun _ _ q => j ((mirror_iff q).mpr rfl)⟩


/-- Rotations and change of units allow radial corrections to the
longitudinal energy. Taking f = id and f = sqrt separates two assumptions. -/
def radial (f : ℝ → ℝ) : Potential :=
  fun N R x y _ _ z => N * f ((x^2 + y^2) / R^2) * z

theorem symmetric (f : ℝ → ℝ) : Frame (radial f) ∧ Mirror (radial f) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intros; unfold radial; ring
  · intro R x y u v z k r c
    have eq : ((k*x)^2 + (k*y)^2) / (k*R)^2 = (x^2 + y^2) / R^2 := by
      field_simp
    rw [radial,eq,radial]
  · intro x y u v z c s unit
    have eq : (c*x-s*y)^2 + (s*x+c*y)^2 = x^2+y^2 := by
      linear_combination (x^2+y^2) * unit
    rw [radial,eq,radial]
  · intros; unfold radial; ring
  · intro x y u v z; rw [radial,neg_sq,radial]

theorem beyond {f : ℝ → ℝ} (change : f 0 ≠ f 1) (m g h : ℝ) :
    ¬ Represents (radial f) m g h := by
  intro p
  have E := p 1 1 0 0 0 0 1 one_pos one_pos
  have F := p 1 1 1 0 0 0 1 one_pos one_pos
  simp [radial,family] at E F
  exact change (E.trans F.symm)

theorem no_doubling :
    ∃ V, Frame V ∧ Regular V ∧ Mirror V ∧ ¬ Doubling V ∧
      ∀ m g h, ¬ Represents V m g h := by
  obtain ⟨a,j⟩ := symmetric id
  have b : Regular (radial id) := by
    intro u v z
    simp [radial]
  have out := beyond (f := id) (by simp)
  exact ⟨_,a,b,j,fun d => out _ _ _ (classify a d b),out⟩

theorem no_regularity :
    ∃ V, Frame V ∧ Doubling V ∧ Mirror V ∧ ¬ Regular V ∧
      ∀ m g h, ¬ Represents V m g h := by
  obtain ⟨a,j⟩ := symmetric Real.sqrt
  have d : Doubling (radial Real.sqrt) := by
    intro t u v z
    simp [radial,Real.sqrt_sq_eq_abs,abs_mul]
    ring
  have out := beyond (f := Real.sqrt) (by simp)
  exact ⟨_,a,d,j,fun b => out _ _ _ (classify a d b),out⟩


/-- Under mirror symmetry, ray data are needed only on the two states
(1,0,0) and (0,0,1). The tests cover all signed t, not two samples. -/
def Probe (V : Potential) (u z : ℝ) : Prop :=
  (∀ t, V 1 1 (2*t) 0 u 0 z - V 1 1 0 0 u 0 z =
      2 * (V 1 1 t 0 u 0 z - V 1 1 0 0 u 0 z)) ∧
  DifferentiableAt ℝ (fun t => V 1 1 t 0 u 0 z) 0

theorem two_probes (a : Frame V) (j : Mirror V) (X : Probe V 1 0) (Z : Probe V 0 1) :
    Represents V (mass V) (direct V) 0 := by
  have E (t u v z : ℝ) : V 1 1 t 0 u v z =
      u * V 1 1 t 0 1 0 0 + z * V 1 1 t 0 0 0 1 := by
    have H := j t 0 0 1 0
    rw [neg_zero,a.state t 0 (-1) 0] at H
    have zero : V 1 1 t 0 0 1 0 = 0 := by linarith
    rw [a.state,zero,mul_zero,add_zero]
  have d : Doubling V := by
    intro t u v z
    rw [E _ u v z,E 0 u v z,E t u v z]
    linear_combination u * X.1 t + z * Z.1 t
  have b : Regular V := by
    intro u v z
    simp_rw [E _ u v z]
    exact (X.2.const_mul u).add (Z.2.const_mul z)
  have p := classify a d b
  rw [← (mirror_iff p).mp j]
  exact p


/-! Local inverse work for the conformal two-mode energy in §17.18.
The oscillator energy, conformal clock and the scale-work term m*l*z
are inputs. The accelerations and state velocities are unknowns. -/

def energy (m g r x y p q u v z : ℝ) :=
  (p^2 + q^2 + 9*(x^2 + y^2))/2 + m*r*z + g*(x*u + y*v)

/-- A, B are the field accelerations. U, V', Z are the state velocities. -/
def drift (m g r x y u v A B U V' Z p q : ℝ) :=
  p*(A+9*x+g*u) + q*(B+9*y+g*v) + (g*x*U + g*y*V' + m*r*Z)

theorem energy_rate {r x y p q u v z : ℝ → ℝ} {t A B l U V' Z : ℝ} (m g : ℝ)
    (dx : HasDerivAt x (p t) t) (dy : HasDerivAt y (q t) t)
    (dp : HasDerivAt p A t) (dq : HasDerivAt q B t) (dr : HasDerivAt r l t)
    (du : HasDerivAt u U t) (dv : HasDerivAt v V' t) (dz : HasDerivAt z Z t) :
    HasDerivAt (fun s => energy m g (r s) (x s) (y s) (p s) (q s) (u s) (v s) (z s))
      (m*l*z t + drift m g (r t) (x t) (y t) (u t) (v t) A B U V' Z (p t) (q t)) t := by
  have E := (((dp.fun_pow 2).fun_add (dq.fun_pow 2)).fun_add
    (((dx.fun_pow 2).fun_add (dy.fun_pow 2)).const_mul 9)).div_const 2
  have D := (E.fun_add ((dr.const_mul m).fun_mul dz)).fun_add
    (((dx.fun_mul du).fun_add (dy.fun_mul dv)).const_mul g)
  unfold energy drift
  convert D using 1
  push_cast
  ring

/-- All four probes have p²+q²=1 and hence identical total energy.
The same acceleration and state velocity must apply to all four.
Three noncollinear probes would suffice. -/
def Work (m g r x y u v A B U V' Z : ℝ) : Prop :=
  let D := drift m g r x y u v A B U V' Z
  D 1 0 = 0 ∧ D (-1) 0 = 0 ∧ D 0 1 = 0 ∧ D 0 (-1) = 0

theorem work_iff (m g r x y u v A B U V' Z : ℝ) :
    Work m g r x y u v A B U V' Z ↔
      A = -9*x-g*u ∧ B = -9*y-g*v ∧ g*x*U + g*y*V' + m*r*Z = 0 := by
  unfold Work drift
  constructor
  · rintro ⟨h,i,j,k⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,h⟩
    simp only [h]
    exact ⟨by ring,by ring,by ring,by ring⟩

/-- A velocity orthogonal to two nonparallel vectors is a scalar
multiple of their cross product. -/
theorem perpendicular (a b c u v z U V' Z : ℝ)
    (apart : b*z-c*v ≠ 0 ∨ c*u-a*z ≠ 0 ∨ a*v-b*u ≠ 0)
    (drive : a*U + b*V' + c*Z = 0) (norm : u*U + v*V' + z*Z = 0) :
    ∃ k : ℝ, U = k*(b*z-c*v) ∧ V' = k*(c*u-a*z) ∧ Z = k*(a*v-b*u) := by
  have uv : V'*(b*z-c*v) = U*(c*u-a*z) := by
    linear_combination z*drive - c*norm
  have uz : Z*(b*z-c*v) = U*(a*v-b*u) := by
    linear_combination b*norm - v*drive
  have vz : Z*(c*u-a*z) = V'*(a*v-b*u) := by
    linear_combination u*drive - a*norm
  rcases apart with p|p|p
  · refine ⟨U/(b*z-c*v),?_,?_,?_⟩
    · exact (div_mul_cancel₀ _ p).symm
    · rw [div_mul_eq_mul_div,eq_div_iff p]; exact uv
    · rw [div_mul_eq_mul_div,eq_div_iff p]; exact uz
  · refine ⟨V'/(c*u-a*z),?_,?_,?_⟩
    · rw [div_mul_eq_mul_div,eq_div_iff p]; exact uv.symm
    · exact (div_mul_cancel₀ _ p).symm
    · rw [div_mul_eq_mul_div,eq_div_iff p]; exact vz
  · refine ⟨Z/(a*v-b*u),?_,?_,?_⟩
    · rw [div_mul_eq_mul_div,eq_div_iff p]; exact uz.symm
    · rw [div_mul_eq_mul_div,eq_div_iff p]; exact vz.symm
    · exact (div_mul_cancel₀ _ p).symm

/-- Necessary and sufficient. The scalar k can vary by state. The value 2
from Schrödinger evolution is compatible, but so are 0, 1 and −2.
This statement concerns pointwise velocities, not existence of flows. -/
theorem inverse_dynamics (m g r x y u v z A B U V' Z : ℝ)
    (apart : g*y*z-m*r*v ≠ 0 ∨ m*r*u-g*x*z ≠ 0 ∨ g*x*v-g*y*u ≠ 0) :
    Work m g r x y u v A B U V' Z ∧ u*U + v*V' + z*Z = 0 ↔
      A = -9*x-g*u ∧ B = -9*y-g*v ∧
        ∃ k : ℝ, U = k*(g*y*z-m*r*v) ∧ V' = k*(m*r*u-g*x*z) ∧ Z = k*(g*x*v-g*y*u) := by
  rw [work_iff]
  constructor
  · rintro ⟨⟨a,b,c⟩,d⟩
    exact ⟨a,b,perpendicular _ _ _ _ _ _ _ _ _ apart c d⟩
  · rintro ⟨a,b,k,rfl,rfl,rfl⟩
    exact ⟨⟨a,b,by ring⟩,by ring⟩

/-! A single rate for all points requires extra structure. Here we
test superposition separately in the drive and in the state. -/
abbrev Axis := ℝ × ℝ × ℝ

def X : Axis := (1,0,0)
def Y : Axis := (0,1,0)
def Z : Axis := (0,0,1)

def dot (a b : Axis) : ℝ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def torque (k : ℝ) (a b : Axis) : Axis :=
  (k*(a.2.1*b.2.2 - a.2.2*b.2.1), k*(a.2.2*b.1 - a.1*b.2.2), k*(a.1*b.2.1 - a.2.1*b.1))

/-- The basis expansion is real linearity, with no choice of response
coefficients in the three columns. -/
def Superpose (L : Axis → Axis) : Prop :=
  ∀ s, L s = s.1 • L X + s.2.1 • L Y + s.2.2 • L Z

def generator (L : Axis → Axis) : Axis := ((L Y).2.2,(L Z).1,(L X).2.1)

/-- Orthogonality to every input makes a linear response skew. -/
theorem skew (L : Axis → Axis) (lin : Superpose L) (norm : ∀ s, dot s (L s) = 0)
    (s : Axis) : L s = torque 1 (generator L) s := by
  have x := norm X
  have y := norm Y
  have z := norm Z
  have xy := norm (1,1,0)
  have xz := norm (1,0,1)
  have yz := norm (0,1,1)
  rw [lin] at xy xz yz
  rw [lin]
  simp [dot,X,Y,Z] at x y z xy xz yz
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals simp [torque,generator,X,Y,Z,x,y,z] at xy xz yz ⊢
  · linear_combination s.2.1 * xy
  · linear_combination s.2.2 * yz
  · linear_combination s.1 * xz

structure Universal (J : Axis → Axis → Axis) : Prop where
  drive : ∀ s, Superpose (fun h => J h s)
  state : ∀ h, Superpose (J h)
  work : ∀ h s, dot h (J h s) = 0
  norm : ∀ h s, dot s (J h s) = 0

def rate (J : Axis → Axis → Axis) : ℝ := (J X Y).2.2

theorem global_rate {J : Axis → Axis → Axis} (a : Universal J) :
    ∀ h s, J h s = torque (rate J) h s := by
  let G := fun h => generator (J h)
  have flow (h s : Axis) : J h s = torque 1 (G h) s :=
    skew (J h) (a.state h) (a.norm h) s
  have lin : Superpose G := by
    intro w
    unfold G generator
    have grow (s : Axis) : J w s = w.1 • J X s + w.2.1 • J Y s + w.2.2 • J Z s :=
      a.drive s w
    rw [grow Y,grow Z,grow X]
    rfl
  have stay (h s : Axis) : dot h (torque 1 (G h) s) = 0 := by
    rw [← flow]
    exact a.work h s
  have xy := stay X Y
  have xz := stay X Z
  have yx := stay Y X
  have yz := stay Y Z
  have zx := stay Z X
  have zy := stay Z Y
  have p := stay (1,1,1) Y
  have q := stay (1,1,1) Z
  rw [lin] at p q
  simp [dot,torque,X,Y,Z] at xy xz yx yz zx zy
  simp [dot,torque,X,Y,Z,xy,xz,yx,yz,zx,zy] at p q
  intro h s
  rw [flow,lin]
  change _ = torque (G X).1 h s
  have u : (G Y).2.1 = (G X).1 := by unfold X Y; linarith
  have v : (G Z).2.2 = (G X).1 := by unfold X Z; linarith
  unfold X Y Z at *
  simp [torque,xy,xz,yx,yz,zx,zy,u,v]
  exact ⟨by ring,by ring,by ring⟩

theorem torque_laws (k : ℝ) : Universal (torque k) := by
  constructor
  · intro s h
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [torque,X,Y,Z] <;> ring
  · intro h s
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [torque,X,Y,Z] <;> ring
  · intro h s; unfold dot torque; ring
  · intro h s; unfold dot torque; ring

/-- On the full linear extension the rate is a constant. One calibrated
reading fixes it, but every real rate is permitted before calibration. -/
theorem universal_iff (J : Axis → Axis → Axis) :
    Universal J ↔ ∃! k : ℝ, J = torque k := by
  constructor
  · intro a
    refine ⟨rate J,funext (fun h => funext (global_rate a h)),?_⟩
    rintro k rfl
    simp [rate,X,Y,torque]
  · rintro ⟨k,rfl,_⟩
    exact torque_laws k

/-- The factor 2 is equivalent to one calibrated reading within this
class. The basis test is on the extension to arbitrary drive axes. -/
theorem calibrated {J : Axis → Axis → Axis} (a : Universal J) :
    (J X Y).2.2 = 2 ↔ J = torque 2 := by
  constructor
  · intro h
    have e : rate J = 2 := h
    rw [← e]
    exact funext (fun x => funext (global_rate a x))
  · rintro rfl
    simp [torque,X,Y]

end InverseLaw
