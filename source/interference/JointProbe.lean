import Unified
import ProbeTests
import Mathlib.Tactic.LinearCombination

/-! A charged two-level clock on two prescribed arms.
The phase action, supplied trajectories and balanced analyzer are inputs.
All calibrated conditional responses use the detector of section 6.1.
There is no dynamical field equation in the model. -/
namespace JointProbe
open JointStudy UnifiedStudy TransportStudy
noncomputable section

def plus (z : ℂ) : ℂ := (1+z)/2
def minus (z : ℂ) : ℂ := (1-z)/2
def fringe (z u : ℂ) : ℂ := z * (1+u)/2
def marked (z u : ℂ) : ℂ := z * (1-u)/2

def readPort (W : Family) (z : ℂ) : ℝ :=
  response (W 0) (Hopf.H (plus z) (minus z)).1.re
    (Hopf.H (plus z) (minus z)).1.im (Hopf.H (plus z) (minus z)).2

variable {W : Family} {g e z u r : ℂ}

theorem arm_norm (h : Complex.normSq z = 1) :
    Complex.normSq (plus z) = (1 + z.re)/2 ∧
    Complex.normSq (minus z) = (1 - z.re)/2 := by
  simp only [Complex.normSq_apply] at h
  simp [plus, minus, Complex.normSq_apply, div_eq_mul_inv]
  constructor <;> nlinarith

theorem conditional_port (law : Matches delta W) (c : Standards W) (b : 0 < base (W 0))
    (h : Complex.normSq z = 1) : readPort W z = (1+z.re)/2 := by
  obtain ⟨p,m⟩ := arm_norm h
  have unit : Hopf.Unidad (plus z) (minus z) := by
    unfold Hopf.Unidad
    rw [p,m]
    ring
  exact ((consequences law c b).2.2.2.1 unit).trans p

/-- g includes the phase of the lower level, e is the EM loop factor,
u is the internal tick. r is the analyzer rotation. The equal statistical
weights of the two resolved levels are an explicit preparation. -/
theorem joint_readout (law : Matches delta W) (c : Standards W) (b : 0 < base (W 0))
    (hg : Complex.normSq g = 1) (he : Complex.normSq e = 1)
    (hu : Complex.normSq u = 1) (hr : Complex.normSq r = 1) :
    (readPort W (r*(g*e)) + readPort W (r*(g*e*u)))/2 =
      (1+(r*fringe (g*e) u).re)/2 := by
  have h : Complex.normSq (r*(g*e)) = 1 := by simp [hg,he,hr]
  have k : Complex.normSq (r*(g*e*u)) = 1 := by simp [hg,he,hr,hu]
  rw [conditional_port law c b h,conditional_port law c b k]
  rw [show r*fringe (g*e) u = (r*(g*e) + r*(g*e*u))/2 by unfold fringe; ring]
  simp [div_eq_mul_inv]
  ring

/-- The measured time difference in a static, equal-coordinate dwell.
Other path segments must be balanced or independently corrected. -/
theorem clock_delay (law : Matches delta W) (c : Standards W) (b : 0 < base (W 0)) :
    ∃ k : ℝ, ∀ i j t, clock (W j) t - clock (W i) t =
        (Real.exp (k*j) - Real.exp (k*i))*t := by
  obtain ⟨k,h⟩ := (consequences law c b).2.2.2.2
  exact ⟨k,fun i j t => by rw [h,h,sub_mul]⟩

def phase (a : ℝ) : ℂ := Complex.exp (↑a * Complex.I)

theorem phase_unit (a : ℝ) : Complex.normSq (phase a) = 1 := by
  rw [Complex.normSq_eq_norm_sq,phase,Complex.norm_exp]
  simp

/-- Dwell readings and conditional probabilities from the same classified
instrument. Proper-time coupling, the signed loop phase and analyzer settings
must be physically calibrated before using this equality. -/
theorem classified_interferometer (law : Matches delta W) (c : Standards W)
    (b : 0 < base (W 0)) :
    ∃ k : ℝ, ∀ i j t ω₀ ω α β : ℝ,
      let dt := clock (W j) t - clock (W i) t
      let delay := (Real.exp (k*j)-Real.exp (k*i))*t
      let low := phase (-ω₀*dt)*phase α
      let tick := phase (-ω*dt)
      (readPort W (phase β*low) + readPort W (phase β*(low*tick)))/2 =
        (1+(phase β*fringe (phase (-ω₀*delay)*phase α) (phase (-ω*delay))).re)/2 := by
  obtain ⟨k,h⟩ := clock_delay law c b
  refine ⟨k,?_⟩
  intro i j t ω₀ ω α β
  dsimp only
  rw [h i j t]
  exact joint_readout law c b (phase_unit _) (phase_unit _) (phase_unit _) (phase_unit _)

theorem common_endpoints (a b chiIn chiOut : ℝ) :
    (b+chiOut-chiIn)-(a+chiOut-chiIn) = b-a := by ring

theorem visibility (hz : Complex.normSq z = 1) (hu : Complex.normSq u = 1) :
    Complex.normSq (fringe z u) = (1+u.re)/2 ∧
    Complex.normSq (marked z u) = (1-u.re)/2 := by
  rw [show fringe z u = z*plus u by unfold fringe plus; ring,
    show marked z u = z*minus u by unfold marked minus; ring]
  rw [map_mul,map_mul,hz,one_mul,one_mul]
  exact arm_norm hu

theorem blind_iff (nz : z ≠ 0) : fringe z u = 0 ↔ u = -1 := by
  rw [fringe, div_eq_zero_iff, mul_eq_zero]
  have two : (2 : ℂ) ≠ 0 := by norm_num
  simp only [nz,two,false_or,or_false,add_comm (1 : ℂ),add_eq_zero_iff_eq_neg]

theorem recover (z u : ℂ) :
    fringe z u + marked z u = z ∧ fringe z u - marked z u = z*u := by
  unfold fringe marked
  constructor <;> ring

theorem unique_tick {w v : ℂ} (nz : z ≠ 0) (f : fringe z u = fringe w v)
    (m : marked z u = marked w v) : z = w ∧ u = v := by
  have eq := (recover z u).1.symm.trans ((congrArg₂ (· + ·) f m).trans (recover w v).1)
  subst w
  exact ⟨rfl,mul_left_cancel₀ nz
    ((recover z u).2.symm.trans ((congrArg₂ (· - ·) f m).trans (recover z v).2))⟩

/-- A mixed setting is held out. The determinant test also works for
row-dependent visibility, including a completely blind row. -/
theorem rectangle (g h e k u v : ℂ) :
    fringe (h*k) v * fringe (g*e) u = fringe (h*e) v * fringe (g*k) u := by
  unfold fringe
  ring

theorem anchored_iff {I J : Type*} (F : I → J → ℂ) (i : I) (j : J) (ref : F i j ≠ 0) :
    (∀ a b, F a b * F i j = F a j * F i b) ↔
      ∃ x : I → ℂ, ∃ y : J → ℂ, ∀ a b, F a b = x a * y b := by
  constructor
  · intro test
    refine ⟨fun a => F a j, fun b => F i b / F i j, fun a b => ?_⟩
    rw [← mul_div_assoc, eq_div_iff ref, test]
  · rintro ⟨x,y,h⟩ a b
    rw [h,h,h,h]
    ring

theorem cross_test (a b c d t : ℂ) (h : d*a = b*c) :
    t*d*a - b*c = (t-1)*b*c := by rw [mul_assoc t,h]; ring

theorem bell_product (x z p q : ℝ) (path : x^2+z^2 ≤ 1) (tick : p^2+q^2 ≤ 1) :
    x*q+z*p ≤ 1 := by nlinarith [sq_nonneg (x-q),sq_nonneg (z-p)]

/-- Bound for a finite convex mixture of product responses (Bloch disks). -/
theorem separable {I : Type*} [Fintype I] (w x z p q : I → ℝ)
    (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (path : ∀ i, (x i)^2+(z i)^2 ≤ 1) (tick : ∀ i, (p i)^2+(q i)^2 ≤ 1) :
    ∑ i, w i * (x i*q i+z i*p i) ≤ 1 := by
  calc
    _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (bell_product _ _ _ _ (path i) (tick i)) (pos i)
    _ = 1 := by simpa using mass

theorem correlations (law : Matches delta W) (c : Standards W) (b : 0 < base (W 0))
    (hz : Complex.normSq z = 1) (hu : Complex.normSq u = 1) :
    (readPort W z - readPort W (z*u)) + (readPort W 1 - readPort W u) =
    (marked z u).re + (1-u.re)/2 := by
  rw [conditional_port law c b hz,conditional_port law c b (by simp [hz,hu] : Complex.normSq (z*u) = 1),
    conditional_port law c b (by simp : Complex.normSq 1 = 1),conditional_port law c b hu]
  simp [marked,div_eq_mul_inv]
  ring

/-- X(path) Z(clock) and Z(path) X(clock), each from conditional
balanced readouts. Clock X is calibrated relative to arm A. -/
theorem witness (law : Matches delta W) (c : Standards W) (b : 0 < base (W 0)) :
    (readPort W 1 - readPort W (-1)) + (readPort W 1 - readPort W (-1)) = 2 := by
  rw [conditional_port law c b (by simp : Complex.normSq 1 = 1),
    conditional_port law c b (by simp : Complex.normSq (-1) = 1)]
  norm_num

/-- A known phase inserted on level 1 of arm B is a different intervention
from changing the common electromagnetic phase. -/
theorem flux_only (e z u : ℂ) : fringe (z*e) u = e*fringe z u := by
  unfold fringe
  ring

theorem internal_pulse (q z u : ℂ) :
    2*(q*fringe z u - fringe z (q*u)) = (q-1)*z ∧
    2*(fringe z (q*u) - fringe z u) = (q-1)*(z*u) := by
  unfold fringe
  constructor <;> ring

theorem pulse_identifies {q w v : ℂ} (nz : z ≠ 0) (nq : q ≠ 1)
    (first : fringe z u = fringe w v)
    (second : fringe z (q*u) = fringe w (q*v)) : z = w ∧ u = v := by
  obtain ⟨az,au⟩ := internal_pulse q z u
  rw [first,second] at az au
  have nzq := sub_ne_zero.mpr nq
  have eq := mul_left_cancel₀ nzq (az.symm.trans (internal_pulse q w v).1)
  have both := mul_left_cancel₀ nzq (au.symm.trans (internal_pulse q w v).2)
  subst w
  exact ⟨rfl,mul_left_cancel₀ nz both⟩

theorem zero_contrast (z : ℂ) : fringe z (-1) = 0 ∧ fringe z ((-1)*(-1)) = z := by
  unfold fringe
  constructor <;> ring

end
end JointProbe
