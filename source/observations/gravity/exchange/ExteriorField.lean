import Exchange
import Matter

/-! Spherical static ansatz. Use r²-scaled orthonormal Einstein components
as the geometric input, as in Rigidity. No tensor engine is presumed. -/
noncomputable section
namespace ExteriorField
open Exchange

def first (d E r : ℝ) := E/r^2 - 2*d*E/r^3
def second (d E r : ℝ) := -2*E/r^3 + 6*d*E/r^4
def A (d E r : ℝ) := r * first d E r / (2 * W d E r)
def J (d E r : ℝ) := r^2 * second d E r / (2 * W d E r) - (A d E r)^2
def D (b E r : ℝ) := r * first b E r
def rho (b E r : ℝ) := 1 - W b E r - D b E r
def pr (d b E r : ℝ) := 2 * W b E r * A d E r - 1 + W b E r
def pt (d b E r : ℝ) := W b E r * (J d E r + A d E r) +
  D b E r / 2 * (A d E r + 1)
def NCC (d b E : ℝ) : Prop := ∀ r > 2, 0 ≤ rho b E r + pr d b E r ∧
  0 ≤ rho b E r + pt d b E r

variable {d b E r : ℝ}

theorem derivative (hr : 2 < r) (d E : ℝ) :
    HasDerivAt (W d E) (first d E r) r := by
  have hp : 0 < r := by linarith
  have f := hasDerivAt_id' r
  have h := ((hasDerivAt_const r E).fun_div f hp.ne').const_sub 1
  refine (h.add ((hasDerivAt_const r (d*E)).fun_div (f.fun_pow 2)
    (pow_ne_zero _ hp.ne'))).congr_deriv ?_
  unfold first
  field_simp
  ring

theorem derivative₂ (hr : 2 < r) (d E : ℝ) :
    HasDerivAt (first d E) (second d E r) r := by
  have hp : 0 < r := by linarith
  have f := hasDerivAt_id' r
  have h := (hasDerivAt_const r E).fun_div (f.fun_pow 2) (pow_ne_zero _ hp.ne')
  refine (h.sub ((hasDerivAt_const r (2*d*E)).fun_div (f.fun_pow 3)
    (pow_ne_zero _ hp.ne'))).congr_deriv ?_
  unfold second
  field_simp
  ring

theorem density (hr : 2 < r) (b E : ℝ) : rho b E r = b*E/r^2 := by
  have hp : 0 < r := by linarith
  unfold rho D W first
  field_simp
  ring

theorem reduction (L v : ℝ) (hz : W b E r = W d E r * L)
    (hu : first b E r = first d E r * L + W d E r * v) :
    rho b E r + pr d b E r = Rigidity.radial r (W d E r) (first d E r) L v ∧
    rho b E r + pt d b E r =
      Rigidity.tangential r (W d E r) (first d E r) (second d E r) L v := by
  unfold rho pr pt D
  rw [hz,hu]
  exact ⟨rfl,rfl⟩

theorem hydrostatic (hr : 2 < r) (hw : 0 < W d E r) (b : ℝ) :
    HasDerivAt (pr d b E) ((2 * pt d b E r - A d E r *
      (rho b E r + pr d b E r))/r) r := by
  have hp : 0 < r := by linarith
  have ha := ((hasDerivAt_id' r).mul (derivative₂ hr d E)).div
    ((derivative hr d E).const_mul 2) (by positivity)
  have f := derivative hr b E
  refine ((((f.const_mul 2).mul ha).sub_const 1).add f).congr_deriv ?_
  unfold pt rho pr J D A
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

theorem diagonal (hr : 2 < r) (hw : 0 < W d E r) :
    rho d E r + pr d d E r = 0 ∧ rho d E r + pt d d E r = 2*d*E/r^2 := by
  have hp : 0 < r := by linarith
  constructor
  · unfold rho pr D A
    field_simp
    ring
  · calc
      _ = 1 - W d E r + r^2 * second d E r / 2 := by
        unfold rho pt J D A
        field_simp
        ring
      _ = _ := by
        unfold W second
        field_simp
        ring

theorem diagonal_NCC (hd : d ∈ UnitRange) (hE : E ∈ UnitRange) : NCC d d E := by
  intro r hr
  obtain ⟨a,b'⟩ := diagonal hr (bounds hd hr hE).1
  rw [a,b']
  have := hd.1
  have := hE.1
  exact ⟨le_rfl,by positivity⟩

def tensor (d b E r : ℝ) : Matter.Stress :=
  ⟨rho b E r, fun _ => 0, fun i j =>
    if i = j then (if i = 0 then pr d b E r else pt d b E r) else 0⟩

theorem observers (d b E : ℝ) :
    NCC d b E ↔ ∀ r > 2, Matter.lower (tensor d b E r) := by
  simp_rw [Matter.lower_iff]
  constructor
  · intro h r hr n hn
    obtain ⟨f,g⟩ := h r hr
    have e : (n 0)^2 + (n 1)^2 + (n 2)^2 = 1 := by
      simpa only [Matter.direction, Fin.sum_univ_three] using hn
    calc
      0 ≤ (rho b E r + pr d b E r)*(n 0)^2 +
          (rho b E r + pt d b E r)*((n 1)^2+(n 2)^2) := by positivity
      _ = Matter.charge (tensor d b E r) n := by
        norm_num [Matter.charge,Matter.flux,Matter.pressure,tensor,Fin.sum_univ_three]
        linear_combination rho b E r * e
  · intro h r hr
    have f := h r hr Matter.axis Matter.axis_unit
    have g := h r hr ![0,1,0] (by norm_num [Matter.direction,Fin.sum_univ_three])
    norm_num [Matter.charge,Matter.flux,Matter.pressure,tensor,Fin.sum_univ_three,Matter.axis] at f g
    exact ⟨f,g⟩

end ExteriorField
