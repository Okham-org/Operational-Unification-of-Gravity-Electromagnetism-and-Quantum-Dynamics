import FreeCoefficients

/-! Identification in the reduced system. The first calculation concerns
a flat, unit circular mode with co-rotating Bloch vector (a,b,0).
The second uses instantaneous measurements in the conformal system. -/
noncomputable section
namespace CoefficientTests
open GravityFlow (Path a b u v z scale speed)
open FreeCoefficients

/-- Substitution of a unit circle of frequency ω and wave number k
into the transverse Bloch and field equations at phase (x,y). -/
def circular (m g k ω x y : ℝ) : Prop :=
  -ω*y = -2*m*y ∧ ω*x = 2*m*x ∧
  (k^2 - ω^2)*x = -g*x ∧ (k^2 - ω^2)*y = -g*y

theorem locked (m g k ω x y : ℝ) (unit : x^2 + y^2 = 1) :
    circular m g k ω x y ↔ ω = 2*m ∧ g = ω^2 - k^2 := by
  constructor
  · rintro ⟨A,B,C,D⟩
    by_cases h : x = 0
    · have hy : y ≠ 0 := by
        intro h'
        norm_num [h,h'] at unit
      constructor
      · apply mul_right_cancel₀ hy
        linarith only [A]
      · apply mul_right_cancel₀ hy
        linarith only [D]
    · constructor
      · exact mul_right_cancel₀ h B
      · apply mul_right_cancel₀ h
        linarith only [C]
  · rintro ⟨rfl,rfl⟩
    unfold circular
    constructor
    · ring
    exact ⟨rfl,by ring,by ring⟩

theorem inferred (m g : ℝ) :
    circular m g 3 4 1 0 ↔ m = 2 ∧ g = 7 := by
  rw [locked _ _ _ _ _ _ (by norm_num)]
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

theorem family (m k x y : ℝ) (unit : x^2 + y^2 = 1) :
    circular m ((2*m)^2-k^2) k (2*m) x y :=
  (locked _ _ _ _ _ _ unit).mpr ⟨rfl,rfl⟩

/-- In a calibrated frame the two derivatives identify the parameters,
provided the corresponding signals are nonzero. -/
theorem identify {κ m g : ℝ} (γ : Path) (t : ℝ) (h : Flow κ m g γ t)
    (hz : κ * z γ t ≠ 0) (hw : a γ t*v γ t - b γ t*u γ t ≠ 0) :
    m = deriv (speed γ) t / (2 * κ * z γ t) ∧
    g = deriv (z γ) t / (2 * (a γ t*v γ t - b γ t*u γ t)) := by
  rw [h.dl.deriv,(rotation γ t h).2.2.deriv]
  unfold dz
  have H : 2*κ*z γ t ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero (by norm_num) hz
  exact ⟨(eq_div_iff H).mpr (by ring),
    (eq_div_iff (mul_ne_zero (by norm_num) hw)).mpr (by ring)⟩

/-- The selected preparation makes the observation map injective
for any fixed nonzero gravitational coupling. -/
theorem read_seed {κ m g l : ℝ} (γ : Path) (h : Flow κ m g γ 0)
    (init : γ 0 = Backreaction.seed l) :
    deriv (speed γ) 0 = 14*κ*m/25 ∧ deriv (z γ) 0 = 48*g/25 := by
  obtain ⟨_,hu,hv,hz⟩ := Backreaction.initial γ init
  rw [h.dl.deriv,(rotation γ 0 h).2.2.deriv,dz,hz,hv,hu]
  simp only [a,b,init,Backreaction.seed]
  constructor <;> ring

end CoefficientTests
