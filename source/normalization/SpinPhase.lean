import HilbertMatter
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- A change of representative of a normalized spinor history.
   No equation of motion is imposed. Requiring the exponentiated
   action to descend to projective histories is an extra postulate. -/
noncomputable section
namespace SpinPhase
open scoped InnerProductSpace ComplexConjugate
open HilbertMatter

variable {v w : Qubit.E} {z : ℂ} {a x y ω : ℝ}

/-- The inner product is antilinear in its first slot. -/
theorem cancel (hz : ‖z‖ = 1) (v w : Qubit.E) :
    ⟪z • v, z • w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,← mul_assoc,mul_comm (conj z) z,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

/-- Raw angular velocity of the change of phase, in radians per unit time. -/
def tangent (z : ℂ) (ω : ℝ) (v w : Qubit.E) :=
  z • (w + ((ω:ℂ)*Complex.I) • v)

theorem kinetic_change (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (w : Qubit.E) (ω : ℝ) :
    kinetic (z • v) (tangent z ω v w) = kinetic v w - ω := by
  rw [kinetic,tangent,cancel hz,inner_add_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,hv,kinetic]
  simp
  ring

/-- Both the rest and the coupling energy are unchanged independently. -/
theorem potential (hz : ‖z‖ = 1) (v : Qubit.E) (x y : ℝ) :
    free (z • v) = free v ∧ coupling x y (z • v) = coupling x y v := by
  simp only [free,coupling,Qubit.j1,Qubit.j2,map_smul,cancel hz,and_self]

theorem invariant_energy (hz : ‖z‖ = 1) (v : Qubit.E) (a x y : ℝ) :
    (⟪z • v, ham a x y (z • v)⟫_ℂ).re = (⟪v, ham a x y v⟫_ℂ).re := by
  rw [map_smul,cancel hz]

theorem density_change (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (w : Qubit.E)
    (ω x y : ℝ) (q : RelEinstein.Tensor) :
    density (kinetic (z • v) (tangent z ω v w)) (free (z • v))
        (coupling x y (z • v)) q =
      density (kinetic v w) (free v) (coupling x y v) q - ω := by
  obtain ⟨f,g⟩ := potential hz v x y
  rw [kinetic_change hz hv,f,g,density,density]
  ring

def phase (u : ℝ) := Complex.exp ((u : ℂ)*Complex.I)
def lift (θ : ℝ → ℝ) (ψ : ℝ → Qubit.E) (t : ℝ) := phase (θ t) • ψ t

variable {θ Ω : ℝ → ℝ} {ψ : ℝ → Qubit.E} {t : ℝ}

theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem lift_deriv (hθ : HasDerivAt θ ω t) (hψ : HasDerivAt ψ w t) :
    HasDerivAt (lift θ ψ) (tangent (phase (θ t)) ω (ψ t) w) t := by
  unfold lift tangent phase
  rw [smul_add,← mul_smul]
  exact ((hθ.ofReal_comp.mul_const Complex.I).cexp).fun_smul hψ

theorem closed_iff (u v : ℝ) :
    phase u = phase v ↔ ∃ n : ℤ, u-v = (n:ℝ)*(2*Real.pi) := by
  rw [phase,phase,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  constructor
  · intro h
    have e := congrArg Complex.im h
    simp at e
    linarith
  · intro h
    rw [show u = v + (n:ℝ)*(2*Real.pi) by linarith]
    push_cast
    ring

/-- If both representatives satisfy the same linear velocity law then
    the angular velocity vanishes. This includes a fixed Schrödinger law. -/
theorem fixed_law (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (D : Qubit.E →L[ℂ] Qubit.E)
    (h : tangent z ω v (D v) = D (z • v)) : ω = 0 := by
  have e := kinetic_change hz hv (D v) ω
  rw [h,map_smul,kinetic,cancel hz,kinetic] at e
  linarith

variable (q : ℝ → RelEinstein.Tensor) (X Y : ℝ → ℝ)

def lag (ψ : ℝ → Qubit.E) (t : ℝ) :=
  density (kinetic (ψ t) (deriv ψ t)) (free (ψ t)) (coupling (X t) (Y t) (ψ t)) (q t)

/-- A is constant in time, e.g. the extensive coefficient εV for a
    homogeneous sector per fixed comoving volume. -/
def action (A a b : ℝ) (ψ : ℝ → Qubit.E) := A * ∫ t in a..b, lag q X Y ψ t

theorem lag_change (hθ : HasDerivAt θ ω t) (hψ : DifferentiableAt ℝ ψ t)
    (hv : ‖ψ t‖ = 1) :
    lag q X Y (lift θ ψ) t = lag q X Y ψ t - ω := by
  rw [lag,(lift_deriv hθ hψ.hasDerivAt).deriv]
  exact density_change (phase_norm (θ t)) hv _ _ _ _ _

variable {b : ℝ}

theorem boundary (A : ℝ)
    (hψ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ ψ t)
    (hv : ∀ t ∈ Set.uIcc a b, ‖ψ t‖ = 1)
    (hθ : ∀ t ∈ Set.uIcc a b, HasDerivAt θ (Ω t) t)
    (hΩ : IntervalIntegrable Ω MeasureTheory.volume a b)
    (hi : IntervalIntegrable (lag q X Y ψ) MeasureTheory.volume a b) :
    action q X Y A a b (lift θ ψ) =
      action q X Y A a b ψ - A * (θ b - θ a) := by
  have e : Set.EqOn (lag q X Y (lift θ ψ)) (fun t => lag q X Y ψ t - Ω t)
      (Set.uIcc a b) := fun t ht => lag_change q X Y (hθ t ht) (hψ t ht) (hv t ht)
  rw [action,intervalIntegral.integral_congr e,intervalIntegral.integral_sub hi hΩ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hθ hΩ,mul_sub,action]

theorem closed_action (A : ℝ)
    (hψ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ ψ t)
    (hv : ∀ t ∈ Set.uIcc a b, ‖ψ t‖ = 1)
    (hθ : ∀ t ∈ Set.uIcc a b, HasDerivAt θ (Ω t) t)
    (hΩ : IntervalIntegrable Ω MeasureTheory.volume a b)
    (hi : IntervalIntegrable (lag q X Y ψ) MeasureTheory.volume a b)
    (hc : phase (θ b) = phase (θ a)) :
    ∃ n : ℤ, action q X Y A a b (lift θ ψ) =
      action q X Y A a b ψ - A * ((n:ℝ)*(2*Real.pi)) := by
  obtain ⟨n,hn⟩ := (closed_iff _ _).mp hc
  exact ⟨n, by rw [boundary q X Y A hψ hv hθ hΩ hi,hn]⟩

def turn (t : ℝ) := t * (2*Real.pi)

theorem one_turn (A : ℝ)
    (hψ : ∀ t ∈ Set.uIcc (0:ℝ) 1, DifferentiableAt ℝ ψ t)
    (hv : ∀ t ∈ Set.uIcc (0:ℝ) 1, ‖ψ t‖ = 1)
    (hi : IntervalIntegrable (lag q X Y ψ) MeasureTheory.volume 0 1) :
    lift turn ψ 0 = ψ 0 ∧ lift turn ψ 1 = ψ 1 ∧
      action q X Y A 0 1 (lift turn ψ) = action q X Y A 0 1 ψ - A * (2*Real.pi) := by
  have ht : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt turn (2*Real.pi) t := by
    intro t _
    have d := (hasDerivAt_id' t).mul_const (2*Real.pi)
    rw [one_mul] at d
    exact d
  refine ⟨by simp [lift,turn,phase],by simp [lift,turn,phase,Complex.exp_two_pi_mul_I],?_⟩
  rw [boundary q X Y A hψ hv (Ω := fun _ => 2*Real.pi) ht intervalIntegrable_const hi]
  simp [turn]

end SpinPhase
