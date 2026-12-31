import Palatini
import MetricEquation
import TidalReadout
import Exterior
import Unmarked

/-!
Two independent bridges. Metric variations of a chosen action constrain a
static survey when its tidal trace is the time-time Ricci component of
the same geometry. The Schwarzschild inverse uses only the original
two-level signal and the supplied exterior law, without an extra pulse.
-/
noncomputable section
namespace Bridge
open MaxwellStress CouplingScales MetricEquation Filter
open scoped Topology

variable (p : Parameters) (f : MaxwellStress.Jet) (d : GaugeMatter.Jet)

/-- Variation at a normal point. The paths of connection and derivative
    data must correspond to the same metric variation in an application. -/
theorem first_metric (k : Form) (Γ : ℝ → Palatini.Connection)
    (D : ℝ → Palatini.Derivative) (H : Palatini.Derivative)
    (h0 : Γ 0 = 0) (hg : ∀ a b c, DifferentiableAt ℝ (fun t => Γ t a b c) 0)
    (hd : ∀ a b c e, HasDerivAt (fun t => D t a b c e) (H a b c e) 0) :
    HasDerivAt (path p f d k (Palatini.density k) (fun t => Palatini.ricci (Γ t) (D t)))
      (bulk p f d (Palatini.ricci (Γ 0) (D 0)) k + Palatini.divFlux H/(2*p.κ)) 0 := by
  have E := metric_variation p f d k (Palatini.density k)
    (fun t => Palatini.ricci (Γ t) (D t)) (Palatini.deltaRicci H)
    (Palatini.density_zero k) (Palatini.density_deriv k) (Palatini.ricci_deriv Γ D H h0 hg hd)
  rw [show tr (Palatini.deltaRicci H) = Palatini.divFlux H from Palatini.trace_eq H,add_div] at E
  exact E

/-- The active density is the trace-reversed time component in an
    orthonormal frame. It includes every spatial principal stress. -/
def active := source p f d 0 0 + tr (source p f d)/2

theorem time_eq (R : Form) (sym : ∀ i j, R i j = R j i)
    (stationary : ∀ k : Form, (∀ i j, k i j = k j i) → bulk p f d R k = 0) :
    R 0 0 = p.κ * active p f d - p.Λ := by
  have h := (einstein_iff p f d R sym).mp stationary
  have t : tr R + 4*(p.Λ-tr R/2) - p.κ*tr (source p f d) = 0 := by
    have e : tr (MetricEquation.residual p f d R) = 0 := by simp [tr,h]
    simp only [tr,MetricEquation.residual,MaxwellVariation.diag,ite_true,sign,Fin.sum_univ_succ,I] at e ⊢
    norm_num at e ⊢
    linear_combination e
  have time := h 0 0
  simp only [MetricEquation.residual,MaxwellVariation.diag,ite_true,sign] at time
  unfold active
  linarith

theorem static_reading {J : StaticTides.Jet} (S : TidalReadout.Survey J)
    (a ω T : ℝ) (hw : ω*T ≠ 0) (R : Form) (sym : ∀ i j, R i j = R j i)
    (same : TidalReadout.trace J (StaticTides.tide J) = R 0 0)
    (stationary : ∀ k : Form, (∀ i j, k i j = k j i) → bulk p f d R k = 0) :
    TidalReadout.sampled S a ω T = p.κ * active p f d - p.Λ := by
  rw [TidalReadout.sampled,TidalReadout.tomography _ _ _ _ hw,same,
    time_eq p f d R sym stationary]

open Unmarked
def A (u : ℝ → ℝ) (ω T : ℝ) := Real.sqrt (-D2 u/(ω*T)^2)
def B (u : ℝ → ℝ) (ω T : ℝ) := A u ω T * D3 u / (3*D2 u)

/-- Exact inverse for an increasing exterior branch. Only the derivatives
    of the measured squared contrast and the calibrated product ωT enter. -/
theorem exterior (a ω T : ℝ) (φ : ℝ → ℝ) (hw : ω*T ≠ 0) {m : ℝ} {R : ℝ → ℝ}
    (hm : 0 < m) (hr : 2*m < R 0)
    (h : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt R (Exterior.N m (R z)) z) :
    let u := U a ω T φ (Exterior.lapse m R)
    Exterior.radius (A u ω T) (B u ω T) = R 0 ∧
    Exterior.length (A u ω T) (B u ω T) = m := by
  intro u
  let V := Exterior.velocity m R
  let W := fun z => Exterior.tide m (R z) * Exterior.lapse m R z
  have hn : Exterior.lapse m R 0 ≠ 0 := (Exterior.domain hm hr).2.2.ne'
  have localR := h.self_of_nhds.continuousAt.eventually (lt_mem_nhds hr)
  have dn : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt (Exterior.lapse m R) (V z) z :=
    (localR.and h).mono fun _ hz => Exterior.first hm hz.1 hz.2
  have dv : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt V (W z) z :=
    (localR.and h).mono fun _ hz => Exterior.second hm hz.1 hz.2
  have dw : DifferentiableAt ℝ W 0 :=
    ((((hasDerivAt_const (0:ℝ) (-2*m)).fun_div (h.self_of_nhds.fun_pow 3)
      (pow_ne_zero _ (Exterior.domain hm hr).1.ne')).fun_mul dn.self_of_nhds).differentiableAt)
  have eq : V 0 / Exterior.lapse m R 0 = Exterior.slope m (R 0) := by
    unfold V Exterior.velocity Exterior.slope Exterior.lapse
    rw [div_div]
  have pos := eq.symm ▸ (Exterior.signs hm hr).1
  have aeq : A u ω T = Exterior.slope m (R 0) :=
    (magnitude a ω T φ _ V hn hw dn dv.self_of_nhds).trans ((abs_of_pos pos).trans eq)
  have beq : B u ω T = Exterior.tide m (R 0) :=
    (increasing a ω T φ _ V W hn hw pos dn dv dw).trans (mul_div_cancel_right₀ _ hn)
  rw [aeq,beq]
  exact (Exterior.inverse hm hr).2

end Bridge
