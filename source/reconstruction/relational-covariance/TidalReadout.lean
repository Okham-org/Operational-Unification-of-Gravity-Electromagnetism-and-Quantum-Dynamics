import StaticTides
import ClockReadout
import ClockError

/-!
Link static tidal curvature to clock interferometry. T is the base proper
duration. The directions are initial velocities of spatial geodesics.
Only for unit initial velocities is the path parameter proper length.
-/
noncomputable section
namespace TidalReadout
open ClockReadout StaticTides Filter Set
open scoped Topology

theorem amplitude (a ω φ t : ℝ) : signal a ω φ t 1 = ClockError.F a ω φ t := by
  simp [signal,phase,ClockError.F]

theorem approximation (a ω φ T h : ℝ) (hh : 0 ≤ h) (N V B : ℝ → ℝ)
    (hn : 0 < N 0) (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (V x) x)
    (hc : ContinuousOn V (Icc 0 h)) (h₂ : ∀ x ∈ Ioo 0 h, HasDerivAt V (B x) x)
    (M : ℝ) (bound : ∀ x ∈ Ioo 0 h, |B x| ≤ M) :
    ‖signal a ω φ (delay T N h) 1 - signal a ω φ (T*(V 0/N 0)*h) 1‖ ≤
      ClockError.factor a ω * |T / N 0| * M * h^2/2 := by
  rw [amplitude,amplitude,show delay T N h = T/N 0 * (N h-N 0) by
        unfold delay; field_simp,
      show T*(V 0/N 0)*h = T/N 0 * V 0 * h by ring]
  exact ClockError.lapse_bound _ _ _ _ hh h₁ hc h₂ bound

/-- Exact error in the delay when N''(x) = N(x) K(x) along the path. -/
theorem remainder (T h : ℝ) (hh : 0 ≤ h) (N V K : ℝ → ℝ)
    (hn : 0 < N 0) (h₁ : ∀ x ∈ Icc 0 h, HasDerivAt N (V x) x)
    (hc : ContinuousOn V (Icc 0 h)) (h₂ : ∀ x ∈ Ioo 0 h, HasDerivAt V (N x*K x) x)
    (hi : IntervalIntegrable (fun x => (h-x)*(N x*K x)) MeasureTheory.volume 0 h) :
    delay T N h - T*(V 0/N 0)*h =
      T/N 0 * ∫ x in (0:ℝ)..h, (h-x)*(N x*K x) := by
  rw [← ClockError.integral_remainder (dd := fun x => N x*K x) hh h₁ hc h₂ hi]
  unfold delay
  field_simp

structure Survey (J : Jet) where
  N : Vec → ℝ → ℝ
  φ : Vec → ℝ → ℝ
  base : ∀ v, N v 0 = J.N
  smooth : ∀ v, ∀ᶠ x in 𝓝 (0:ℝ), DifferentiableAt ℝ (N v) x
  path : ∀ v, HasDerivAt (deriv (N v)) (geodesicSecond J v) 0

variable {J : Jet} (S : Survey J) (a ω T : ℝ)

def observation (v : Vec) :=
  deriv (deriv (response a ω T (S.φ v) (S.N v) Complex.I)) 0 / (ω*T)

theorem direction (v : Vec) (hw : ω*T ≠ 0) :
    observation S a ω T v = along (tide J) v := by
  have hn := (S.base v).trans_ne J.pos.ne'
  have H := second a ω T (S.φ v) (S.N v) (deriv (S.N v)) hn
    ((S.smooth v).mono fun _ d => d.hasDerivAt) (S.path v)
  rw [observation,H.deriv,mul_div_cancel_left₀ _ hw,S.base,geodesic]

def reconstruct (i j : StaticTides.I) :=
  (observation S a ω T (axis i + axis j) - observation S a ω T (axis i) -
    observation S a ω T (axis j))/2

theorem tomography (hw : ω*T ≠ 0) : reconstruct S a ω T = tide J := by
  funext i j
  simp only [reconstruct,direction S a ω T _ hw,← polarization]

theorem unique (hw : ω*T ≠ 0) (U : Tensor) (sym : ∀ i j, U i j = U j i)
    (test : ∀ v, along J.γ v = 1 → observation S a ω T v = along U v) :
    tide J = U := by
  apply unit_ext (J := J) (tide_symm J) sym
  exact fun v hv => (direction S a ω T v hw).symm.trans (test v hv)

/-- The time-time Ricci component in a unit time frame. -/
def trace (J : Jet) (H : Tensor) := ∑ i, ∑ j, J.inv i j * H i j

def sampled := trace J (reconstruct S a ω T)

/-- Time and spatial traces of G + Λg = κT. The remaining Einstein
    equations are not implied by these two projections. -/
structure EinsteinTrace (J : Jet) (Rspace ρ P κ Λ : ℝ) : Prop where
  time : trace J (tide J) + (-trace J (tide J) + Rspace)/2 - Λ = κ*ρ
  space : Rspace - 3*(-trace J (tide J) + Rspace)/2 + 3*Λ = κ*P

theorem active (hw : ω*T ≠ 0) {Rspace ρ P κ Λ : ℝ} (h : EinsteinTrace J Rspace ρ P κ Λ) :
    sampled S a ω T = κ*((ρ+P)/2) - Λ := by
  rw [sampled,tomography _ _ _ _ hw]
  linarith only [h.time,h.space]

/-- Joint inference requires independently calibrated active densities. -/
theorem calibrate {D D' U U' κ Λ : ℝ} (x : D = κ*U - Λ) (y : D' = κ*U' - Λ)
    (ne : U ≠ U') : κ = (D-D')/(U-U') ∧ Λ = (D-D')/(U-U')*U-D := by
  have c : κ = (D-D')/(U-U') := (eq_div_iff (sub_ne_zero.mpr ne)).mpr (by rw [x,y];ring)
  exact ⟨c,by rw [← c,x]; ring⟩

theorem vacuum_shift (κ Λ U s : ℝ) : κ*(U-s) - (Λ-κ*s) = κ*U-Λ := by ring

theorem scale_freedom (κ Λ U s : ℝ) (hs : s ≠ 0) :
    κ/s*(s*U)-Λ = κ*U-Λ := by field_simp

end TidalReadout
