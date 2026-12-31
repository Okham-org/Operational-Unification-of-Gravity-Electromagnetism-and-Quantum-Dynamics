import Hydrostatic

/-! Exact singular radiation profile, G=c=1, no cosmological constant.
All physical statements are restricted to positive areal radius. This
solution has unbounded central density and unbounded mass as r increases.
It supplies neither a regular center nor a surface of a finite star. -/
noncomputable section
namespace RadiationSolution
open Real Hydrostatic Filter
open scoped Topology

def scale (d r : ℝ) := d/r^2
def amplitude : ℝ := 3/(56*π)
def density := scale amplitude
def pressure (r : ℝ) := density r/3
def mass (r : ℝ) := 3*r/14
def clock (C r : ℝ) := C * Real.sqrt r

variable {C x y r d : ℝ}

theorem scale_deriv (d : ℝ) (hr : 0 < r) :
    HasDerivAt (scale d) (-2*d/r^3) r := by
  have t := (hasDerivAt_const r d).fun_div ((hasDerivAt_id' r).fun_pow 2)
    (pow_ne_zero _ hr.ne')
  apply t.congr_deriv
  norm_num
  field_simp

theorem scale_slope (hd : 0 < d) (hr : 0 < r) :
    Hydrostatic.A (scale d) r = 1/(2*r) := by
  rw [Hydrostatic.A,(scale_deriv d hr).deriv,scale]
  field_simp
  norm_num

theorem scale_mass (hd : 0 < d) (hr : 0 < r) :
    inferred (scale d) r = (1/4 - 2*π*d/3)*r := by
  rw [inferred,scale_slope hd hr,scale]
  rw [show 1 + 2*r*(1/(2*r)) = 2 by field_simp; ring]
  field_simp
  ring

/-- Only the density shape is supplied. The chosen gravitational and fluid
equations fix the amplitude and mass function locally, with no m=k*r input. -/
theorem forced {m N : ℝ → ℝ} (hd : 0 < d)
    (s : ∀ᶠ z in 𝓝 r, Sphere m N (scale d) (fun u => scale d u / 3) z) :
    d = 3/(56*π) ∧ m r = 3*r/14 ∧ deriv N r / N r = 1/(2*r) := by
  have point := s.self_of_nhds
  have hr := point.positive
  have pos : 0 < scale d r := div_pos hd (by positivity)
  have ds := (scale_deriv d hr).differentiableAt
  have invMass := consistency s
    (s.mono fun z hz => (scale_deriv d hz.positive).differentiableAt) pos
  have test : HasDerivAt (inferred (scale d)) (1/4 - 2*π*d/3) r := by
    have d1 := ((hasDerivAt_id' r).const_mul (1/4 - 2*π*d/3))
    apply HasDerivAt.congr_of_eventuallyEq _ (s.mono (fun z hz => scale_mass hd hz.positive))
    simpa using d1
  have e := invMass.unique test
  rw [scale,← mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')] at e
  have hd' : d = 3/(56*π) := by
    rw [eq_div_iff (by positivity)]
    linarith
  refine ⟨hd',?_,?_⟩
  · rw [recover point ds pos,scale_mass hd hr,hd']
    field_simp
    ring
  · rw [slope_eq (radiating point ds) pos, scale_slope hd hr]

theorem clock_deriv (C : ℝ) (hr : 0 < r) :
    HasDerivAt (clock C) (C/(2*√r)) r := by
  simpa [clock,div_eq_mul_inv] using! ((hasDerivAt_id' r).sqrt hr.ne').const_mul C

theorem speed (hc : 0 < C) (hr : 0 < r) :
    deriv (clock C) r / clock C r = 1/(2*r) := by
  rw [(clock_deriv C hr).deriv,clock]
  field_simp
  rw [Real.sq_sqrt hr.le]

theorem mass_deriv (r : ℝ) : HasDerivAt mass (3/14) r := by
  simpa [mass] using! (((hasDerivAt_id' r).const_mul 3).div_const 14)

theorem radial_metric (hr : 0 < r) : f mass r = 4/7 := by
  unfold f mass
  field_simp
  ring

theorem radial_deriv (hr : 0 < r) : HasDerivAt (f mass) 0 r :=
  (hasDerivAt_const r (4/7:ℝ)).congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono (fun _ hz => radial_metric hz))

theorem density_pos (hr : 0 < r) : 0 < density r := by
  unfold density scale amplitude
  positivity

theorem solution (hc : 0 < C) (hr : 0 < r) :
    Sphere mass (clock C) density pressure r := by
  have dp := (scale_deriv amplitude hr).div_const 3
  have pp : 0 < π := Real.pi_pos
  refine ⟨hr,by unfold mass; linarith, by unfold clock; positivity,
    (mass_deriv r).differentiableAt,(clock_deriv C hr).differentiableAt,
    dp.differentiableAt,?_,?_,?_⟩
  · rw [radial_metric hr,(radial_deriv hr).deriv]
    unfold density scale amplitude
    field_simp
    ring
  · rw [radial_metric hr,speed hc hr]
    unfold pressure density scale amplitude
    field_simp
    ring
  · change deriv (fun z => scale amplitude z / 3) r = _
    rw [dp.deriv,speed hc hr]
    unfold pressure density scale amplitude
    field_simp
    ring

theorem fourth (C : ℝ) (hr : 0 < r) :
    density r * clock C r ^ 4 = amplitude * C^4 := by
  unfold density scale clock
  rw [mul_pow, show √r^4 = ((√r)^2)^2 by ring,Real.sq_sqrt hr.le]
  field_simp

theorem ratio (hc : 0 < C) (hx : 0 < x) (hy : 0 < y) :
    clock C y / clock C x = √(y/x) ∧
    clock C y / clock C x = RadiativeBalance.ratio (density x) (density y) := by
  constructor
  · rw [clock,clock,mul_div_mul_left _ _ hc.ne',Real.sqrt_div hy.le]
  · have eq (z : ℝ) (hz : z ∈ Set.Icc (min x y) (max x y)) :
        equilibrium (clock C) density z := by
      have h := (lt_min hx hy).trans_le hz.1
      exact radiating (solution hc h) (scale_deriv amplitude h).differentiableAt
    exact predict eq x y ⟨min_le_left _ _,le_max_left _ _⟩
      ⟨min_le_right _ _,le_max_right _ _⟩ (density_pos hy)

theorem clock_second (C : ℝ) (hr : 0 < r) :
    HasDerivAt (deriv (clock C)) (-C/(4*(√r)^3)) r := by
  have ds := ((hasDerivAt_id' r).sqrt hr.ne').const_mul 2
  have t := (hasDerivAt_const r C).fun_div ds (by positivity)
  have e : deriv (clock C) =ᶠ[𝓝 r] fun z => C / (2 * √z) :=
    (lt_mem_nhds hr).mono (fun _ hz => (clock_deriv C hz).deriv)
  apply HasDerivAt.congr_of_eventuallyEq _ e
  apply t.congr_deriv
  field_simp
  ring

/-- Independent substitution into the supplied angular equation
G^θ_θ = G^φ_φ = 8πp for the same static metric with inverse radial
coefficient f. The coordinate reduction of Einstein's tensor is an input. -/
theorem angular (hc : 0 < C) (hr : 0 < r) :
    f mass r * (deriv (deriv (clock C)) r / clock C r +
      (deriv (clock C) r / clock C r) / r) +
    deriv (f mass) r / 2 * (deriv (clock C) r / clock C r + 1/r) =
    8*π*pressure r := by
  have dd : deriv (deriv (clock C)) r / clock C r = -1/(4*r^2) := by
    rw [(clock_second C hr).deriv,clock]
    field_simp
    rw [show (√r)^4 = ((√r)^2)^2 by ring,Real.sq_sqrt hr.le]
  rw [dd,speed hc hr,radial_metric hr,(radial_deriv hr).deriv]
  unfold pressure density scale amplitude
  field_simp
  ring

/-- The equilibrium rate is determined up to a common scale over any
positive interval if the power law holds on it. -/
theorem forced_clock {N m : ℝ → ℝ} (hd : 0 < d) (hx : 0 < x) (hxy : x ≤ y)
    (s : ∀ z ∈ Set.Icc x y, Sphere m N (scale d) (fun u => scale d u / 3) z) :
    N y / N x = √(y/x) := by
  have hy := hx.trans_le hxy
  have eq (z : ℝ) (hz : z ∈ Set.Icc x y) : equilibrium N (scale d) z :=
    radiating (s z hz) (scale_deriv d (hx.trans_le hz.1)).differentiableAt
  have h : 0 < scale d y := div_pos hd (by positivity)
  rw [predict eq x y ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ h,RadiativeBalance.ratio]
  rw [show scale d x / scale d y = (y/x)^2 by unfold scale; field_simp,
      Real.sqrt_sq (div_pos hy hx).le]

end RadiationSolution
