import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/- Static spherical annulus, G=c=1, Λ=0. Areal radius r, lapse proportional
to √r, spatial line element dr²/f + r² dΩ². As in §§16.24, 16.27 of the
OKHAM manuscript, the Einstein component formulas are physical inputs.
This is the Tolman V family with n = -1/2 in the convention of Table I of
Boonserm, Visser and Weinfurtner, arXiv:gr-qc/0503007. -/
noncomputable section
namespace MetricTest

def mode (r : ℝ) : ℝ := r ^ (7/3 : ℝ)
def f (k r : ℝ) : ℝ := 4/7 + k * mode r

/-- All members have the same redshift at fixed areal radii, independent
of a free positive coordinate-time normalization C. -/
theorem redshift {C r s : ℝ} (hc : 0 < C) (hr : 0 < r) :
    (C * Real.sqrt s) / (C * Real.sqrt r) = Real.sqrt s / Real.sqrt r := by
  field_simp

theorem mode_pos {r : ℝ} (hr : 0 < r) : 0 < mode r :=
  Real.rpow_pos_of_pos hr _

theorem mode_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt mode (7 * mode r / (3*r)) r := by
  refine (Real.hasDerivAt_rpow_const (p := (7/3 : ℝ)) (Or.inl hr.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne', mode]
  ring

open Filter
open scoped Topology

def clock (C r : ℝ) := C * Real.sqrt r

/-- Differentiate the common clock profile as in RadiationSolution, §16.27. -/
theorem clock_jet {C r : ℝ} (hc : 0 < C) (hr : 0 < r) :
    r * deriv (clock C) r / clock C r = 1/2 ∧
    r^2 * deriv (deriv (clock C)) r / clock C r = -1/4 := by
  have first : ∀ x : ℝ, 0 < x → HasDerivAt (clock C) (C/(2*Real.sqrt x)) x := by
    intro x hx
    simpa [clock,div_eq_mul_inv] using! ((hasDerivAt_id' x).sqrt hx.ne').const_mul C
  have second : HasDerivAt (deriv (clock C)) (-C/(4*(Real.sqrt r)^3)) r := by
    have e : deriv (clock C) =ᶠ[𝓝 r] fun z => C / (2 * Real.sqrt z) :=
      (lt_mem_nhds hr).mono (fun _ hz => (first _ hz).deriv)
    have h := (hasDerivAt_const r C).fun_div
      (((hasDerivAt_id' r).sqrt hr.ne').const_mul 2) (by positivity)
    apply HasDerivAt.congr_of_eventuallyEq _ e
    apply h.congr_deriv
    field_simp
    ring
  rw [(first _ hr).deriv,second.deriv,clock]
  constructor
  · field_simp
    rw [Real.sq_sqrt hr.le]
  · field_simp
    ring_nf
    nlinarith [congrArg (fun y : ℝ => y^2) (Real.sq_sqrt hr.le)]

/-- Components multiplied by r². The inputs are f and d = r f'(r).
The static redshift fixes r N'/N=1/2 and r² N''/N=-1/4. -/
def density (b d : ℝ) := 1 - b - d
def radial (b : ℝ) := 2*b*(1/2) - 1 + b
def transverse (b d : ℝ) := b*(-1/4+1/2) + d/2*(1/2+1)

/-- The angular equation and hydrostatic balance both reduce to this ODE.
The scaled balance is r (8πr²p)' - 2 (8πr²p) + (8πr²ρ + 8πr²p)/2 = 0. -/
theorem reduction (b d : ℝ) :
    (radial b = transverse b d ↔ 3*d = 7*b - 4) ∧
    (2*d - 2*radial b + (density b d + radial b)/2 = 0 ↔ 3*d = 7*b - 4) := by
  unfold radial transverse density
  constructor <;> constructor <;> intro h <;> linarith

theorem family (k : ℝ) {r : ℝ} (hr : 0 < r) :
    let q := k * mode r
    let d := r * deriv (f k) r
    radial (f k r) = transverse (f k r) d ∧
    density (f k r) d = 3/7 - 10*q/3 ∧ radial (f k r) = 1/7 + 2*q := by
  have hd : HasDerivAt (f k) (k * (7 * mode r / (3*r))) r :=
    ((mode_deriv hr).const_mul k).const_add (4/7 : ℝ)
  dsimp only
  rw [hd.deriv]
  unfold radial transverse density f
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · ring

/-- Completeness on any connected open positive radial interval. -/
theorem classify {s : Set ℝ} (ho : IsOpen s) (hc : IsPreconnected s)
    (hp : ∀ r ∈ s, 0 < r) {g : ℝ → ℝ} (hd : ∀ r ∈ s, DifferentiableAt ℝ g r)
    (hi : ∀ r ∈ s, radial (g r) = transverse (g r) (r * deriv g r)) :
    ∃ k, ∀ r ∈ s, g r = f k r := by
  let h := fun r => (g r - 4/7) / mode r
  have hz : ∀ r ∈ s, HasDerivAt h 0 r := by
    intro r hr
    have hrp := hp r hr
    have hm := mode_pos hrp
    have eq := (reduction _ _).1.mp (hi r hr)
    refine (((hd r hr).hasDerivAt.sub_const (4/7 : ℝ)).div
      (mode_deriv hrp) hm.ne').congr_deriv ?_
    field_simp
    linear_combination eq
  obtain ⟨k, hk⟩ := ho.exists_is_const_of_deriv_eq_zero (f := h) hc
    (fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
    (fun _ hr => (hz _ hr).deriv)
  refine ⟨k, fun r hr => ?_⟩
  have e := (div_eq_iff (mode_pos (hp r hr)).ne').mp (hk r hr)
  unfold f
  linarith

/-- A single local radiation equation of state selects the radiation branch. -/
theorem radiation_iff (k : ℝ) {r : ℝ} (hr : 0 < r) :
    density (f k r) (r * deriv (f k) r) = 3 * radial (f k r) ↔ k = 0 := by
  obtain ⟨_,hd,hp⟩ := family k hr
  rw [hd,hp]
  constructor
  · intro e
    exact (mul_eq_zero.mp (show k * mode r = 0 by linarith)).resolve_right
      (mode_pos hr).ne'
  · intro e
    rw [e]
    ring

/-- The measured squared slope of *half* the proper round-trip light time,
with respect to areal radius at the emitter. The null-ray law gives
(dt/dr)² = 1/(N² f), so the clock conversion cancels N². -/
def radar (k r : ℝ) := 1 / f k r

theorem radar_input {N b t : ℝ} (_hN : 0 < N) (_hb : 0 < b)
    (null : N^2 * t^2 = 1 / b) : (N*t)^2 = 1 / b := by
  rw [mul_pow, null]

theorem radar_selects {r k l : ℝ} (hr : 0 < r)
    (e : radar k r = radar l r) : k = l := by
  simp only [radar, one_div, inv_inj, f, add_right_inj] at e
  exact mul_right_cancel₀ (mode_pos hr).ne' e

/-- The non-radiative member has q(4) = -1/28. -/
def sample : ℝ := -(1/28) / mode 4

theorem admissible {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 4)
    {k : ℝ} (hk : k = 0 ∨ k = sample) :
    0 < f k r ∧ f k r < 1 ∧ 0 < radial (f k r) ∧
        radial (f k r) < density (f k r) (r * deriv (f k) r) := by
  have hm := mode_pos hr
  have hm4 : 0 < mode 4 := mode_pos (by norm_num)
  have he : mode r ≤ mode 4 := Real.rpow_le_rpow hr.le hr4 (by norm_num)
  have bound : -(1/28) ≤ k * mode r ∧ k * mode r ≤ 0 := by
    rcases hk with h | h
    · rw [h]; norm_num
    · rw [h,sample,div_mul_eq_mul_div]
      constructor
      · rw [le_div_iff₀ hm4]
        linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hm4.le
  obtain ⟨_,hd,hp⟩ := family k hr
  rw [hp,hd,f]
  constructor
  · linarith [bound.1]
  constructor
  · linarith [bound.2]
  constructor
  · linarith [bound.1]
  · linarith [bound.2]

theorem test_at_four :
    radar 0 4 = 7/4 ∧ radar sample 4 = 28/15 ∧ f 0 4 ≠ f sample 4 := by
  have hm4 : 0 < mode 4 := mode_pos (by norm_num)
  unfold radar f sample
  rw [div_mul_cancel₀ _ hm4.ne']
  norm_num

/-- It suffices to find the same p/ρ at two distinct radii. Use
cross-products so there is no division by a possible zero density. -/
theorem two_ratios {r s k : ℝ} (hr : 0 < r) (hs : r < s)
    (e : radial (f k r) * density (f k s) (s * deriv (f k) s) =
         radial (f k s) * density (f k r) (r * deriv (f k) r)) : k = 0 := by
  obtain ⟨_,hd,hp⟩ := family k hr
  obtain ⟨_,hd',hp'⟩ := family k (hr.trans hs)
  rw [hp,hp',hd,hd'] at e
  have lt : mode r < mode s := Real.rpow_lt_rpow hr.le hs (by norm_num)
  have he : k * (mode r - mode s) = 0 := by
    linarith
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr lt.ne)

#print axioms clock_jet
#print axioms two_ratios
#print axioms redshift
#print axioms reduction
#print axioms family
#print axioms classify
#print axioms radiation_iff
#print axioms radar_input
#print axioms radar_selects
#print axioms admissible
#print axioms test_at_four
end MetricTest
