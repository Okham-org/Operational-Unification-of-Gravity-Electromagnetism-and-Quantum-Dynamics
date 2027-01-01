import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# From a source response to an exterior clock law

The source has a length parameter μ. The response Δμ = k ΔE is separate
from the following spatial hypotheses. In a static radial description with
areal radius r > R ≥ 0 let f = N². Assume that **this** variable obeys a
source-free Euclidean radial flux law, that its flux at one radius matches
2μ, and that f tends to 1 at infinity. These are additional physical inputs,
not consequences of bookkeeping or of spherical symmetry alone. The flux
law is not an assertion that the spatial metric is Euclidean.

We derive the unique exterior profile on the open ray and its clock effects.
This determines neither the remaining metric components nor Einstein dynamics.
-/

noncomputable section
namespace RadialGravity
open Set Filter Topology

/-- Flux per unit solid angle in the chosen radius. -/
def flux (f : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 2 * deriv f r

structure Vacuum (R μ : ℝ) (f : ℝ → ℝ) : Prop where
  radius : 0 ≤ R
  regular : ∀ r, R < r → DifferentiableAt ℝ f r
  source_free : ∀ r, R < r → HasDerivAt (flux f) 0 r
  matching : ∃ a, R < a ∧ flux f a = 2 * μ
  infinity : Tendsto f atTop (𝓝 1)

variable {R μ r : ℝ} {f : ℝ → ℝ}

private theorem constant_on_ray {g : ℝ → ℝ}
    (dg : ∀ x, R < x → HasDerivAt g 0 x) {a b : ℝ} (ha : R < a) (hb : R < b) :
    g a = g b :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi R) isPreconnected_Ioi
    (fun x hx => (dg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (dg x hx).deriv) ha hb

theorem Vacuum.radial_deriv (v : Vacuum R μ f) (hr : R < r) :
    HasDerivAt f (2 * μ / r ^ 2) r := by
  obtain ⟨a, ha, matcha⟩ := v.matching
  have eq := (constant_on_ray v.source_free hr ha).trans matcha
  have rp := v.radius.trans_lt hr
  have d : deriv f r = 2 * μ / r ^ 2 := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact eq
  rw [← d]
  exact (v.regular r hr).hasDerivAt

private theorem pole_deriv (μ : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => 2 * μ / x) (-(2 * μ / r ^ 2)) r := by
  simpa [Pi.div_def, neg_div] using
    (hasDerivAt_const r (2 * μ)).div (hasDerivAt_id' r) hr.ne'

private theorem pole_limit (μ : ℝ) :
    Tendsto (fun x : ℝ => 2 * μ / x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- Uniqueness uses a genuine boundary limit. The differential equation
alone leaves an additive constant in the squared lapse. -/
theorem Vacuum.profile (v : Vacuum R μ f) (hr : R < r) :
    f r = 1 - 2 * μ / r := by
  let g (x : ℝ) := f x + 2 * μ / x
  have dg : ∀ x, R < x → HasDerivAt g 0 x := by
    intro x hx
    have h := (v.radial_deriv hx).add (pole_deriv μ (v.radius.trans_lt hx))
    rw [add_neg_cancel] at h
    exact h
  have hg : Tendsto g atTop (𝓝 1) := by
    simpa [g] using v.infinity.add (pole_limit μ)
  have he : g =ᶠ[atTop] fun _ => g r :=
    (eventually_gt_atTop R).mono fun _ hx => constant_on_ray dg hx hr
  have ht : 1 = g r := tendsto_nhds_unique_of_eventuallyEq hg tendsto_const_nhds he
  exact eq_sub_iff_add_eq.mpr ht.symm

/-- Existence. The profile solves precisely the supplied radial constraints. -/
theorem profile_vacuum (hR : 0 ≤ R) (μ : ℝ) :
    Vacuum R μ (fun x => 1 - 2 * μ / x) := by
  have hf : ∀ x, R < x → flux (fun x => 1 - 2 * μ / x) x = 2 * μ := by
    intro x hx
    have xp := hR.trans_lt hx
    unfold flux
    rw [((pole_deriv μ xp).const_sub 1).deriv, neg_neg]
    field_simp
  refine ⟨hR, fun x hx => ((pole_deriv μ (hR.trans_lt hx)).const_sub 1).differentiableAt,
    ?_, ?_, ?_⟩
  · intro x hx
    exact (hasDerivAt_const x (2 * μ)).congr_of_eventuallyEq
      ((lt_mem_nhds hx).mono fun y hy => hf y hy)
  · exact ⟨R + 1, by linarith, hf _ (by linarith)⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (pole_limit μ)

/-- For two matched exterior states at the same radius, the additive source
response predicts a change in the *squared* clock rate, regardless of the
unknown initial source parameter. -/
theorem response {R₁ R₂ μ₁ μ₂ k ΔE : ℝ} {f₁ f₂ : ℝ → ℝ}
    (v₁ : Vacuum R₁ μ₁ f₁) (v₂ : Vacuum R₂ μ₂ f₂)
    (h₁ : R₁ < r) (h₂ : R₂ < r) (transfer : μ₂ - μ₁ = k * ΔE) :
    f₂ r - f₁ r = -(2 * k * ΔE / r) := by
  rw [v₁.profile h₁, v₂.profile h₂, mul_assoc 2 k ΔE, ← transfer]
  ring

/-- Positive lapse branch, used only where static clock rates are real. -/
def lapse (f : ℝ → ℝ) (r : ℝ) := Real.sqrt (f r)

theorem Vacuum.clock_ratio (v : Vacuum R μ f) {a b : ℝ} (ha : R < a) (hb : R < b)
    (pa : 0 < f a) (pb : 0 < f b) :
    (lapse f b / lapse f a) ^ 2 = (1 - 2 * μ / b) / (1 - 2 * μ / a) := by
  unfold lapse
  rw [div_pow, Real.sq_sqrt pa.le, Real.sq_sqrt pb.le, v.profile ha, v.profile hb]

/-- At fixed positive compactness domain the local logarithmic clock gradient
is exact. Multiplication by dr/dh is a further input about spatial geometry. -/
theorem Vacuum.log_gradient (v : Vacuum R μ f) (hr : R < r) (p : 0 < f r) :
    HasDerivAt (fun x => Real.log (lapse f x)) (μ / (r ^ 2 * f r)) r := by
  have n := Real.sqrt_pos.mpr p
  have d := ((v.radial_deriv hr).sqrt p.ne').log n.ne'
  have e : 2 * μ / r ^ 2 / (2 * Real.sqrt (f r)) / Real.sqrt (f r) =
      μ / (r ^ 2 * f r) := by
    have rp := v.radius.trans_lt hr
    field_simp
    rw [Real.sq_sqrt p.le]
  rw [e] at d
  exact d

/-- If proper height h satisfies dr/dh = N, the signed inward relative
acceleration defined as −c² d(log N)/dh follows. This adds the Schwarzschild
radial proper-distance relation. It is not inferred from the lapse. -/
theorem Vacuum.acceleration (v : Vacuum R μ f) (hr : R < r) (p : 0 < f r)
    (c : ℝ) {rad : ℝ → ℝ} {h : ℝ} (at_r : rad h = r)
    (metric : HasDerivAt rad (lapse f r) h) :
    -c ^ 2 * deriv (fun u => Real.log (lapse f (rad u))) h =
      -(c ^ 2 * μ / (r ^ 2 * lapse f r)) := by
  subst r
  have d := ((v.log_gradient hr p).comp h metric).deriv
  rw [show (fun u => Real.log (lapse f (rad u))) =
      (fun x => Real.log (lapse f x)) ∘ rad from rfl, d]
  have rp := v.radius.trans_lt hr
  have n := Real.sqrt_pos.mpr p
  unfold lapse
  field_simp
  rw [Real.sq_sqrt p.le]

/-- A family with the same energy input μ and unit boundary value, linear
in μ after subtracting the empty background. It retains the leading far-field
coefficient but violates the radial vacuum equation for positive shift. -/
def shifted (a μ r : ℝ) := 1 - 2 * μ / (r + a)

theorem shifted_response (a μ k ΔE r : ℝ) :
    shifted a (μ + k * ΔE) r - shifted a μ r = -(2 * k * ΔE / (r + a)) := by
  unfold shifted
  ring

theorem shifted_limit (a μ : ℝ) : Tendsto (shifted a μ) atTop (𝓝 1) := by
  have ht := (pole_limit μ).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_zero] at lim
  exact lim

theorem shifted_far (a μ : ℝ) :
    Tendsto (fun r => r * (1 - shifted a μ r)) atTop (𝓝 (2 * μ)) := by
  have ht := (pole_limit (μ * a)).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have hl := (tendsto_const_nhds (x := 2 * μ)).sub ht
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (-a)] with x hx
  have p : 0 < x + a := by linarith
  simp only [Function.comp_apply, id_eq, shifted]
  field_simp
  ring

/-- Even on the positive-clock exterior, the shifted squared lapse is
strictly different at every finite radius. -/
theorem shifted_strict {a : ℝ} (pa : 0 < a) (pm : 0 < μ) (hr : 2 * μ < r) :
    0 < 1 - 2 * μ / r ∧ 1 - 2 * μ / r < shifted a μ r ∧ shifted a μ r < 1 := by
  have rp : 0 < r := by linarith
  have h : r < r + a := lt_add_of_pos_right _ pa
  have mp : 0 < 2 * μ := by positivity
  unfold shifted
  exact ⟨sub_pos.mpr ((div_lt_one rp).mpr hr),
    sub_lt_sub_left (div_lt_div_of_pos_left mp rp h) _,
    sub_lt_self _ (div_pos mp (rp.trans h))⟩

theorem shifted_not_vacuum {a : ℝ} (pa : 0 < a) (pm : 0 < μ) :
    ¬ Vacuum R μ (shifted a μ) := by
  intro v
  obtain ⟨x, hx⟩ := exists_gt (max R (2 * μ))
  obtain ⟨hR, hm⟩ := max_lt_iff.mp hx
  exact (shifted_strict pa pm hm).2.1.ne (v.profile hR).symm

end RadialGravity
