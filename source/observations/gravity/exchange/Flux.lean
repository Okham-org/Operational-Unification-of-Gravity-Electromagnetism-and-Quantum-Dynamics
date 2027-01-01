import Shell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic

/-!
# When a conserved radial exchange yields the shell mean

Work on a static exterior ray in a chosen radius. The scalar U, the gradient
in this coordinate and the area r² per solid angle are modelling inputs.
We ask which local transfer laws produce the integral in Shell.Exterior.
An oriented current need not be a transport of physical energy in vacuum.
-/
noncomputable section
namespace Flux
open Set Filter Topology

/-- Additivity for signed inputs, with continuity to exclude discontinuous
solutions of Cauchy's equation. -/
def Regular (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ x y, f (x + y) = f x + f y

theorem Regular.scale {f : ℝ → ℝ} (h : Regular f) (x : ℝ) : f x = x * f 1 := by
  let L : ℝ →+ ℝ := {
    toFun := f
    map_zero' := by simpa using (h.2 0 0).symm
    map_add' := h.2 }
  simpa [L, smul_eq_mul] using map_real_smul L h.1 x (1 : ℝ)

/-- The first argument is oriented patch area, the second is the radial
gradient. Superposing gradients is an additional physical hypothesis. -/
structure Local (T : ℝ → ℝ → ℝ) : Prop where
  patch : ∀ g, Regular (fun a => T a g)
  load : ∀ a, Regular (T a)
  positive : 0 < T 1 1

theorem Local.factor {T : ℝ → ℝ → ℝ} (h : Local T) (a g : ℝ) :
    T a g = T 1 1 * a * g := by
  calc T a g
      _ = a * T 1 g := (h.patch g).scale a
      _ = T 1 1 * a * g := by rw [(h.load 1).scale g]; ring

/-- A steady state leaves the same signed transfer J through each unit
solid angle in the absence of intermediate sources. -/
structure Steady (R J : ℝ) (U : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) : Prop where
  radius : 0 ≤ R
  regular : ∀ r, R < r → DifferentiableAt ℝ U r
  localLaw : ∀ r, R < r → Local (T r)
  exchange : ∀ r, R < r → T r (r ^ 2) (deriv U r) = J

variable {R J : ℝ} {U : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ}

theorem Steady.balance (h : Steady R J U T) {r : ℝ} (hr : R < r) :
    T r 1 1 * r ^ 2 * deriv U r = J := by
  rw [← (h.localLaw r hr).factor, h.exchange r hr]

theorem pole (B r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => B / x) (-(B / r ^ 2)) r := by
  simpa [Pi.div_def, neg_div] using
    (hasDerivAt_const r B).div (hasDerivAt_id' r) hr.ne'

/-- The reciprocal profile follows on the whole open ray. The baseline
remains free until one more boundary datum is supplied. -/
theorem Steady.profile (h : Steady R J U T) (c : ℝ)
    (hc : ∀ r, R < r → T r 1 1 = c) :
    ∃ A : ℝ, ∀ r, R < r → U r = A - J / c / r := by
  let g (x : ℝ) := U x + J / c / x
  have dg : ∀ r, R < r → HasDerivAt g 0 r := by
    intro r hr
    have rp := h.radius.trans_lt hr
    have cp : 0 < c := (hc r hr) ▸ (h.localLaw r hr).positive
    have d : deriv U r = J / c / r ^ 2 := by
      have e := h.balance hr
      rw [hc r hr] at e
      rw [eq_div_iff (by positivity), eq_div_iff cp.ne']
      rw [← e]
      ring
    have hp := ((h.regular r hr).hasDerivAt).add (pole (J / c) r rp)
    simpa [g, d, Pi.add_def] using hp
  refine ⟨g (R + 1), fun r hr => ?_⟩
  rw [eq_sub_iff_add_eq]
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi R) isPreconnected_Ioi
    (fun x hx => (dg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (dg x hx).deriv) hr (show R < R + 1 by linarith)

/-- In this class, and with a nonzero current, the spherical mean property
tests precisely the spatial uniformity of the unit response. -/
theorem Steady.shell_iff (h : Steady R J U T) (hJ : J ≠ 0) :
    Shell.Exterior R U ↔ ∃ c : ℝ, ∀ r, R < r → T r 1 1 = c := by
  rw [Shell.classification h.radius]
  constructor
  · rintro ⟨A,B,hp⟩
    have e : ∀ r, R < r → T r 1 1 * (-B) = J := by
      intro r hr
      have rp := h.radius.trans_lt hr
      have ev : (fun x => A + B / x) =ᶠ[𝓝 r] U :=
        (eventually_gt_nhds hr).mono (fun x hx => (hp x hx).symm)
      have hd := ((pole B r rp).const_add A).congr_of_eventuallyEq ev.symm
      have bal := h.balance hr
      rw [hd.deriv] at bal
      rw [← bal]
      field_simp
    have hn : -B ≠ 0 := by
      intro z
      have q := e (R + 1) (by linarith)
      rw [z,mul_zero] at q
      exact hJ q.symm
    exact ⟨J / (-B), fun r hr => (eq_div_iff hn).2 (e r hr)⟩
  · rintro ⟨c,hc⟩
    obtain ⟨A,hA⟩ := h.profile c hc
    exact ⟨A,-(J/c), fun r hr => by rw [hA r hr, neg_div, sub_eq_add_neg]⟩


/-- The nonzero-current restriction matters. With zero current, positivity
forces a constant U for arbitrary radial variation of the unit response. -/
theorem Steady.zero (h : Steady R 0 U T) :
    (∃ A : ℝ, ∀ r, R < r → U r = A) ∧ Shell.Exterior R U := by
  have d : ∀ r, R < r → deriv U r = 0 := by
    intro r hr
    have cp := (h.localLaw r hr).positive
    have rp := h.radius.trans_lt hr
    exact (mul_eq_zero.mp (h.balance hr)).resolve_left (by positivity)
  have e : ∀ r, R < r → U r = U (R + 1) := by
    intro r hr
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi R) isPreconnected_Ioi
      (fun x hx => (h.regular x hx).differentiableWithinAt)
      d hr (show R < R + 1 by linarith)
  exact ⟨⟨_,e⟩,(Shell.classification h.radius).mpr ⟨_,0,fun r hr => by simpa using e r hr⟩⟩

/-- At fixed radius a linear patch law satisfies both composition axioms. -/
theorem linear {c : ℝ} (hc : 0 < c) : Local (fun a g => c * a * g) := by
  exact ⟨fun _ => ⟨by fun_prop, fun _ _ => by ring⟩,
         fun _ => ⟨by fun_prop, fun _ _ => by ring⟩, by simpa using hc⟩

def variableLaw (r a g : ℝ) : ℝ := r * a * g

def test (r : ℝ) : ℝ := 1 - 1 / r ^ 2

theorem test_deriv {r : ℝ} (hr : 1 < r) : HasDerivAt test (2 / r ^ 3) r := by
  have rp : 0 < r := by linarith
  have d := ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero 2 rp.ne')).const_sub 1
  convert d using 1
  · rfl
  · dsimp
    field_simp
    ring

/-- A positive bounded exterior normalized at infinity. The current is
conserved, including local superposition in both arguments, yet the
previous study's observable contrast at 2, 4 and 6 is nonzero. -/
theorem discriminant :
    Steady 1 2 test variableLaw ∧
    (∀ r : ℝ, 1 < r → 0 < test r ∧ test r < 1) ∧
    Tendsto test atTop (𝓝 1) ∧
    Shell.contrast (test 2) (test 4) (test 6) = -1/12 ∧
    ¬ Shell.Exterior 1 test := by
  have h : Steady 1 2 test variableLaw := by
    refine ⟨by norm_num, fun r hr => (test_deriv hr).differentiableAt,
      fun r hr => linear (by linarith : 0 < r), fun r hr => ?_⟩
    have rp : 0 < r := by linarith
    rw [(test_deriv hr).deriv]
    unfold variableLaw
    field_simp
  refine ⟨h,?_,?_,by norm_num [Shell.contrast, test],?_⟩
  · intro r hr
    have rp : 0 < r := by linarith
    have hsq : 1 < r ^ 2 := by nlinarith
    unfold test
    exact ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hsq)),
      sub_lt_self _ (by positivity)⟩
  · have t : Tendsto (fun r : ℝ => 1 / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    unfold test
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub t
  · intro e
    obtain ⟨c,hc⟩ := (h.shell_iff (by norm_num)).mp e
    have bad := (hc 2 (by norm_num)).trans (hc 3 (by norm_num)).symm
    norm_num [variableLaw] at bad

/-- A more restrictive comparison. The exterior has the same 1/r
coefficient as the homogeneous case with J = 1 and unit response 1.
Even the bounded radial response tends to 1. -/
def slope (r : ℝ) : ℝ := 1 - (1 / 2) / r
def near (r : ℝ) : ℝ := (slope r) ^ 2
def tuned (r a g : ℝ) : ℝ := (slope r)⁻¹ * a * g

theorem slope_range {r : ℝ} (hr : 1 < r) : 1 / 2 < slope r ∧ slope r < 1 := by
  have rp : 0 < r := by linarith
  unfold slope
  have lt : (1 / 2) / r < 1 / 2 := (div_lt_iff₀ rp).mpr (by linarith)
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

theorem near_deriv {r : ℝ} (hr : 1 < r) :
    HasDerivAt near (slope r / r ^ 2) r := by
  have d := ((pole (1 / 2) r (by linarith)).const_sub 1).pow 2
  convert d using 1
  · rfl
  unfold slope
  ring

theorem far_field :
    Steady 1 1 near tuned ∧
    (∀ r : ℝ, 1 < r → 0 < near r ∧ near r < 1 ∧ 1 < tuned r 1 1 ∧ tuned r 1 1 < 2) ∧
    Tendsto near atTop (𝓝 1) ∧
    Tendsto (fun r => r * (1 - near r)) atTop (𝓝 1) ∧
    Tendsto (fun r => tuned r 1 1) atTop (𝓝 1) ∧
    Shell.contrast (near 2) (near 4) (near 6) = 1/48 ∧
    ¬ Shell.Exterior 1 near := by
  have lim (b : ℝ) : Tendsto (fun r : ℝ => b / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hs : Tendsto slope atTop (𝓝 1) := by
    unfold slope
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (lim (1 / 2))
  have contrast : Shell.contrast (near 2) (near 4) (near 6) = 1/48 := by
    norm_num [Shell.contrast, near, slope]
  refine ⟨?_,?_,?_,?_,?_,contrast,?_⟩
  · refine ⟨by norm_num, fun r hr => (near_deriv hr).differentiableAt, ?_, ?_⟩
    · intro r hr
      have hp : 0 < slope r := by linarith [(slope_range hr).1]
      exact linear (inv_pos.mpr hp)
    · intro r hr
      have hp : 0 < slope r := by linarith [(slope_range hr).1]
      have rp : 0 < r := by linarith
      rw [(near_deriv hr).deriv]
      unfold tuned
      field_simp
  · intro r hr
    obtain ⟨lo,hi⟩ := slope_range hr
    have hp : 0 < slope r := by linarith
    simp only [near,tuned,mul_one,← one_div (slope r)]
    exact ⟨by positivity,by nlinarith,(lt_div_iff₀ hp).mpr (by linarith),
      (div_lt_iff₀ hp).mpr (by linarith)⟩
  · unfold near
    simpa only [one_pow] using hs.pow 2
  · have l : Tendsto (fun r : ℝ => 1 - (1 / 4) / r) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (lim (1 / 4))
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold near slope
    field_simp
    ring
  · simp only [tuned, mul_one]
    simpa using hs.inv₀ (by norm_num)
  · intro hm
    have z := Shell.three_radii (by norm_num) hm (by norm_num : (1 : ℝ) < 2) 1
    norm_num at z
    linarith

end Flux
