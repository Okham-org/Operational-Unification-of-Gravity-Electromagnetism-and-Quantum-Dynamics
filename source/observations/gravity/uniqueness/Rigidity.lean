import Shell
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Static spherical areal coordinates in 3+1. W=N² and B=1/g_rr = W L.
The temporal, radial and tangential Einstein components multiplied by r²
are physical inputs. We need only the two null convergence inequalities.
These follow from the corresponding null energy conditions in Einstein
gravity with positive coupling. No vacuum condition is imposed.
-/
noncomputable section
namespace Rigidity
open Filter Set
open scoped Topology

def base (m r : ℝ) := 1-2*m/r
def radial (r w u L v : ℝ) :=
  let B := w*L
  let d := r*(u*L+w*v)
  let A := r*u/(2*w)
  (1-B-d) + (2*B*A-1+B)
def tangential (r w u t L v : ℝ) :=
  let B := w*L
  let d := r*(u*L+w*v)
  let A := r*u/(2*w)
  let J := r^2*t/(2*w)-A^2
  (1-B-d) + (B*(J+A)+d/2*(A+1))

variable {m r : ℝ} {W L : ℝ → ℝ}

/-- The two radii are fixed by a nonconstant clock survey. m denotes
one third of the inner areal radius at the specified squared ratio. -/
theorem profile (hm : 0 < m) (shell : Shell.Exterior (2*m) W)
    (norm : Tendsto W atTop (𝓝 1)) (scan : 2*W (3*m) = W (6*m)) :
    ∀ r > 2*m, W r = base m r := by
  obtain ⟨B,h⟩ := Shell.normalized (by positivity) shell 1 norm
  rw [h _ (by linarith : 2*m < 3*m), h _ (by linarith : 2*m < 6*m)] at scan
  field_simp at scan
  have he : B = -(2*m) := by linarith
  intro r hr
  rw [h r hr,he,neg_div,base,sub_eq_add_neg]

theorem jets (hm : 0 < m) (hr : 2*m < r) (hw : ∀ t > 2*m, W t = base m t) :
    deriv W r = 2*m/r^2 ∧ deriv (deriv W) r = -4*m/r^3 := by
  have d : ∀ t > 2*m, HasDerivAt W (2*m/t^2) t := by
    intro t ht
    have pt : 0 < t := by linarith
    have H := ((hasDerivAt_const t (2*m)).fun_div (hasDerivAt_id' t) pt.ne').const_sub 1
    have e : W =ᶠ[𝓝 t] (fun y => 1-2*m/y) :=
      Filter.eventually_of_mem (lt_mem_nhds ht) (fun y hy => hw y hy)
    exact (H.congr_of_eventuallyEq e).congr_deriv (by ring)
  have he : deriv W =ᶠ[𝓝 r] (fun y => 2*m/y^2) :=
    Filter.eventually_of_mem (lt_mem_nhds hr) (fun y hy => (d y hy).deriv)
  have pr : 0 < r := by linarith
  have H := (hasDerivAt_const r (2*m)).fun_div ((hasDerivAt_id' r).fun_pow 2)
    (pow_ne_zero _ pr.ne')
  refine ⟨(d r hr).deriv,?_⟩
  rw [he.deriv_eq,H.deriv]
  dsimp
  field_simp
  ring

theorem reduction (hm : 0 < m) (hr : 2*m < r) (a v : ℝ) :
    radial r (base m r) (2*m/r^2) a v = -(r-2*m)*v ∧
    tangential r (base m r) (2*m/r^2) (-4*m/r^3) a v = 1-a+(3*m-r)*v/2 := by
  have pr : 0 < r := by linarith
  have ne : 0 < r-2*m := by linarith
  have e : base m r = (r-2*m)/r := by unfold base; field_simp
  rw [e]
  unfold radial tangential
  constructor <;> dsimp <;> field_simp <;> ring

/-- Only the inner side through the critical sphere needs tangential NEC. -/
theorem unique_ratio (hm : 0 < m) (reg : ∀ r > 2*m, DifferentiableAt ℝ L r)
    (norm : Tendsto L atTop (𝓝 1))
    (rad : ∀ r > 2*m, -(r-2*m)*deriv L r ≥ 0)
    (ang : ∀ r > 2*m, r ≤ 3*m → 1-L r+(3*m-r)*deriv L r/2 ≥ 0) :
    ∀ r > 2*m, L r = 1 := by
  have neg : ∀ r > 2*m, deriv L r ≤ 0 := by
    intro t ht
    by_contra! h
    exact (not_lt.mpr (rad t ht)) (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ht)) h)
  have anti : AntitoneOn L (Ioi (2*m)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun t ht => (reg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (reg t (interior_subset ht)).differentiableWithinAt
    · exact fun t ht => neg t (interior_subset ht)
  have upper : ∀ t > 2*m, t ≤ 3*m → L t ≤ 1 := by
    intro t ht hh
    linarith [ang t ht hh, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) (neg t ht)]
  intro t ht
  apply le_antisymm
  · rcases le_total t (3*m) with e | e
    · exact upper t ht e
    · have h : 2*m < 3*m := by linarith
      exact (anti h ht e).trans (upper _ h le_rfl)
  · apply le_of_tendsto norm
    filter_upwards [eventually_ge_atTop t] with z hz
    exact anti ht (ht.trans_le hz) hz

/-- The measured squared lapse, a 3D shell law, two boundary limits and
two signs suffice for both metric coefficients in this class. -/
theorem exterior (hm : 0 < m) (shell : Shell.Exterior (2*m) W)
    (normW : Tendsto W atTop (𝓝 1)) (scan : 2*W (3*m) = W (6*m))
    (reg : ∀ r > 2*m, DifferentiableAt ℝ L r) (norm : Tendsto L atTop (𝓝 1))
    (rad : ∀ r > 2*m, radial r (W r) (deriv W r) (L r) (deriv L r) ≥ 0)
    (ang : ∀ r > 2*m, r ≤ 3*m →
      tangential r (W r) (deriv W r) (deriv (deriv W) r) (L r) (deriv L r) ≥ 0) :
    ∀ r > 2*m, W r = base m r ∧ W r * L r = base m r := by
  have hw := profile hm shell normW scan
  have fixed : ∀ r > 2*m, L r = 1 := by
    apply unique_ratio hm reg norm
    · intro r hr
      have a := rad r hr
      rwa [hw _ hr,(jets hm hr hw).1,(reduction hm hr _ _).1] at a
    · intro r hr hh
      have a := ang r hr hh
      rwa [hw _ hr,(jets hm hr hw).1,(jets hm hr hw).2,(reduction hm hr _ _).2] at a
  intro r hr
  exact ⟨hw r hr, by rw [fixed r hr, mul_one, hw r hr]⟩

/-- A non-vacuum competitor on an exterior starting strictly beyond 3m.
Each choice A>0 has the same clock profile, even fixing the normalization. -/
def outside (m A r : ℝ) := 1 + A/(r-3*m)^2

theorem limit_outside (m A : ℝ) : Tendsto (outside m A) atTop (𝓝 1) := by
  have t : Tendsto (fun r : ℝ => r-3*m) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b+3*m)).mono (fun x hx => by linarith)
  have g : Tendsto (fun r : ℝ => A/(r-3*m)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp t)
  unfold outside
  simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add g

theorem beyond {A : ℝ} (hm : 0 < m) (ha : 0 < A) (hr : 3*m < r) :
    1 < outside m A r ∧
    0 < -(r-2*m)*deriv (outside m A) r ∧
    1-outside m A r+(3*m-r)*deriv (outside m A) r/2 = 0 := by
  have hp := sub_pos.mpr hr
  have t : HasDerivAt (outside m A) (-2*A/(r-3*m)^3) r := by
    have d := ((hasDerivAt_const r A).fun_div (((hasDerivAt_id' r).sub_const (3*m)).fun_pow 2)
      (pow_ne_zero _ hp.ne')).const_add 1
    apply d.congr_deriv
    dsimp
    field_simp
    ring
  rw [t.deriv]
  unfold outside
  refine ⟨by linarith [show 0 < A/(r-3*m)^2 by positivity],?_,?_⟩
  · exact mul_pos_of_neg_of_neg (by linarith) (div_neg_of_neg_of_pos (by nlinarith) (by positivity))
  · field_simp
    ring
end Rigidity
