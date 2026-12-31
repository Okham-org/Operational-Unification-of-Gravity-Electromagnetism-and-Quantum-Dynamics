import ActionInterval
import TotalStress

/-!
Independent lapse and spatial scale variations, evaluated only afterwards
at conformal time N = r. The gravitational kinetic term −r l²/N is the
flat FLRW reduction with a boundary term dropped and a common normalization.
The coefficient κ/3 multiplies the full twelve-sector matter density.
This is a variational check of the reduced equations in this ansatz.
-/

noncomputable section
namespace Lapse
open GravityFlow RelEinstein
open TotalStress (Angles)
open scoped Topology

def inverse (N r : ℝ) : Tensor := fun i =>
  if i.1 = i.2 then (if i.1 = 0 then -1 / N^2 else 1 / r^2) else 0

def tangent (r A B : ℝ) : Tensor := fun i =>
  if i.1 = i.2 then (if i.1 = 0 then 2*A / r^3 else -2*B / r^3) else 0

theorem conformal (r : ℝ) : inverse r r = HilbertMatter.q0 r := by
  funext i
  simp only [inverse, HilbertMatter.q0]
  split_ifs <;> rfl

theorem curve (r A B : ℝ) (hr : 0 < r) (i : Index) :
    HasDerivAt (fun s => inverse (r+s*A) (r+s*B) i) (tangent r A B i) 0 := by
  simp only [inverse, tangent]
  have h (x z : ℝ) : HasDerivAt (fun s => z / (r+s*x)^2) (-2*z*x/r^3) 0 := by
    have d := (((hasDerivAt_id' (0:ℝ)).mul_const x).const_add r).fun_pow 2
    convert (hasDerivAt_const (0:ℝ) z).fun_div d (by simpa using pow_ne_zero 2 hr.ne') using 1
    norm_num
    field_simp
  by_cases hij : i.1 = i.2
  · by_cases hi : i.2 = 0
    · simpa only [hij,hi,ite_true,mul_neg_one,neg_neg] using h A (-1)
    · simpa only [hij,hi,ite_false,ite_true,mul_one] using h B 1
  · simp only [hij,ite_false]
    exact hasDerivAt_const _ _

variable (κ : ℝ) (g : Path) (P : X) (α : Angles)

def reduced (N r l : ℝ) :=
  κ/3 * TotalStress.density g P α (inverse N r) - r/N * l^2

theorem background (hr : 0 < scale g (P 0)) :
    reduced κ g P α (scale g (P 0)) (scale g (P 0)) (speed g (P 0)) =
    ActionInterval.density κ (ActionInterval.base g (P 0)) := by
  rw [reduced,conformal,TotalStress.background g P α hr,div_self hr.ne']
  simp only [ActionInterval.density, ActionInterval.base]
  ring

theorem contraction (A B : ℝ) :
    pair (TotalStress.tensor g α P) (tangent (scale g (P 0)) A B) =
    (2*A * EinsteinFlow.rho g (P 0) - 6*B * EinsteinFlow.pressure g (P 0)) /
      (scale g (P 0))^5 := by
  rw [TotalStress.tensor_eq]
  norm_num [pair, Fintype.sum_prod_type, Fin.sum_univ_four, EinsteinFlow.source,
    Geometry.total, Geometry.source, tangent]
  ring

def vary (A B s : ℝ) :=
  reduced κ g P α (scale g (P 0) + s*A) (scale g (P 0) + s*B) (speed g (P 0))

theorem variation (A B : ℝ) (hr : 0 < scale g (P 0)) :
    HasDerivAt (vary κ g P α A B)
      ((A * ((speed g (P 0))^2 - κ/3 * EinsteinFlow.rho g (P 0)) +
        B * (κ * EinsteinFlow.pressure g (P 0) - (speed g (P 0))^2)) / scale g (P 0)) 0 := by
  let r := scale g (P 0)
  have hd := TotalStress.hilbert g P α hr
    (m := fun s => inverse (r+s*A) (r+s*B)) (by simp [r,conformal]) (curve r A B hr)
  have D (x : ℝ) := ((hasDerivAt_id' (0:ℝ)).mul_const x).const_add r
  have E := ((D B).fun_div (D A) (by simpa using hr.ne')).mul_const ((speed g (P 0))^2)
  have H := (hd.const_mul (κ/3)).fun_sub E
  unfold r at H
  rw [contraction] at H
  convert H using 1
  · rfl
  norm_num
  field_simp
  ring

def momentum (s : ℝ) :=
  deriv (reduced κ g (Function.update P 0 s) α (scale g s) (scale g s)) (speed g s)

theorem momentum_eq (s : ℝ) (hr : 0 < scale g s) :
    momentum κ g P α s = -2 * speed g s := by
  let c := κ/3 * TotalStress.density g (Function.update P 0 s) α (inverse (scale g s) (scale g s))
  have D := (((hasDerivAt_id' (speed g s)).fun_pow 2).const_mul
    (scale g s / scale g s)).const_sub c
  unfold momentum
  change deriv (fun l => c - scale g s / scale g s * l^2) (speed g s) = _
  rw [D.deriv,div_self hr.ne']
  norm_num

def EL : Prop :=
  HasDerivAt (vary κ g P α 1 0) 0 0 ∧
  Stationary.balance (vary κ g P α 0 1) (momentum κ g P α) 0 (P 0)

theorem lapse_iff (hr : 0 < scale g (P 0)) :
    HasDerivAt (vary κ g P α 1 0) 0 0 ↔ Backreaction.constraint g (P 0) κ = 0 := by
  have H := variation κ g P α 1 0 hr
  have e : ((1 * ((speed g (P 0))^2 - κ/3 * EinsteinFlow.rho g (P 0)) +
      0 * (κ * EinsteinFlow.pressure g (P 0) - (speed g (P 0))^2)) / scale g (P 0)) =
      Backreaction.constraint g (P 0) κ / scale g (P 0) := by
    unfold EinsteinFlow.rho Backreaction.constraint
    ring
  rw [e] at H
  constructor
  · intro h
    exact (div_eq_zero_iff.mp (H.unique h)).resolve_right hr.ne'
  · intro h
    rwa [h,zero_div] at H

/-- Both independent reduced metric variations are equivalent to all
sixteen tensor components in this sector sum. No flow is assumed. -/
theorem einstein_iff (R : ℝ) (hr : 0 < scale g (P 0))
    (dr : ∀ᶠ s in 𝓝 (P 0), HasDerivAt (scale g) (speed g s) s)
    (dl : HasDerivAt (speed g) R (P 0)) :
    EL κ g P α ↔
    ∀ i, Geometry.einsteinTensor (scale g) P i = κ * TotalStress.tensor g α P i := by
  have dm : HasDerivAt (momentum κ g P α) (-2*R) (P 0) := by
    refine (dl.const_mul (-2)).congr_of_eventuallyEq ?_
    filter_upwards [dr.self_of_nhds.continuousAt.eventually (lt_mem_nhds hr)] with s hs
    exact momentum_eq κ g P α s hs
  rw [EL, Stationary.balance_iff (variation κ g P α 0 1 hr) dm, TotalStress.tensor_eq]
  change _ ↔ ∀ i, Geometry.einsteinTensor (scale g) P i =
    κ * Geometry.source (scale g) P (EinsteinFlow.rho g (P 0)) (EinsteinFlow.pressure g (P 0)) i
  rw [Geometry.einstein_iff _ _ _ _ _ hr dr dl, lapse_iff κ g P α hr]
  refine and_congr ?_ ?_
  · unfold Backreaction.constraint EinsteinFlow.rho
    constructor <;> intro H <;> linarith only [H]
  · rw [div_eq_iff hr.ne']
    constructor <;> intro H <;> linarith only [H]

end Lapse
