import JointSelection
import FreeBalance

/-! Independent variations of the reconstructed action before N = r.
  Input velocities are kinematic. No state equation is used. -/
noncomputable section
namespace IndependentLapse
open GravityFlow (Path a b p q ψ u v z scale speed)
open FreeBalance (constraint pressure tensor)
open scoped Topology

variable (κ m g : ℝ) (γ : Path) (t : ℝ)
def jet (r l : ℝ) (d : Qubit.E) : ActionInterval.Jet :=
  ⟨r,l,a γ t,b γ t,p γ t,q γ t,ψ γ t,d⟩

def L (d : Qubit.E) (n r l : ℝ) :=
  SectorSelection.reduced (-1) 0 κ m g 1 3 n (jet γ t r l d)

def J (l : ℝ) := 2*κ*((p γ t)^2+(q γ t)^2) - l^2
def B := 4*κ*(9*((a γ t)^2+(b γ t)^2)/2 + g*(a γ t*u γ t + b γ t*v γ t))
def M := 4*κ*m*z γ t
def K (d : Qubit.E) := 4*κ*HilbertMatter.kinetic (ψ γ t) d

theorem form (d : Qubit.E) (n r l : ℝ) :
    L κ m g γ t d n r l =
      r*J κ γ t l/n - n*(M κ m γ t + B κ g γ t/r) + K κ γ t d := by
  simp only [L,jet,SectorSelection.reduced,SectorSelection.quantumFamily,
    J,B,M,K,GravityFlow.u,GravityFlow.v,GravityFlow.z,div_eq_mul_inv,mul_inv_rev]
  norm_num
  ring

theorem lapse (d : Qubit.E) (hr : 0 < scale γ t) :
    HasDerivAt (fun n => L κ m g γ t d n (scale γ t) (speed γ t))
      (constraint κ m g γ t / scale γ t) (scale γ t) := by
  simp_rw [form]
  have H := (((hasDerivAt_const (scale γ t) (scale γ t * J κ γ t (speed γ t))).fun_div
    (hasDerivAt_id' (scale γ t)) hr.ne').fun_sub
    ((hasDerivAt_id' (scale γ t)).mul_const (M κ m γ t + B κ g γ t / scale γ t))).add_const
      (K κ γ t d)
  convert H using 1
  unfold constraint Backreaction.light FreeBalance.matter J M B
  field_simp
  ring

theorem radius (d : Qubit.E) (hr : 0 < scale γ t) :
    HasDerivAt (fun r => L κ m g γ t d (scale γ t) r (speed γ t))
      ((κ * pressure m g γ t - (speed γ t)^2) / scale γ t) (scale γ t) := by
  simp_rw [form]
  have A := ((hasDerivAt_id' (scale γ t)).mul_const (J κ γ t (speed γ t))).div_const (scale γ t)
  have D := (((hasDerivAt_const (scale γ t) (B κ g γ t)).fun_div (hasDerivAt_id' (scale γ t))
    hr.ne').const_add (M κ m γ t)).const_mul (scale γ t)
  convert (A.fun_sub D).add_const (K κ γ t d) using 1
  unfold pressure Backreaction.light J B
  field_simp
  ring

def momentum (d : ℝ → Qubit.E) :=
  deriv (L κ m g γ t (d t) (scale γ t) (scale γ t)) (speed γ t)

theorem momentum_eq (d : ℝ → Qubit.E) (hr : 0 < scale γ t) :
    momentum κ m g γ t d = -2 * speed γ t := by
  have H := ((((((hasDerivAt_id' (speed γ t)).fun_pow 2).const_sub
    (2*κ*((p γ t)^2+(q γ t)^2))).const_mul (scale γ t)).div_const (scale γ t)).sub_const
    (scale γ t*(M κ m γ t + B κ g γ t/scale γ t))).add_const (K κ γ t (d t))
  unfold momentum
  rw [show (L κ m g γ t (d t) (scale γ t) (scale γ t)) = _ from
    funext (form κ m g γ t (d t) (scale γ t) (scale γ t))]
  unfold J
  rw [H.deriv]
  norm_num
  field_simp

def EL (d : ℝ → Qubit.E) :=
  HasDerivAt (fun n => L κ m g γ t (d t) n (scale γ t) (speed γ t)) 0 (scale γ t) ∧
  Stationary.balance (fun r => L κ m g γ t (d t) (scale γ t) r (speed γ t))
    (fun s => momentum κ m g γ s d) (scale γ t) t

theorem einstein_iff (P : RelEinstein.X) (α : TotalStress.Angles)
    (d : ℝ → Qubit.E) (R : ℝ) (hr : 0 < scale γ (P 0))
    (dr : ∀ᶠ s in 𝓝 (P 0), HasDerivAt (scale γ) (speed γ s) s)
    (dl : HasDerivAt (speed γ) R (P 0)) :
    EL κ m g γ (P 0) d ↔
      ∀ i, Geometry.einsteinTensor (scale γ) P i = κ * tensor m g γ α P i := by
  have dm : HasDerivAt (fun s => momentum κ m g γ s d) (-2*R) (P 0) := by
    refine (dl.const_mul (-2)).congr_of_eventuallyEq ?_
    filter_upwards [dr.self_of_nhds.continuousAt.eventually (lt_mem_nhds hr)] with s hs
    exact momentum_eq κ m g γ s d hs
  have dn := lapse κ m g γ (P 0) (d (P 0)) hr
  have iffN : HasDerivAt (fun n => L κ m g γ (P 0) (d (P 0)) n (scale γ (P 0))
      (speed γ (P 0))) 0 (scale γ (P 0)) ↔ constraint κ m g γ (P 0) = 0 := by
    constructor
    · exact fun h => (div_eq_zero_iff.mp (dn.unique h)).resolve_right hr.ne'
    · intro h; rwa [h,zero_div] at dn
  rw [EL,iffN,Stationary.balance_iff (radius κ m g γ _ _ hr) dm,FreeBalance.tensor_eq]
  change _ ↔ ∀ i, Geometry.einsteinTensor (scale γ) P i =
    κ * Geometry.source (scale γ) P (FreeBalance.rho m g γ (P 0)) (pressure m g γ (P 0)) i
  rw [Geometry.einstein_iff _ _ _ _ _ hr dr dl,div_eq_iff hr.ne']
  refine and_congr ?_ ?_
  · unfold constraint FreeBalance.rho
    constructor <;> intro H <;> linarith only [H]
  · constructor <;> intro H <;> linarith only [H]

end IndependentLapse
