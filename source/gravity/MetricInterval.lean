import MetricLocal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/- The two trace and 00 relations at zero and the time evolution of the
   residual are assumed. No field equation is derived from an action here. -/
noncomputable section
namespace MetricInterval
open Set Filter
open scoped Topology

/-- Two preparations constrain a scalar law f on a full curvature interval.
    F is its derivative, f₂ is the derivative of F at zero and f₃ is a
    common coefficient in the trace relations. The ODE is needed along
    only one crossing trajectory R. -/
theorem linear_near_zero {L₁ L₂ c v f₂ f₃ lam a b : ℝ} {f F R H H' D' : ℝ → ℝ}
    (hne : L₁^2 ≠ L₂^2) (hc : 0 < c) (hv : v ≠ 0)
    (tr₁ : 2*c^2*f 0 - 12*f₂*L₁*v + 3*f₃*v^2 = 0)
    (tr₂ : 2*c^2*f 0 - 12*f₂*L₂*v + 3*f₃*v^2 = 0)
    (tt₁ : 3*(F 0-lam)*L₁^2 = -c^2*f 0/2 - 3*L₁*f₂*v)
    (tt₂ : 3*(F 0-lam)*L₂^2 = -c^2*f 0/2 - 3*L₂*f₂*v)
    (hf : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt f (F x) x)
    (hF : HasDerivAt F f₂ 0)
    (r₀ : R 0 = 0) (rv : HasDerivAt R v 0) (reg : ContDiffAt ℝ 1 R 0)
    (ht : (0:ℝ) ∈ Ioo a b)
    (hH : ∀ t ∈ Ioo a b, HasDerivAt H (H' t) t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt (fun u => F (R u) - lam) (D' t) t)
    (ode : ∀ t ∈ Ioo a b,
      HasDerivAt D' (H t * D' t - 2 * H' t * (F (R t) - lam)) t) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ioo (-r) r, f x = lam*x := by
  obtain ⟨e₂,e₀,_,e₁⟩ := MetricLocal.eliminate hne hc hv tr₁ tr₂ tt₁ tt₂
  have d₀ : F (R 0) - lam = 0 := by rw [r₀,e₁,sub_self]
  have fd : HasDerivAt F f₂ (R 0) := by rwa [r₀]
  have d₁ : D' 0 = 0 := by
    have e := (hD 0 ht).unique ((fd.comp 0 rv).sub_const lam)
    simpa [e₂] using e
  have zero := MetricLocal.zero_solution ordConnected_Ioo ht hH hD ode d₀ d₁
  have cross := (reg.hasStrictDerivAt rv one_ne_zero).map_nhds_eq hv
  rw [r₀] at cross
  have eq : ∀ᶠ x in 𝓝 (0:ℝ), F x = lam := by
    rw [← cross,eventually_map]
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t tmem
    exact sub_eq_zero.mp (zero t tmem).1
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (hf.and eq)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at h
  have line (x : ℝ) : HasDerivAt (fun z => lam*z) lam x := by
    simpa using (hasDerivAt_id' x).const_mul lam
  have common : EqOn (deriv f) (deriv (fun z => lam*z)) (Ioo (-r) r) := by
    intro x hx
    rw [(h x hx).1.deriv,(line x).deriv,(h x hx).2]
  have zmem : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have same := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx => (h x hx).1.differentiableAt.differentiableWithinAt)
    (fun x _ => (line x).differentiableAt.differentiableWithinAt)
    common zmem (by simpa using e₀)
  exact ⟨r,hr,fun _ hx => same hx⟩

end MetricInterval
