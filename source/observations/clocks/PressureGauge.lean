import ContactRates

/- Comparison of local pressure conventions. The first identity is at a
fixed physical time, before imposing any normalization or decay class.
The other lemmas concern derivatives along a family of experiments.
No claim about PDE solutions, singularities or admissible global gauges. -/
noncomputable section
namespace WorkRates.PressureGauge
open Real Filter Topology

/-- A spatial constant leaves the pressure gradient unchanged, including
on ordinary three-dimensional position space. -/
theorem same_spatial_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} {D : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt p D x) (c : ℝ) :
    HasFDerivAt (fun y => p y + c) D x := h.add_const c

/-- If an isotropic stress can be repartitioned while retaining the total
pressure contribution, the two terms need not even have the same derivative. -/
theorem same_total (p s c : ℝ) : (p + c) + (s - c) = p + s := by ring

/-- At fixed energy density and fixed clock, shifting p by c preserves
the balance exactly when dc + c d(log N) vanishes. No division at zero. -/
theorem split_iff {ρ p dp c dc n : ℝ} (h : dp + (ρ + p) * n = 0) :
    (dp+dc) + (ρ + (p+c)) * n = 0 ↔ dc + c * n = 0 := by
  constructor <;> intro H
  · linear_combination H - h
  · linear_combination H + h

variable {U σ V τ ρ P N : ℝ → ℝ} {e A β f B γ t dρ dP c : ℝ}

/-- Even allowing different entropy laws and reservoirs, a nonzero offset
is incompatible with the very same rates and densities where dp ≠ 0. -/
theorem offset_obstruction
    (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (hv : HasDerivAt V γ f) (hg : 0 < γ) (hB : 0 < B)
    (hρ : HasDerivAt ρ dρ t) (hP : HasDerivAt P dP t) (vary : dP ≠ 0)
    (h : ∀ᶠ u in 𝓝 t, Contact U σ e A (ρ u) (P u) (N u))
    (h' : ∀ᶠ u in 𝓝 t, Contact V τ f B (ρ u) (P u + c) (N u)) :
    c = 0 := by
  have d := log_balance hu hb ha hρ hP h
  have d' := log_balance hv hg hB hρ (hP.add_const c) h'
  have eq := (div_eq_div_iff h.self_of_nhds.enthalpy.ne'
    h'.self_of_nhds.enthalpy.ne').mp (d.unique d')
  apply (mul_eq_zero.mp (show dP * c = 0 by linear_combination -eq)).resolve_left vary

/-- The equilibrium variable N cannot equal the rate of the logarithmic
time change on a constant-pressure family near any t > -1. This addresses
a proposed identification, not the validity of that change of time. -/
theorem logarithmic_retiming {p : ℝ}
    (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (hρ : HasDerivAt ρ dρ t) (ht : 0 < 1+t) :
    ¬ (∀ᶠ u in 𝓝 t, Contact U σ e A (ρ u) p (1 / (1 + u))) := by
  intro h
  have d := log_balance (N := fun u => 1 / (1 + u)) hu hb ha hρ
    (hasDerivAt_const t p) h
  have L := ((hasDerivAt_const t (1:ℝ)).fun_div
    ((hasDerivAt_id' t).const_add 1) ht.ne').log (by simp [ht.ne'])
  have eq := d.unique L
  field_simp at eq
  norm_num at eq

#print axioms same_spatial_gradient
#print axioms same_total
#print axioms split_iff
#print axioms offset_obstruction
#print axioms logarithmic_retiming
end WorkRates.PressureGauge
