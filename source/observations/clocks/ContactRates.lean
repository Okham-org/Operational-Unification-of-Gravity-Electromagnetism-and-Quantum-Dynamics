import WorkRates

/- Arbitrary differentiable pressure profiles for a one-component branch
without other conserved charges. The label is a real parameter for a family
of experiments. No distance, metric, gravitational equation, spectral law,
constant pressure ratio or differential equation for a clock is assumed. -/

noncomputable section
namespace WorkRates
open Real Filter Topology

/-- U,e,A specify the reference reservoir and clock increment.
σ is entropy per unit capacity, x local energy per unit capacity,
p the reversible work coefficient, and B the local clock increment. -/
structure Contact (U σ : ℝ → ℝ) (e A x p B : ℝ) : Prop where
  positive : 0 < B
  enthalpy : 0 < x+p
  regular : DifferentiableAt ℝ σ x
  increasing : 0 < deriv σ x
  reversible : HasDerivAt (work σ x p) 0 0
  exchange : ∃ r : ℝ, IsLocalMax (EntropyLink.path U σ e x r) 0 ∧ Nonempty (Carrier A B r)

variable {U σ : ℝ → ℝ} {e A x p B r β : ℝ}

/-- The equilibrium condition fixes a ratio of increments relative to
the reservoir, even for nonlinear equations of state. -/
theorem contact_ratio (hu : HasDerivAt U β e) (h : Contact U σ e A x p B) :
    B * β = A * deriv σ x := by
  obtain ⟨r, stab, ⟨probe⟩⟩ := h.exchange
  have bal := sub_eq_zero.mp (stab.hasDerivAt_eq_zero
    (EntropyLink.derivative hu h.regular.hasDerivAt r))
  rw [bal, ← calibrated probe]
  ring

theorem log_contact (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (h : Contact U σ e A x p B) :
    log B = log (A/β) + (log (σ x) - log (x+p)) := by
  rw [work_identity h.regular h.reversible,
      log_mul h.enthalpy.ne' h.increasing.ne', log_div ha.ne' hb.ne']
  have eq := congrArg log (contact_ratio hu h)
  rw [log_mul h.positive.ne' hb.ne', log_mul ha.ne' h.increasing.ne'] at eq
  linarith

/-- Differentiate the derived finite contact relation along any smooth
family of states using one reference reservoir. This uses only first
derivatives of entropy. No pressure balance equation is an input. -/
theorem log_balance {ρ P N : ℝ → ℝ} {t dρ dP : ℝ}
    (hu : HasDerivAt U β e) (hb : 0 < β) (ha : 0 < A)
    (hρ : HasDerivAt ρ dρ t) (hP : HasDerivAt P dP t)
    (contacts : ∀ᶠ u in 𝓝 t, Contact U σ e A (ρ u) (P u) (N u)) :
    HasDerivAt (fun u => log (N u)) (-dP / (ρ t + P t)) t := by
  have at_t := contacts.self_of_nhds
  have hs := at_t.regular.hasDerivAt.comp t hρ
  have worklaw := work_identity at_t.regular at_t.reversible
  have spos : 0 < σ (ρ t) := worklaw.symm ▸ mul_pos at_t.enthalpy at_t.increasing
  have d := ((hs.log spos.ne').fun_sub ((hρ.fun_add hP).log at_t.enthalpy.ne')).const_add (log (A/β))
  apply HasDerivAt.congr_of_eventuallyEq _ (contacts.mono (fun _ h => log_contact hu hb ha h))
  apply d.congr_deriv
  have dh := at_t.increasing
  have de := at_t.enthalpy
  rw [Function.comp_apply, worklaw]
  field_simp
  ring

/-- What if the instrument response per unit frequency is unknown at each
end? For any positive price and any clock increments one can arrange two
positive continuous additive probes with matching cycles and energy.
The omitted assumption f 1 = g 1 carries genuine physical content. -/
theorem uncalibrated (ca : 0 < A) (cb : 0 < B) (hr : 0 < r) :
    ∃ (f g : ℝ →+ ℝ) (ν μ : ℝ), Continuous f ∧ Continuous g ∧
      0 < f 1 ∧ 0 < g 1 ∧ 0 < ν ∧ 0 < μ ∧ ν*A = μ*B ∧ r*f ν = g μ := by
  let k := r*B/A
  let g : ℝ →+ ℝ := ⟨⟨fun y => k*y, by simp⟩, fun u v => mul_add k u v⟩
  refine ⟨AddMonoidHom.id ℝ, g, B, A, continuous_id, continuous_const.mul continuous_id,
    one_pos, ?_, cb, ca, mul_comm _ _, ?_⟩
  · change 0 < (r*B/A)*1
    positivity
  · change r * B = (r*B/A)*A
    rw [div_mul_cancel₀ _ ca.ne']

#print axioms contact_ratio
#print axioms log_contact
#print axioms log_balance
#print axioms uncalibrated
end WorkRates
