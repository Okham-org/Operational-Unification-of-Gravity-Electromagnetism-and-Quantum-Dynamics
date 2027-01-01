import Composition

/-! The prediction-as-command loop of the pendulum appendix.
Backward orbits here are mathematical witnesses, not a physical inverse.
They converge to a common fixed phase while forward motion can cycle. -/
noncomputable section
namespace ArmEcho
open ArmProjection ArmFeedback Real Filter Topology

def preimage (θ : ℝ) (n : ℕ) := -(π/2) + (θ+π/2) * (1/2)^n

theorem backward (σ θ : ℝ) (n : ℕ) :
    selfStep (radius σ) (record σ (preimage θ (n+1))) =
      record σ (preimage θ n) := by
  rw [self_law]
  congr 1
  unfold preimage
  rw [pow_succ]
  ring

theorem approach (θ : ℝ) :
    Tendsto (preimage θ) atTop (𝓝 (-(π/2))) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (by norm_num : |(1/2 : ℝ)| < 1)
  unfold preimage
  simpa only [mul_zero, add_zero] using
    (ht.const_mul (θ+π/2)).const_add (-(π/2))

theorem record_continuous (σ : ℝ) : Continuous (record σ) := by
  rw [show record σ = fun t => (1-radius σ*cos t,1+radius σ*sin t)
    from funext (quadrature σ)]
  fun_prop

/-- At fixed radius a real invariant that is continuous even just at the
reference record takes the same value at every phase. -/
theorem phase_constant {σ : ℝ} {F : Pair → ℝ}
    (hc : ContinuousAt F (record σ (-(π/2))))
    (inv : ∀ t, F (selfStep (radius σ) (record σ t)) = F (record σ t))
    (θ : ℝ) : F (record σ θ) = F (record σ (-(π/2))) := by
  have eq : ∀ n : ℕ, F (record σ (preimage θ n)) = F (record σ θ) := by
    intro n
    induction n with
    | zero => simp [preimage]
    | succ n ih => rw [← inv (preimage θ (n+1)), backward, ih]
  have h := hc.tendsto.comp (((record_continuous σ).tendsto _).comp (approach θ))
  simp only [Function.comp_def, eq] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- Across radii, all continuous invariants factor through the radius. -/
theorem radius_criterion {F : Pair → ℝ} (hc : Continuous F) :
    (∀ σ t, F (selfStep (radius σ) (record σ t)) = F (record σ t)) ↔
      ∃ g : ℝ → ℝ, Continuous g ∧ ∀ σ t, F (record σ t) = g (radius σ) := by
  constructor
  · intro inv
    refine ⟨fun r => F (1,1-r), by fun_prop, fun σ t => ?_⟩
    rw [phase_constant hc.continuousAt (inv σ) t, quadrature]
    simp [sub_eq_add_neg]
  · rintro ⟨g,_,hg⟩ σ t
    rw [self_law, hg, hg]

theorem two_cycle (σ : ℝ) :
    let a := record σ (π/6)
    let b := record σ (5*π/6)
    a ≠ b ∧ selfStep (radius σ) a = b ∧ selfStep (radius σ) b = a := by
  dsimp only
  rw [self_law, self_law, show 2*(π/6)+π/2 = 5*π/6 by ring,
      show 2*(5*π/6)+π/2 = π/6 + 2*π by ring]
  refine ⟨?_,rfl,?_⟩
  · intro eq
    have h := congrArg Prod.fst eq
    rw [quadrature, quadrature, show 5*π/6 = π - π/6 by ring, cos_pi_sub] at h
    dsimp only at h
    have hr : 0 < radius σ := by unfold radius; positivity
    have hp : 0 < cos (π/6) := cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    linarith [mul_pos hr hp]
  · rw [quadrature, quadrature, cos_add_two_pi, sin_add_two_pi]

/-- No regularity is needed for this obstruction. -/
theorem no_strict_descent (σ : ℝ) :
    ¬ ∃ V : Pair → ℝ, ∀ θ,
      selfStep (radius σ) (record σ θ) ≠ record σ θ →
      V (selfStep (radius σ) (record σ θ)) < V (record σ θ) := by
  rintro ⟨V,hV⟩
  obtain ⟨hne,ha,hb⟩ := two_cycle σ
  have a := hV (π/6) (by rwa [ha, ne_comm])
  have b := hV (5*π/6) (by rwa [hb])
  rw [ha] at a
  rw [hb] at b
  exact lt_asymm a b

#print axioms backward
#print axioms approach
#print axioms record_continuous
#print axioms phase_constant
#print axioms radius_criterion
#print axioms two_cycle
#print axioms no_strict_descent

end ArmEcho
