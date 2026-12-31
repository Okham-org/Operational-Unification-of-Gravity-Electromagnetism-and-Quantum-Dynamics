import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Real.Sqrt

open Set Filter
open scoped Topology

/-! Principios III y VI del lector v0.6. Las leyes de evolución y la regla
del integrador son hipótesis. No se presupone que todo sistema las satisfaga. -/

namespace Principios

/-- III. La condición ε–δ de la trayectoria equivale a continuidad en cada punto. -/
theorem path_continuous_iff {X : Type*} [MetricSpace X] (γ : ℝ → X) :
    Continuous γ ↔ ∀ u₀ : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ u : ℝ,
      |u - u₀| < δ → dist (γ u) (γ u₀) < ε := by
  simp only [continuous_iff_continuousAt, Metric.continuousAt_iff, Real.dist_eq]

section Reference

variable {q s Q : ℝ → ℝ} {t dq ds dQ : ℝ}

/-- VI. Si q coincide localmente con Q ∘ s, la regla de la cadena da la tasa
respecto de s para cualquier signo de la derivada no nula de s. -/
theorem rate_quotient (hq : HasDerivAt q dq t) (hs : HasDerivAt s ds t)
    (hQ : HasDerivAt Q dQ (s t)) (heq : q =ᶠ[𝓝 t] Q ∘ s) (hne : ds ≠ 0) :
    dQ = dq / ds := by
  exact (eq_div_iff hne).2 (((hQ.comp t hs).congr_of_eventuallyEq heq).unique hq)

/-- VI. En un tramo con tasa de referencia positiva se construye una misma
función Q para todo el tramo. Su derivada se afirma en el interior. -/
theorem exists_reparametrization {State : Type*} {σ : ℝ → State} {f h : State → ℝ}
    {a b : ℝ} (hc : ContinuousOn s (Icc a b))
    (hs : ∀ t ∈ Ioo a b, HasDerivAt s (h (σ t)) t)
    (hp : ∀ t ∈ Ioo a b, 0 < h (σ t))
    (hq : ∀ t ∈ Ioo a b, HasDerivAt q (f (σ t)) t) :
    ∃ Q : ℝ → ℝ, (∀ t ∈ Icc a b, Q (s t) = q t) ∧
      ∀ t ∈ Ioo a b, HasDerivAt Q (f (σ t) / h (σ t)) (s t) := by
  have hm : StrictMonoOn s (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    rw [interior_Icc]
    intro t ht
    rw [(hs t ht).deriv]
    exact hp t ht
  let r := Function.invFunOn s (Icc a b)
  have hl : LeftInvOn r s (Icc a b) := hm.injOn.leftInvOn_invFunOn
  have hr : RightInvOn r s (s '' Icc a b) :=
    (surjOn_image s _).rightInvOn_invFunOn
  have hm' : StrictMonoOn r (s '' Icc a b) :=
    Function.strictMonoOn_of_rightInvOn_of_mapsTo hm hr (surjOn_image s _).mapsTo_invFunOn
  refine ⟨q ∘ r, fun t ht => congrArg q (hl ht), ?_⟩
  intro t ht
  have hrt : r (s t) = t := hl (mem_Icc_of_Ioo ht)
  have hn : s '' Icc a b ∈ 𝓝 (s t) := by
    rw [hc.image_Icc_of_monotoneOn (ht.1.trans ht.2).le hm.monotoneOn]
    have him := hm.image_Ioo_subset (mem_image_of_mem s ht)
    exact Icc_mem_nhds him.1 him.2
  have hrc : ContinuousAt r (s t) := by
    apply hm'.continuousAt_of_image_mem_nhds hn
    rw [hrt]
    exact mem_of_superset (Icc_mem_nhds ht.1 ht.2) (hl.surjOn (mapsTo_image s _))
  have hdr : HasDerivAt r (h (σ t))⁻¹ (s t) :=
    HasDerivAt.of_local_left_inverse hrc (by rw [hrt]; exact hs t ht)
      (hp t ht).ne' (eventually_of_mem hn fun _ hy => hr hy)
  have hdq : HasDerivAt q (f (σ t)) (r (s t)) := hrt.symm ▸ hq t ht
  rw [div_eq_mul_inv]
  exact hdq.comp (s t) hdr

/-- Con referencia detenida, toda descripción diferenciable q = Q ∘ s
obliga a dq/dt = 0, sea cual sea la derivada de Q. -/
theorem stopped_reference (hq : HasDerivAt q dq t) (hs : HasDerivAt s 0 t)
    (hQ : DifferentiableAt ℝ Q (s t)) (heq : q =ᶠ[𝓝 t] Q ∘ s) :
    dq = 0 := by
  simpa only [mul_zero] using hq.unique
    ((hQ.hasDerivAt.comp t hs).congr_of_eventuallyEq heq)

/-- Una inversa local que pasa por el punto de parada no puede ser diferenciable. -/
theorem stopped_reference_no_differentiable_inverse {r : ℝ → ℝ}
    (hs : HasDerivAt s 0 t) (hrt : r (s t) = t) (hr : s ∘ r =ᶠ[𝓝 (s t)] id) :
    ¬ DifferentiableAt ℝ r (s t) := by
  exact not_differentiableAt_of_local_left_inverse_hasDerivAt_zero
    (by rw [hrt]; exact hs) hr

end Reference

namespace P15

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Raíz de la media de los cuadrados de las normas. Se usa una familia
finita no vacía de partículas para interpretar la media. -/
noncomputable def rms (w : ι → E) : ℝ :=
  Real.sqrt ((∑ i, ‖w i‖ ^ 2) / Fintype.card ι)

theorem rms_sq (w : ι → E) :
    rms w ^ 2 = (∑ i, ‖w i‖ ^ 2) / Fintype.card ι := by
  exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

theorem rms_zero_iff [Nonempty ι] (w : ι → E) :
    rms w = 0 ↔ ∀ i, w i = 0 := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sq_eq_zero_iff, rms_sq, div_eq_zero_iff, or_iff_left hc.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

variable [NormedSpace ℝ E]

/-- La velocidad del punto medio se calcula vectorialmente antes de tomar normas. -/
noncomputable def midVelocity (v v' : ι → E) (i : ι) : E :=
  (1 / 2 : ℝ) • (v i + v' i)

variable {x x' v v' : ι → E} {dt : ℝ}

/-- El paso del integrador implica ℓ = |Δt| b en cualquier dimensión. -/
theorem chord_rms (step : ∀ i, x' i - x i = dt • midVelocity v v' i) :
    rms (fun i => x' i - x i) = |dt| * rms (midVelocity v v') := by
  unfold rms
  simp only [step, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- La recuperación de Δt requiere fijar el sentido del paso y tener b > 0. -/
theorem time_from_chord (step : ∀ i, x' i - x i = dt • midVelocity v v' i)
    (ht : 0 ≤ dt) (hb : 0 < rms (midVelocity v v')) :
    dt = rms (fun i => x' i - x i) / rms (midVelocity v v') := by
  rw [eq_div_iff hb.ne', chord_rms step, abs_of_nonneg ht]

/-- Con b = 0 se anulan todos los desplazamientos y cualquier intervalo
satisface la misma ecuación de posición, sin afirmar nada del resto del integrador. -/
theorem zero_speed_step [Nonempty ι]
    (step : ∀ i, x' i - x i = dt • midVelocity v v' i)
    (hb : rms (midVelocity v v') = 0) :
    rms (fun i => x' i - x i) = 0 ∧ x' = x ∧
      ∀ τ : ℝ, ∀ i, x' i - x i = τ • midVelocity v v' i := by
  have hv := (rms_zero_iff _).1 hb
  refine ⟨by rw [chord_rms step, hb, mul_zero], ?_, ?_⟩
  · funext i
    exact sub_eq_zero.mp (by rw [step, hv, smul_zero])
  · intro τ i
    rw [step, hv, smul_zero, smul_zero]

end P15

end Principios
