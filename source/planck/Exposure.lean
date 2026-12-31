import PhaseResolution

/-! A sequence of independent probes with possibly unequal energies.
The success event is at least one click, with zero false positives at
the reference. Total exposure is the sum of incident energies. -/
noncomputable section
namespace Exposure
open PhaseResolution

def anyClick (κ ℓ h c : ℝ) : List ℝ → ℝ
  | [] => 0
  | E::es => let q := dark (phase κ E ℓ h c)
             q + (1-q)*anyClick κ ℓ h c es

theorem prob (κ ℓ h c : ℝ) (es : List ℝ) :
    0 ≤ anyClick κ ℓ h c es ∧ anyClick κ ℓ h c es ≤ 1 := by
  induction es with
  | nil => simp [anyClick]
  | cons E es ih =>
    obtain ⟨hl,hu⟩ := probability (phase κ E ℓ h c)
    refine ⟨add_nonneg hl (mul_nonneg (sub_nonneg.mpr hu) ih.1),?_⟩
    rw [anyClick]
    linarith [mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hu)]

variable {κ ℓ h c γ G f b p : ℝ}

theorem one (hk : 0 < κ) (hl : 0 < ℓ) (hh : 0 < h) (hc : 0 < c)
    {E : ℝ} (he : 0 < E) (cap : E < γ*ℓ) :
    4*dark (phase κ E ℓ h c)*(h*c)^2 < E*κ^2*γ*ℓ^3 := by
  have t := (resource_cost 1 hk he hl hh hc (le_refl E |>.trans
    (show E ≤ (E/ℓ)*ℓ by rw [div_mul_cancel₀ _ hl.ne']))
    (p:=dark (phase κ E ℓ h c)) (by simp [repeated])).2
  push_cast at t
  apply lt_of_le_of_lt t
  have r : E/ℓ < γ := (div_lt_iff₀ hl).mpr cap
  rw [one_mul]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left r (by positivity)) (by positivity)

theorem heterogeneous (hk : 0 < κ) (hl : 0 < ℓ) (hh : 0 < h) (hc : 0 < c)
    (es : List ℝ) (bounds : ∀ E ∈ es, 0 < E ∧ E < γ*ℓ) (ne : es ≠ []) :
    4*anyClick κ ℓ h c es*(h*c)^2 < es.sum*κ^2*γ*ℓ^3 := by
  induction es with
  | nil => contradiction
  | cons E es ih =>
    obtain ⟨he,hcap⟩ := bounds E (by simp)
    have h1 := one hk hl hh hc he hcap
    have h2 : 4*anyClick κ ℓ h c es*(h*c)^2 ≤ es.sum*κ^2*γ*ℓ^3 := by
      by_cases h0 : es = []
      · simp [h0, anyClick]
      · exact (ih (fun e hmem => bounds e (List.mem_cons_of_mem _ hmem)) h0).le
    have h3 := mul_nonneg (mul_nonneg (probability (phase κ E ℓ h c)).1
      (prob κ ℓ h c es).1) (sq_nonneg (h*c))
    rw [anyClick,List.sum_cons]
    linarith

theorem cubic (hk : 0 < κ) (hl : 0 < ℓ) (hh : 0 < h) (hc : 0 < c)
    (hG : 0 < G) (hf : 0 < f) (hp : 0 < p) (es : List ℝ)
    (bounds : ∀ E ∈ es, 0 < E ∧ 2*G*f*E < c^4*b*ℓ)
    (hit : p ≤ anyClick κ ℓ h c es) :
    8*p*f*h^2*G < b*κ^2*c^2*ℓ^3*es.sum := by
  have ne : es ≠ [] := by rintro rfl; exact (not_le.mpr hp) hit
  have cap : ∀ E ∈ es, 0 < E ∧ E < c^4*b/(2*G*f)*ℓ := by
    intro E hm
    refine ⟨(bounds E hm).1,?_⟩
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < 2*G*f),mul_comm]
    exact (bounds E hm).2
  have a := heterogeneous hk hl hh hc es cap ne
  have z := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hit (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg (h*c))) a
  field_simp at z
  linarith

end Exposure
