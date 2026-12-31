import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A balanced interferometer with phase difference κ E ℓ / (ℏ c).
The phase law, port amplitudes and Born readout are physical inputs.
E is the energy of one incident probe. The formulas impose no equality
between this resource and the energy absorbed by the detector.
The repeated test assumes independent trials, identical preparation and
a perfectly dark reference. Its energy cap, when used, applies per trial. -/
noncomputable section
namespace PhaseResolution
open Real

def phase (κ E ℓ ℏ c : ℝ) : ℝ := κ * E * ℓ / (ℏ * c)
def dark (θ : ℝ) : ℝ := (1 - cos θ) / 2
def threshold (p : ℝ) : ℝ := arccos (1-2*p)
def cost (κ p ℏ c : ℝ) : ℝ := threshold p * (ℏ*c) / κ

/-- Squared modulus of the difference port (1 - exp(i θ))/2. -/
theorem amplitude (θ : ℝ) :
    ((1-cos θ)/2)^2 + (-sin θ/2)^2 = dark θ := by
  unfold dark
  nlinarith [sin_sq_add_cos_sq θ]

theorem probability (θ : ℝ) : 0 ≤ dark θ ∧ dark θ ≤ 1 := by
  unfold dark
  constructor <;> linarith [cos_le_one θ, neg_one_le_cos θ]

theorem reference : dark 0 = 0 := by simp [dark]

theorem full : dark π = 1 ∧ threshold 1 = π := by
  norm_num [dark,threshold,cos_pi,arccos_neg_one]

theorem half : threshold (1/2) = π/2 := by norm_num [threshold,arccos_zero]

theorem aliasing : π < 2*π ∧ dark (2*π) = 0 := by
  constructor
  · linarith [pi_pos]
  · simp [dark,cos_two_pi]

variable {p θ κ E ℓ ℏ c : ℝ}

theorem threshold_pos (hp : 0 < p) : 0 < threshold p :=
  arccos_pos.mpr (by linarith)

theorem angle_exact (hp : 0 < p) (hu : p ≤ 1) : dark (threshold p) = p := by
  unfold dark threshold
  rw [cos_arccos (by linarith) (by linarith)]
  ring

theorem first_fringe (hp : 0 < p) (hu : p ≤ 1) (hθ : 0 ≤ θ) (hm : θ ≤ π) :
    p ≤ dark θ ↔ threshold p ≤ θ := by
  have inv := strictAntiOn_cos.le_iff_ge (Set.mem_Icc.mpr ⟨hθ,hm⟩)
    (Set.mem_Icc.mpr ⟨(threshold_pos hp).le, arccos_le_pi _⟩)
  rw [← inv]
  have h := angle_exact hp hu
  unfold dark at h ⊢
  constructor <;> intro <;> linarith

theorem angle_bound (hp : 0 < p) (hθ : 0 ≤ θ) (hit : p ≤ dark θ) :
    threshold p ≤ θ := by
  rcases le_total θ π with h|h
  · exact (first_fringe hp (hit.trans (probability _).2) hθ h).mp hit
  · exact (arccos_le_pi _).trans h

theorem phase_iff_cost (hk : 0 < κ) (hh : 0 < ℏ) (hc : 0 < c) :
    threshold p ≤ phase κ E ℓ ℏ c ↔ cost κ p ℏ c ≤ E * ℓ := by
  unfold phase cost
  rw [le_div_iff₀ (mul_pos hh hc), div_le_iff₀ hk]
  ring_nf

theorem energy_length (hk : 0 < κ) (he : 0 < E) (hl : 0 < ℓ) (hh : 0 < ℏ)
    (hc : 0 < c) (hp : 0 < p) (hit : p ≤ dark (phase κ E ℓ ℏ c)) :
    cost κ p ℏ c ≤ E * ℓ :=
  (phase_iff_cost hk hh hc).mp (angle_bound hp (by unfold phase; positivity) hit)

theorem attained (hk : 0 < κ) (hl : 0 < ℓ) (hh : 0 < ℏ) (hc : 0 < c)
    (hp : 0 < p) (hu : p ≤ 1) :
    0 < cost κ p ℏ c / ℓ ∧
    dark (phase κ (cost κ p ℏ c / ℓ) ℓ ℏ c) = p := by
  constructor
  · have := threshold_pos hp
    unfold cost
    positivity
  · rw [show phase κ (cost κ p ℏ c / ℓ) ℓ ℏ c = threshold p by
          unfold phase cost
          field_simp]
    exact angle_exact hp hu

/-- At least one click in n independent trials with the same phase. -/
def repeated (n : ℕ) (θ : ℝ) : ℝ := 1 - (1 - dark θ)^n

theorem no_false_click (n : ℕ) : repeated n 0 = 0 := by simp [repeated,reference]

theorem repeated_possible (hθ : 0 < θ) (hm : θ ≤ π) (hp : 0 < p) (hu : p < 1) :
    ∃ n : ℕ, 0 < n ∧ p < repeated n θ := by
  have hd : 0 < dark θ := by
    have h := strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨hθ.le,hm⟩) hθ
    rw [cos_zero] at h
    unfold dark
    linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1-p by linarith)
    (show 1-dark θ < 1 by linarith)
  refine ⟨n, Nat.pos_of_ne_zero ?_, ?_⟩
  · intro hn'
    rw [hn',pow_zero] at hn
    linarith
  · unfold repeated
    linarith

theorem repeated_budget (n : ℕ) (hit : p ≤ repeated n θ) :
    4*p ≤ (n:ℝ)*θ^2 := by
  have h := one_add_mul_le_pow (show -2 ≤ -dark θ by linarith [(probability θ).2]) n
  rw [← sub_eq_add_neg] at h
  have he : dark θ = sin (θ/2)^2 := by
    have hcos := cos_two_mul (θ/2)
    rw [show 2*(θ/2) = θ by ring] at hcos
    unfold dark
    linarith [sin_sq_add_cos_sq (θ/2)]
  have hs : dark θ ≤ (θ/2)^2 := by rw [he]; exact sin_sq_le_sq
  unfold repeated at hit
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

variable {γ : ℝ}

/-- If the budget resets between shots, even a strict per-shot energy cap
γℓ permits detection above any target p < 1 at every positive separation.
This does not require that the single-shot success probability be large. -/
theorem arbitrary_separation (hk : 0 < κ) (hl : 0 < ℓ) (hh : 0 < ℏ)
    (hc : 0 < c) (hg : 0 < γ) (hp : 0 < p) (hu : p < 1) :
    ∃ E : ℝ, 0 < E ∧ E < γ*ℓ ∧
      ∃ n : ℕ, 0 < n ∧ p < repeated n (phase κ E ℓ ℏ c) := by
  let E := min (γ*ℓ/2) (π*(ℏ*c)/(κ*ℓ))
  have he : 0 < E := lt_min (by positivity) (by positivity)
  have he' : E < γ*ℓ := (min_le_left _ _).trans_lt (half_lt_self (mul_pos hg hl))
  have hu' : phase κ E ℓ ℏ c ≤ π := by
    apply (div_le_iff₀ (mul_pos hh hc)).mpr
    have le : E ≤ π*(ℏ*c)/(κ*ℓ) := min_le_right _ _
    linarith [(le_div_iff₀ (mul_pos hk hl)).mp le]
  exact ⟨E,he,he',repeated_possible (by unfold phase; positivity) hu' hp hu⟩

/-- Resource bounds for the same repeated test. At a fixed success
probability the shot count is at least proportional to ℓ⁻⁴ and the
cumulative incident energy is at least proportional to ℓ⁻³. -/
theorem resource_cost (n : ℕ) (hk : 0 < κ) (he : 0 < E) (hl : 0 < ℓ) (hh : 0 < ℏ)
    (hc : 0 < c) (cap : E ≤ γ*ℓ) (hit : p ≤ repeated n (phase κ E ℓ ℏ c)) :
    4*p*(ℏ*c)^2 ≤ (n:ℝ)*κ^2*γ^2*ℓ^4 ∧
    4*p*(ℏ*c)^2 ≤ ((n:ℝ)*E)*κ^2*γ*ℓ^3 := by
  have b := repeated_budget n hit
  rw [phase,div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (ℏ*c)^2)] at b
  have fac : 0 ≤ (n:ℝ)*κ^2*ℓ^2 := by positivity
  have hh' : E^2 ≤ (γ*ℓ)^2 := (sq_le_sq₀ he.le (he.le.trans cap)).mpr cap
  constructor
  · linarith [mul_le_mul_of_nonneg_left hh' fac]
  · linarith [mul_le_mul_of_nonneg_left cap (mul_nonneg fac he.le)]

end PhaseResolution
