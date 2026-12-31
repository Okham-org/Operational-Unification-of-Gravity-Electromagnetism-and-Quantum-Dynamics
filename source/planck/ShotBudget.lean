import PhaseResolution

/-! Sufficient integer budgets for the repeated dark-port test.
The detector has no false clicks, successive probes have independent
outcomes, and the same phase is restored before each shot. -/
noncomputable section
namespace ShotBudget
open Real PhaseResolution

variable {θ p : ℝ}

theorem jordan (ht : 0 ≤ θ) (hm : θ ≤ π) : (θ/π)^2 ≤ dark θ := by
  have he : dark θ = sin (θ/2)^2 := by
    have hcos := cos_two_mul (θ/2)
    rw [show 2*(θ/2) = θ by ring] at hcos
    unfold dark
    linarith [sin_sq_add_cos_sq (θ/2)]
  have hs : θ/π ≤ sin (θ/2) := by
    have hb := mul_le_sin (show 0 ≤ θ/2 by linarith) (by linarith)
    rw [show 2/π*(θ/2) = θ/π by ring] at hb
    exact hb
  rw [he]
  exact pow_le_pow_left₀ (by positivity) hs 2

theorem repeated_lower (θ : ℝ) (n : ℕ) :
    (n:ℝ) * dark θ / (1 + (n:ℝ) * dark θ) ≤ repeated n θ := by
  obtain ⟨hl,hu⟩ := probability θ
  have hk : 0 ≤ 1 - dark θ := sub_nonneg.mpr hu
  have aux : (1 - dark θ)^n * (1 + (n:ℝ)*dark θ) ≤ 1 := by
    calc
      _ ≤ (1-dark θ)^n * (1+dark θ)^n :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg hk n)
      _ = ((1-dark θ)*(1+dark θ))^n := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hk (by positivity)) (by nlinarith [sq_nonneg (dark θ)])
  apply (div_le_iff₀ (by positivity : 0 < 1+(n:ℝ)*dark θ)).mpr
  unfold repeated
  linarith

def budget (θ p : ℝ) : ℕ := ⌈(π/θ)^2*p/(1-p)⌉₊

theorem sufficient (ht : 0 < θ) (hm : θ ≤ π) (hp : 0 < p) (hu : p < 1)
    (n : ℕ) (hn : budget θ p ≤ n) : p ≤ repeated n θ := by
  have hd := (probability θ).1
  have hm' := sub_pos.mpr hu
  have hc : (π/θ)^2*p/(1-p) ≤ (n:ℝ) := Nat.ceil_le.mp hn
  have h₁ : p/(1-p) ≤ (n:ℝ)*dark θ := by
    calc
      _ = (π/θ)^2*p/(1-p) * (θ/π)^2 := by field_simp
      _ ≤ (n:ℝ)*(θ/π)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (jordan ht.le hm) (by positivity)
  apply le_trans _ (repeated_lower θ n)
  apply (le_div_iff₀ (by positivity : 0 < 1+(n:ℝ)*dark θ)).mpr
  linarith [(div_le_iff₀ hm').mp h₁]

theorem ceiling (ht : 0 < θ) (hp : 0 < p) (hu : p < 1) :
    0 < budget θ p ∧ (budget θ p : ℝ) < (π/θ)^2*p/(1-p)+1 := by
  have hm := sub_pos.mpr hu
  unfold budget
  exact ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_lt_add_one (by positivity)⟩

/-- For E = γ ℓ / 2 the input term in the ceiling equals prefactor / ℓ^4. -/
def prefactor (κ γ ℏ c p : ℝ) : ℝ := (2*π*(ℏ*c)/(κ*γ))^2*p/(1-p)

theorem at_half_cap {κ γ ℏ c ℓ : ℝ}
    (hk : 0 < κ) (hg : 0 < γ) (hh : 0 < ℏ) (hc : 0 < c) (hl : 0 < ℓ)
    (hp : 0 < p) (hu : p < 1) (hm : phase κ (γ*ℓ/2) ℓ ℏ c ≤ π) :
    let E := γ*ℓ/2
    let θ := phase κ E ℓ ℏ c
    let n := budget θ p
    0 < E ∧ E < γ*ℓ ∧ 0 < n ∧ p ≤ repeated n θ ∧
      (n:ℝ)*ℓ^4 < prefactor κ γ ℏ c p + ℓ^4 ∧
      (n:ℝ)*E*ℓ^3 < (γ/2)*(prefactor κ γ ℏ c p + ℓ^4) := by
  let E := γ*ℓ/2
  let θ := phase κ E ℓ ℏ c
  let n := budget θ p
  have he : 0 < E := by unfold E; positivity
  have ht : 0 < θ := by unfold θ phase; positivity
  obtain ⟨hn,hb⟩ := ceiling ht hp hu
  have need : (n:ℝ)*ℓ^4 < prefactor κ γ ℏ c p + ℓ^4 := by
    calc
      _ < ((π/θ)^2*p/(1-p)+1)*ℓ^4 :=
        mul_lt_mul_of_pos_right hb (by positivity)
      _ = _ := by
        have := sub_pos.mpr hu
        unfold prefactor θ phase E
        field_simp
  refine ⟨he,half_lt_self (mul_pos hg hl),hn,sufficient ht hm hp hu n le_rfl,need,?_⟩
  calc
    (n:ℝ)*E*ℓ^3 = (γ/2)*((n:ℝ)*ℓ^4) := by unfold E; ring
    _ < _ := mul_lt_mul_of_pos_left need (by positivity)

end ShotBudget
