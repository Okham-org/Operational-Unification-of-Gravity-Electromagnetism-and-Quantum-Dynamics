import RadiationMix

/-! A finite-window diagnostic. Errors are absolute in the local
curvature response. Repeated readings need uniform deterministic bounds.
No assumption of Gaussian noise or independence enters the inequalities. -/
noncomputable section
namespace Precision
open RadiationMix
set_option maxHeartbeats 1500000

structure Approx (H : Mat → ℝ) (x δ τ : ℝ) : Prop where
  mix : ∀ {A B}, Rad A → Rad B → |H (A+B)-(H A+H B)| ≤ δ
  sym : ∀ i s, s^2=1 → |H (beam i s x)-H (beam 0 1 x)| ≤ τ

theorem merge {a b c d e δ ε η : ℝ} (mix : |a - (b+c)| ≤ δ)
    (u : |b-d| ≤ ε) (v : |c-e| ≤ η) : |a-(d+e)| ≤ δ+ε+η := by
  rw [abs_le] at *
  constructor <;> linarith

theorem six_error {H : Mat → ℝ} {D δ τ : ℝ} (hd : 0 ≤ D)
    (h : Approx H (D/6) δ τ) :
    |H (iso D)-6*H (beam 0 1 (D/6))| ≤ 5*δ+6*τ := by
  let y := D/6
  have hy : 0 ≤ y := by unfold y; positivity
  have f (i : Fin 3) : Rad (pair i y) :=
    .mix (.one _ _ _ (by norm_num) hy) (.one _ _ _ (by norm_num) hy)
  have step (i : Fin 3) :
      |H (pair i y)-(H (beam 0 1 y)+H (beam 0 1 y))| ≤ δ+τ+τ :=
    merge (h.mix (.one _ _ _ (by norm_num) hy) (.one _ _ _ (by norm_num) hy))
      (h.sym i 1 (by norm_num)) (h.sym i (-1) (by norm_num))
  have s := merge (h.mix (.mix (f 0) (f 1)) (f 2))
    (merge (h.mix (f 0) (f 1)) (step 0) (step 1)) (step 2)
  rw [← six]
  dsimp [y] at s
  rw [abs_le] at s ⊢
  constructor <;> linarith

/-- Weighted form avoids divisions by small readings. The inequality
also applies at zero power, where it cannot constrain k. -/
theorem diagnostic {H : Mat → ℝ} {D k p x B m γ τ δ ε η : ℝ}
    (hd : 0 < D) (hx : 0 ≤ x) (hb : D/6 ≤ B) (hi : x ≤ B)
    (h : Approx H (D/6) δ τ)
    (fit : |H (iso D)-p*D| ≤ γ) (localFit : |k*x-H (beam 0 1 x)| ≤ η)
    (floor : ∀ t, 0 ≤ t → t ≤ B → m ≤ H (beam 0 1 t))
    (he : 0 ≤ ε) (add : BeamScale.Defect (fun t => H (beam 0 1 t)) B ε) :
    |k-p| *x*D ≤ η*D + 12*ε*max x (D/6) + (5*δ+6*τ+γ)*x := by
  have bend := BeamScale.window he floor add x (D/6) hx (by positivity) hi hb
  have err := six_error hd.le h
  have cal : |6*H (beam 0 1 (D/6))-p*D| ≤ 5*δ+6*τ+γ := by
    rw [abs_le] at err fit ⊢
    constructor <;> linarith
  have u := mul_le_mul_of_nonneg_right localFit hd.le
  have v := mul_le_mul_of_nonneg_right cal hx
  rw [show |k*x-H (beam 0 1 x)| *D = |(k*x-H (beam 0 1 x))*D| by
    rw [abs_mul,abs_of_pos hd]] at u
  rw [show |6*H (beam 0 1 (D/6))-p*D| *x = |(6*H (beam 0 1 (D/6))-p*D)*x| by
    rw [abs_mul,abs_of_nonneg hx]] at v
  rw [show |k-p| *x*D = |(k-p)*x*D| by rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_pos hd]]
  rw [abs_le] at u v bend ⊢
  constructor <;> linarith

end Precision

