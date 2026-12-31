import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two internally uniform rings with stationary linear leaks into one
bath. Temperatures denote rises above the bath. P,Q are deposited powers
in the same units, not incident optical powers. One reciprocal contact
is an additional law. The optical coefficients need not be known. -/

noncomputable section
namespace ReciprocalHeat

def Balance (K L H x y P Q : ℝ) : Prop :=
  K*x + H*(x-y) = P ∧ L*y + H*(y-x) = Q

def det (K L H : ℝ) : ℝ := K*L + H*(K+L)

theorem total {K L H x y P Q : ℝ} (h : Balance K L H x y P Q) :
    K*x + L*y = P+Q := by
  linear_combination h.1 + h.2

theorem det_pos {K L H : ℝ} (hk : 0 < K) (hl : 0 < L) (hh : 0 ≤ H) :
    0 < det K L H := by unfold det; positivity

theorem inverse {K L H x y P Q : ℝ} (h : Balance K L H x y P Q) :
    det K L H * x = (L+H)*P + H*Q ∧ det K L H * y = H*P + (K+H)*Q := by
  unfold det
  constructor
  · linear_combination (L+H)*h.1 + H*h.2
  · linear_combination H*h.1 + (K+H)*h.2

theorem solution {K L H : ℝ} (hk : 0 < K) (hl : 0 < L) (hh : 0 ≤ H) (P Q : ℝ) :
    Balance K L H (((L+H)*P + H*Q) / det K L H)
      ((H*P + (K+H)*Q) / det K L H) P Q := by
  have hd := (det_pos hk hl hh).ne'
  constructor <;> field_simp <;> unfold det <;> ring

theorem rank_identity {K L H x y u v P Q R S : ℝ}
    (h : Balance K L H x y P Q) (g : Balance K L H u v R S) :
    P*S-R*Q = det K L H * (x*v-u*y) := by
  rw [← h.1, ← h.2, ← g.1, ← g.2]
  unfold det
  ring

/-- Two independent columns determine a linear form. -/
theorem row {a b x y u v : ℝ} (hd : x*v-u*y ≠ 0)
    (h : a*x+b*y=0) (g : a*u+b*v=0) : a = 0 ∧ b = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show a*(x*v-u*y) = 0 by
      linear_combination v*h-y*g)).resolve_right hd
  · apply (mul_eq_zero.mp (show b*(x*v-u*y) = 0 by
      linear_combination x*g-u*h)).resolve_right hd

/-- At fixed deposited powers, reciprocity ties two putative temperature
rescalings together. Distinct non-proportional preparations are required. -/
theorem rigid {K L H K' L' H' a b x y u v P Q R S : ℝ}
    (hh : H ≠ 0) (hd : P*S-R*Q ≠ 0)
    (h : Balance K L H x y P Q) (g : Balance K L H u v R S)
    (h' : Balance K' L' H' (a*x) (b*y) P Q)
    (g' : Balance K' L' H' (a*u) (b*v) R S) :
    a = b ∧ a*K' = K ∧ a*L' = L ∧ a*H' = H := by
  rw [rank_identity h g] at hd
  have hr := right_ne_zero_of_mul hd
  obtain ⟨i,j⟩ := row (a := a*(K'+H')-(K+H)) (b := H-b*H') hr
    (by linear_combination h'.1-h.1) (by linear_combination g'.1-g.1)
  obtain ⟨k,l⟩ := row (a := H-a*H') (b := b*(L'+H')-(L+H)) hr
    (by linear_combination h'.2-h.2) (by linear_combination g'.2-g.2)
  have hn : H' ≠ 0 := by intro hz; rw [hz,mul_zero,sub_zero] at k; contradiction
  have he : a=b := mul_right_cancel₀ hn (by linarith only [j,k])
  rw [← he] at l
  exact ⟨he,by linarith only [i,k],by linarith only [k,l],by linarith only [k]⟩

theorem common {K L H x y P Q t : ℝ}
    (ht : 0 < t) (h : Balance K L H x y P Q) :
    Balance (K/t) (L/t) (H/t) (t*x) (t*y) P Q := by
  constructor
  · rw [← h.1]; field_simp
  · rw [← h.2]; field_simp

/-- Removing the contact restores independent scales. -/
theorem uncoupled {K L x y P Q a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Balance K L 0 x y P Q) :
    Balance (K/a) (L/b) 0 (a*x) (b*y) P Q := by
  simp only [Balance,zero_mul,add_zero] at h ⊢
  rw [← h.1,← h.2]
  constructor <;> field_simp

theorem one_column :
    Balance 2 2 1 2 1 5 1 ∧ Balance 1 3 1 3 1 5 1 ∧
    (3:ℝ)*2 = 2*3 ∧ (2:ℝ)/1 ≠ 3/1 := by norm_num [Balance]

/-- If the second deposited power may change by a factor of two, even
arbitrarily many input settings need not identify the relative scale. -/
theorem unknown_absorption {x y P Q : ℝ} (h : Balance 3 3 1 x y P Q) :
    Balance 1 7 1 (2*x) y P (2*Q) := by
  constructor
  · linear_combination h.1
  · linear_combination 2*h.2

/-- Exact calibration from two optical amplitudes per preparation. Here
U = γ*x and V = δ*y are the square roots of recovered detunings, not the
raw transmitted power fractions. The signs are fixed by nonnegative rises. -/
theorem readout_ratio {K L H x y u v P Q R S γ δ : ℝ}
    (hk : 0 < K) (hl : 0 < L) (hh : 0 < H) (hd : P*S-R*Q ≠ 0)
    (hδ : 0 < δ) (h : Balance K L H x y P Q) (g : Balance K L H u v R S) :
    let U₁ := γ*x
    let V₁ := δ*y
    let U₂ := γ*u
    let V₂ := δ*v
    S*V₁-Q*V₂ ≠ 0 ∧ (P*U₂-R*U₁)/(S*V₁-Q*V₂) = γ/δ := by
  dsimp only
  have detd := (det_pos hk hl hh.le).ne'
  obtain ⟨i,j⟩ := inverse h
  obtain ⟨k,l⟩ := inverse g
  have hv : det K L H * (S*(δ*y)-Q*(δ*v)) = δ*H*(P*S-R*Q) := by
    linear_combination δ*S*j-δ*Q*l
  have hu : det K L H * (P*(γ*u)-R*(γ*x)) = γ*H*(P*S-R*Q) := by
    linear_combination γ*P*k-γ*R*i
  have nh : S*(δ*y)-Q*(δ*v) ≠ 0 :=
    right_ne_zero_of_mul (hv.symm ▸ (mul_ne_zero (mul_ne_zero hδ.ne' hh.ne') hd))
  refine ⟨nh, (div_eq_div_iff nh hδ.ne').mpr ?_⟩
  apply mul_left_cancel₀ detd
  linear_combination δ*hu - γ*hv

theorem square_readout {β x : ℝ} (hb : 0 ≤ β) (hx : 0 ≤ x) :
    Real.sqrt (β*x^2) = Real.sqrt β * x := by
  rw [Real.sqrt_mul hb,Real.sqrt_sq hx]

/-- Four conductance-to-sensitivity ratios follow by inverting the measured
columns. The first two use conservation of total deposited power. -/
theorem identification {K L H x y u v P Q R S γ δ : ℝ}
    (hd : P*S-R*Q ≠ 0) (hγ : 0 < γ) (hδ : 0 < δ)
    (h : Balance K L H x y P Q) (g : Balance K L H u v R S) :
    let U₁ := γ*x
    let V₁ := δ*y
    let U₂ := γ*u
    let V₂ := δ*v
    let J := U₁*V₂-U₂*V₁
    J ≠ 0 ∧
    ((P+Q)*V₂-(R+S)*V₁)/J = K/γ ∧
    (U₁*(R+S)-U₂*(P+Q))/J = L/δ ∧
    (S*V₁-Q*V₂)/J = H/γ ∧
    (P*U₂-R*U₁)/J = H/δ := by
  dsimp only
  rw [rank_identity h g] at hd
  have hj : γ*x*(δ*v)-γ*u*(δ*y) ≠ 0 := by
    rw [show γ*x*(δ*v)-γ*u*(δ*y) = γ*δ*(x*v-u*y) by ring]
    exact mul_ne_zero (mul_ne_zero hγ.ne' hδ.ne') (right_ne_zero_of_mul hd)
  refine ⟨hj, (div_eq_div_iff hj hγ.ne').mpr ?_, (div_eq_div_iff hj hδ.ne').mpr ?_,
    (div_eq_div_iff hj hγ.ne').mpr ?_, (div_eq_div_iff hj hδ.ne').mpr ?_⟩
  · rw [← h.1, ← h.2, ← g.1, ← g.2]; ring
  · rw [← h.1, ← h.2, ← g.1, ← g.2]; ring
  · rw [← h.2, ← g.2]; ring
  · rw [← h.1, ← g.1]; ring

/-- Recover both positive optical sensitivities, and hence both thermal
scales, if the contact conductance is independently known. -/
theorem calibration {H γ δ : ℝ} (hh : H ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    H/(H/γ) = γ ∧ H/(H/δ) = δ := by constructor <;> field_simp

/-- A and B here are independently supplied fractions converting incident
power to heat at cold resonance. The leak-only conversion coefficients
g₁ = A/K, g₂ = B/L are those of the isolated rings. -/
theorem conversion_ratio {K L H γ δ A B : ℝ}
    (hk : 0 < K) (hl : 0 < L) (hh : 0 < H)
    (hγ : 0 < γ) (hδ : 0 < δ) (hb : 0 < B) :
    (A/K)/(B/L) = (A/B)*((L/δ)/(K/γ))*((H/γ)/(H/δ)) := by
  field_simp

end ReciprocalHeat
