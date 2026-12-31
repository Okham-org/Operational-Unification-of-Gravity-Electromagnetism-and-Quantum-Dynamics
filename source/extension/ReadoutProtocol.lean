import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Quadrature recovery with a common, possibly lossy phase reference.
    The two port counts are joint probabilities, per incident trial.
    The reference and signal must share the same complex transfer coefficient. -/
noncomputable section
namespace ReadoutProtocol
open Filter Topology

def bright (s c : ℝ) := (s+c)/2
def dark (s c : ℝ) := (s-c)/2
def total (x y u v : ℝ) := (x^2+y^2+u^2+v^2)/2
def target (x y u v : ℝ) := ((x-u)^2+(y-v)^2)/4
def solve (s a b c d : ℝ) :=
  (s - (a*c + b*d)/(a^2+b^2))/2

theorem ports (s c : ℝ) :
    bright s c + dark s c = s ∧ bright s c - dark s c = c := by
  unfold bright dark
  constructor <;> ring

theorem ideal (x y u v : ℝ) :
    dark (total x y u v) (x*u+y*v) = target x y u v := by
  unfold dark total target
  ring

theorem invert (s a b r i : ℝ) (h : a^2+b^2 ≠ 0) :
    solve s a b (a*r-b*i) (a*i+b*r) = dark s r := by
  unfold solve dark
  rw [show a*(a*r-b*i)+b*(a*i+b*r)=(a^2+b^2)*r by ring,mul_div_cancel_left₀ _ h]

theorem calibrated (x y u v a b : ℝ) (h : a^2+b^2 ≠ 0) :
    solve (total x y u v) a b (a*(x*u+y*v)-b*(x*v-y*u))
      (a*(x*v-y*u)+b*(x*u+y*v)) = target x y u v := by
  rw [invert _ _ _ _ _ h,ideal]

theorem zero_contrast :
    total 1 0 1 0 = total 0 1 0 (-1) ∧ target 1 0 1 0 ≠ target 0 1 0 (-1) := by
  norm_num [total,target]

theorem residual (s a b c d r e : ℝ) (h : a^2+b^2 ≠ 0) :
    solve (s+e) a b c d - dark s r =
      (e - (a*c+b*d-(a^2+b^2)*r)/(a^2+b^2))/2 := by
  unfold solve dark
  field_simp
  ring

theorem tolerance (s a b c d r e ε : ℝ) (h : 0 < a^2+b^2)
    (he : |e| ≤ ε) (hproj : |a*c+b*d-(a^2+b^2)*r| ≤ (a^2+b^2)*ε) :
    |solve (s+e) a b c d - dark s r| ≤ ε := by
  rw [residual _ _ _ _ _ _ _ h.ne']
  have hp : |(a*c+b*d-(a^2+b^2)*r)/(a^2+b^2)| ≤ ε := by
    rw [abs_div,abs_of_pos h]
    exact (div_le_iff₀ h).mpr (by rwa [mul_comm ε])
  obtain ⟨hl,hu⟩ := abs_le.mp he
  obtain ⟨h1,h2⟩ := abs_le.mp hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem preserve {P Y : ℝ → ℝ} {J : ℝ}
    (model : Tendsto (fun t => P t/t^6) (𝓝[>] 0) (𝓝 J))
    (accuracy : Tendsto (fun t => (Y t-P t)/t^6) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => Y t/t^6) (𝓝[>] 0) (𝓝 J) := by
  have h := model.add accuracy
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by simp [sub_div]

-- A matched scalar contamination can change the leading coefficient.
theorem contamination {P : ℝ → ℝ} {J : ℝ} (k : ℝ)
    (model : Tendsto (fun t => P t/t^6) (𝓝[>] 0) (𝓝 J)) :
    Tendsto (fun t => (P t + k*t^6)/t^6) (𝓝[>] 0) (𝓝 (J+k)) := by
  apply (model.add_const k).congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from eventually_mem_nhdsWithin] with t ht
  simp only [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 6 ht.ne')]

-- Zero events in N independent, identically prepared ideal trials.
theorem zero_count (p : ℝ) (_hp : 0 ≤ p) (h : p ≤ 1) (N : ℕ) :
    1 - N*p ≤ (1-p)^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hl := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h)
    nlinarith [mul_nonneg hn (sq_nonneg p)]
end ReadoutProtocol
