import Windows
open Finset Filter Okham.Eta Okham.Octahedron
open scoped Topology ComplexConjugate
noncomputable section
namespace Flex
def blend (s : ℂ) (u : ℝ) (i : ℕ) :=
  ((1-u:ℝ):ℂ) * arm s i + (u:ℂ) * arm (1 - conj s) i
def R (s : ℂ) (u : ℝ) (n : ℕ) := (1-u) * radius s n + u * radius (1 - conj s) n
def Fixed (s : ℂ) : Prop := ∀ u : ℝ,
  Tendsto (fun n => ∑ i ∈ range n, blend s u i) atTop (𝓝 0)
def Guide (s : ℂ) : Prop := R s (1/2) 4 = R s (1/2) 2 ^ 2
def Fits (s : ℂ) : Prop := ∃ w : ℂ, ∀ i : ℕ, blend s (1/2) i = arm w i
def Jump (s : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ |axialStep s (2*d) - axialStep s d| < ε

theorem fixed {s : ℂ} (h : Closes s) (h' : Closes (1 - conj s)) : Fixed s := by
  intro u
  simp only [blend, sum_add_distrib, ← mul_sum]
  simpa only [mul_zero,add_zero] using (h.const_mul ((1-u:ℝ):ℂ)).add (h'.const_mul (u:ℂ))

theorem normArm (s : ℂ) (i : ℕ) : ‖arm s i‖ = radius s (i+1) := by
  simp [arm, norm_pow, radius]

theorem normBlend (s : ℂ) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) (i : ℕ) :
    ‖blend s u i‖ = R s u (i+1) := by
  have t : 1 - conj s = s + (z s.re : ℂ) := by
    apply Complex.ext <;> simp [z]
    ring
  let c := ((i:ℝ)+1) ^ (-z s.re)
  have hc : 0 < c := by unfold c; positivity
  have hm : arm (1 - conj s) i = (c:ℂ) * arm s i := by rw [t, arm_shift]
  rw [blend, R, ← normArm, ← normArm, hm, ← mul_assoc, ← add_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hc, abs_of_nonneg (add_nonneg (sub_nonneg.mpr hv) (mul_nonneg hu hc.le))]
  ring

theorem radPos (s : ℂ) {d : ℕ} (h : 0 < d) : 0 < radius s d := by
  rw [radius, Complex.norm_natCast_cpow_of_pos h]
  positivity

theorem radSq (s : ℂ) {d : ℕ} (h : 0 < d) : radius s (d^2) = radius s d ^ 2 := by
  apply Real.log_injOn_pos (radPos s (pow_pos h 2)) (pow_pos (radPos s h) 2)
  change Real.log (radius s (d^2)) = Real.log (radius s d ^ 2)
  rw [radius_log s (pow_pos h 2), Nat.cast_pow, Real.log_pow, Real.log_pow, radius_log s h]
  ring

theorem defect (s : ℂ) (u : ℝ) {d : ℕ} (h : 0 < d) :
    R s u (d^2) - R s u d ^ 2 =
    u * (1-u) * (radius s d - radius (1 - conj s) d)^2 := by
  rw [R, R, radSq _ h, radSq _ h]
  ring
theorem guideOfFits {s : ℂ} (h : Fits s) : Guide s := by
  obtain ⟨w, hw⟩ := h
  have e (i : ℕ) : R s (1/2) (i+1) = radius w (i+1) := by
    rw [← normBlend s (1/2) (by norm_num) (by norm_num), hw, normArm]
  exact (e 3).trans ((radSq w (show 0 < 2 by decide)).trans (congrArg (· ^ 2) (e 1).symm))

theorem axisOfGuide {s : ℂ} (h : Guide s) : s.re = 1/2 := by
  have e := defect s (1/2) (show 0 < 2 by decide)
  unfold Guide at h
  rw [show (2:ℕ)^2 = 4 by decide, h, sub_self] at e
  have r : radius s 2 = radius (1 - conj s) 2 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have hrs := congrArg Real.log r
  rw [radius_log _ (by decide), radius_log _ (by decide), Complex.sub_re, Complex.one_re,
    Complex.conj_re] at hrs
  have hp : Real.log ((2:ℕ):ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  linarith [mul_right_cancel₀ hp hrs]

theorem uniformAtAxis {s : ℂ} (h : s.re = 1/2) : UniformEnergy s :=
  (uniform_energy_iff s).mpr h

theorem guideOfUniform {s : ℂ} (h : UniformEnergy s) : Guide s := by
  have hr := (uniform_energy_iff s).mp h
  have he : 1 - conj s = s := by
    apply Complex.ext <;> simp [hr]; norm_num
  have e := defect s (1/2) (show 0 < 2 by decide)
  rw [he, sub_self] at e
  unfold Guide
  exact sub_eq_zero.mp (by simpa using e)

theorem jumpFormula (s : ℂ) {d : ℕ} (hd : 0 < d) :
    axialStep s (2*d) - axialStep s d = (s.re-1/2) * Real.log 2 := by
  unfold axialStep
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
  ring

theorem axisOfJump {s : ℂ} (h : Jump s) : s.re = 1/2 := by
  by_contra hn
  have hpos := abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr hn)
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')
  obtain ⟨d,hd,hlt⟩ := h _ hpos
  rw [jumpFormula s hd] at hlt
  exact (lt_irrefl _ hlt)

end Flex

namespace Flex
theorem product (s : ℂ) {d : ℕ} (h : 0 < d) :
    radius s d * radius (1 - conj s) d = (d:ℝ)⁻¹ := by
  have hp : (0:ℝ) < d := by exact_mod_cast h
  have h1 := mul_pos (radPos s h) (radPos (1 - conj s) h)
  apply Real.log_injOn_pos h1 (inv_pos.mpr hp)
  change Real.log (radius s d * radius (1 - conj s) d) = Real.log (d:ℝ)⁻¹
  rw [Real.log_mul (radPos s h).ne' (radPos _ h).ne', Real.log_inv, radius_log _ h,
      radius_log _ h, Complex.sub_re, Complex.one_re, Complex.conj_re]
  ring

theorem cost (s : ℂ) {d : ℕ} (h : 0 < d) :
    scaleEnergy s d = (806/9) * (1 + 2 * d * (R s (1/2) (d^2) - R s (1/2) d ^ 2)) := by
  have hp : (0:ℝ) < d := by exact_mod_cast h
  have hh : (d:ℝ) * (radius s d * radius (1 - conj s) d) = 1 := by
    rw [product s h, mul_inv_cancel₀ hp.ne']
  rw [defect _ _ h, scaleEnergy]
  congr 1
  linarith only [hh]

theorem guideIff (s : ℂ) : Guide s ↔ UniformEnergy s :=
  ⟨fun h => uniformAtAxis (axisOfGuide h), guideOfUniform⟩

theorem axisFits {s : ℂ} (h : s.re = 1/2) : Fits s := by
  have he : 1 - conj s = s := by
    apply Complex.ext <;> simp [h]; norm_num
  refine ⟨s, fun i => ?_⟩
  rw [blend, he, ← add_mul, ← Complex.ofReal_add]
  simp

theorem smallStep (s : ℂ) :
    Tendsto (fun n : ℕ => axialStep s (n+2) - axialStep s (n+1)) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hlog := (Real.continuousAt_log (show (1:ℝ)+0 ≠ 0 by norm_num)).tendsto.comp ht
  have hlim := hlog.const_mul (s.re-1/2)
  rw [add_zero, Real.log_one, mul_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply, axialStep]
  push_cast
  have he : 1 + 1 / ((n:ℝ)+1) = ((n:ℝ)+2) / ((n:ℝ)+1) := by
    field_simp
    ring
  rw [he, Real.log_div (by positivity) (by positivity)]
  ring
end Flex
