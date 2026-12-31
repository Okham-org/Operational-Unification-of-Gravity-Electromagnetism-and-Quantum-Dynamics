import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set Finset
open scoped Topology
noncomputable section
namespace Okham.Eta
def arm (s : ℂ) (i : ℕ) : ℂ := (-1 : ℂ)^i * (((i : ℂ) + 1) ^ (-s))

def pair (n : ℕ) (s : ℂ) : ℂ :=
  ((↑(2 * n + 1 : ℕ) : ℂ) ^ (-s)) - ((↑(2 * n + 2 : ℕ) : ℂ) ^ (-s))

def eta (s : ℂ) : ℂ := ∑' n, pair n s

lemma pair_bound (n : ℕ) {s : ℂ} {a M : ℝ} (ha : 0 < a) (hs : a ≤ s.re)
    (hm : ‖s‖ ≤ M) : ‖pair n s‖ ≤ M * (↑(n + 1 : ℕ) : ℝ) ^ (-a - 1) := by
  let l : ℝ := ↑(2 * n + 1 : ℕ)
  let r : ℝ := ↑(2 * n + 2 : ℕ)
  have hl : 0 < l := by unfold l; positivity
  have hr : r - l = 1 := by unfold r l; push_cast; ring
  have hder : ∀ x ∈ Set.Icc l r, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
      (-s * (x : ℂ) ^ (-s - 1)) (Set.Icc l r) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (hl.trans_le hx.1).ne'
      (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos (ha.trans_le hs)))).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ico l r, ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤
      M * (↑(n + 1 : ℕ) : ℝ) ^ (-a - 1) := by
    intro x hx
    have hnx : (↑(n + 1 : ℕ) : ℝ) ≤ x :=
      le_trans (by unfold l; exact_mod_cast (show n+1 ≤ 2*n+1 by omega)) hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hl.trans_le hx.1),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    apply mul_le_mul hm _ (Real.rpow_nonneg (hl.trans_le hx.1).le _) ((norm_nonneg s).trans hm)
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hnx (by linarith : -s.re - 1 ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n+1 by omega)) (by linarith))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hb r
    (Set.right_mem_Icc.mpr (by linarith : l ≤ r))
  rw [hr, mul_one, norm_sub_rev] at h
  simpa only [pair, r, l, Complex.ofReal_natCast] using h

lemma majorant {a : ℝ} (ha : 0 < a) (M : ℝ) :
    Summable (fun n : ℕ => M * (↑(n + 1 : ℕ) : ℝ) ^ (-a - 1)) :=
  ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-a - 1)) 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))).mul_left M

lemma pair_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun n => pair n s) :=
  (majorant hs ‖s‖).of_norm_bounded (fun n => pair_bound n hs le_rfl le_rfl)

lemma eta_analytic : AnalyticOnNhd ℂ eta {s : ℂ | 0 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  change 0 < s.re at hs
  let U := {z : ℂ | s.re / 2 < z.re} ∩ {z : ℂ | ‖z‖ < ‖s‖ + 1}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hm : s ∈ U := ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hd (n : ℕ) : DifferentiableOn ℂ (pair n) U := by
    intro z _
    unfold pair
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.sub
    · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast
        (show 2*n+1 ≠ 0 by omega)))
    · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast
        (show 2*n+2 ≠ 0 by omega)))
  have ha := half_pos hs
  exact ((Complex.differentiableOn_tsum_of_summable_norm (majorant ha (‖s‖ + 1)) hd ho
    (fun n z hz => pair_bound n ha (le_of_lt hz.1) (le_of_lt hz.2))).differentiableAt
      (ho.mem_nhds hm)).differentiableWithinAt

lemma even_arm (s : ℂ) (n : ℕ) :
    arm s (2*n) = (↑(2*n+1 : ℕ) : ℂ) ^ (-s) := by
  simp [arm, pow_mul]

lemma odd_arm (s : ℂ) (n : ℕ) :
    arm s (2*n+1) = -((↑(2*n+2 : ℕ) : ℂ) ^ (-s)) := by
  rw [arm, pow_succ, pow_mul]
  simp only [neg_sq, one_pow, one_mul, neg_one_mul, ← Nat.cast_add_one]

lemma even_partial (s : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), arm s i = ∑ j ∈ Finset.range n, pair j s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      even_arm, odd_arm, pair]
    ring

lemma even_arm_tends_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n => arm s (2*n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  have ht := (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop.comp h)
  simpa only [even_arm, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _),
    Complex.neg_re, Function.comp_def] using ht

theorem partial_tendsto_eta {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, arm s i) atTop (𝓝 (eta s)) := by
  have he : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (2*n), arm s i)
      atTop (𝓝 (eta s)) := by
    simp_rw [even_partial]
    exact (pair_summable hs).hasSum.tendsto_sum_nat
  have ho : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (2*n+1), arm s i)
      atTop (𝓝 (eta s)) := by
    simp_rw [Finset.sum_range_succ]
    simpa only [add_zero] using he.add (even_arm_tends_zero hs)
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((he.eventually_mem hU).and (ho.eventually_mem hU))
  refine mem_atTop_sets.mpr ⟨2*N, ?_⟩
  intro k hk
  change (∑ i ∈ Finset.range k, arm s i) ∈ U
  have h := hN (k/2) (by omega)
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with hk' | hk'
  · rw [hk']
    exact h.1
  · rw [hk']
    exact h.2

def posTerm (s : ℂ) (i : ℕ) := ((↑i : ℂ) + 1) ^ (-s)
def posSum (s : ℂ) (n : ℕ) := ∑ i ∈ Finset.range n, posTerm s i

lemma pos_even (s : ℂ) (n : ℕ) :
    posTerm s (2*n) = arm s (2*n) := by
  rw [even_arm, posTerm, Nat.cast_add_one]

lemma pos_odd (s : ℂ) (n : ℕ) :
    posTerm s (2*n+1) = (2 : ℂ) ^ (-s) * posTerm s n := by
  have hp := Complex.natCast_mul_cpow 2 ((n : ℂ) + 1) (-s)
  rw [Nat.cast_ofNat] at hp
  unfold posTerm
  rw [← hp]
  congr 1
  push_cast
  ring

lemma even_partial_pos (s : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), arm s i =
      posSum s (2*n) - (2 : ℂ) ^ (1-s) * posSum s n := by
  induction n with
  | zero => simp [posSum]
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : arm s (2*n+1) = -posTerm s (2*n+1) := by
      rw [odd_arm, posTerm, ← Nat.cast_add_one]
    have hpow : (2 : ℂ) ^ (1-s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
    unfold posSum
    rw [Finset.sum_range_succ (posTerm s) (2*n+1), Finset.sum_range_succ (posTerm s) (2*n),
      Finset.sum_range_succ (posTerm s) n, pos_even, hodd, pos_odd, hpow]
    ring

lemma eta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    eta s = (1 - (2 : ℂ) ^ (1-s)) * riemannZeta s := by
  have hζ : Tendsto (posSum s) atTop (𝓝 (riemannZeta s)) := by
    have hu := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℂ) ^ s) 1).2
      (Complex.summable_one_div_nat_cpow.mpr hs)
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    change Tendsto (fun n => ∑ i ∈ Finset.range n, posTerm s i) atTop _
    simpa only [posSum, posTerm, Complex.cpow_neg, Nat.cast_add_one, one_div] using
      hu.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hlim := (partial_tendsto_eta (show 0 < s.re by linarith)).comp h2
  simp only [Function.comp_def, even_partial_pos] at hlim
  rw [sub_mul, one_mul]
  exact tendsto_nhds_unique hlim ((hζ.comp h2).sub (hζ.const_mul _))

lemma remove_pole (s : ℂ) (hne : s ≠ 1) :
    (s - 1) * ((1 - (2 : ℂ) ^ (1-s)) * riemannZeta s) =
      (1 - (2 : ℂ) ^ (1-s)) * riemannZeta₁ s := by
  rw [riemannZeta_eq_inv_sub_mul hne, mul_left_comm, ← mul_assoc (s - 1),
    mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]

theorem eta_eq {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    eta s = (1 - (2 : ℂ) ^ (1-s)) * riemannZeta s := by
  have ha : AnalyticOnNhd ℂ (fun z => (z - 1) * eta z) {z : ℂ | 0 < z.re} :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul eta_analytic
  have hb : AnalyticOnNhd ℂ (fun z => (1 - (2 : ℂ) ^ (1-z)) * riemannZeta₁ z)
      {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z _
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul _ (differentiable_riemannZeta₁ z)
    apply DifferentiableAt.sub (differentiableAt_const _)
    exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
      (Or.inl (by norm_num))
  have he : (fun z => (z - 1) * eta z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z => (1 - (2 : ℂ) ^ (1-z)) * riemannZeta₁ z) := by
    have hu : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hu.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    change 1 < z.re at hz
    rw [eta_eq_of_one_lt_re hz, remove_pole z (by rintro rfl; simp at hz)]
  have hid := ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num) he
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [remove_pole s hne]
  exact hid hs

theorem partial_tendsto_zeta {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, arm s i) atTop
      (𝓝 ((1 - (2 : ℂ) ^ (1-s)) * riemannZeta s)) := by
  rw [← eta_eq hs hne]
  exact partial_tendsto_eta hs

theorem partial_tendsto_zero {s : ℂ} (hs : 0 < s.re) (hr : s.re < 1)
    (hz : riemannZeta s = 0) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, arm s i) atTop (𝓝 0) := by
  have hne : s ≠ 1 := by rintro rfl; simp at hr
  simpa only [hz, mul_zero] using partial_tendsto_zeta hs hne

#print axioms pair_bound
#print axioms majorant
#print axioms pair_summable
#print axioms eta_analytic
#print axioms even_arm
#print axioms odd_arm
#print axioms even_partial
#print axioms even_arm_tends_zero
#print axioms partial_tendsto_eta
#print axioms pos_even
#print axioms pos_odd
#print axioms even_partial_pos
#print axioms eta_eq_of_one_lt_re
#print axioms remove_pole
#print axioms eta_eq
#print axioms partial_tendsto_zeta
#print axioms partial_tendsto_zero

end Okham.Eta
