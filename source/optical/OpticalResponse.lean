import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Stationary, separately pumped preparations, read with a weak probe.
The steady ring response formulas are physical inputs. The first pair
of identities uses the pass and drop formulas of Bogaerts et al., §2.2,
Eqs. (5) and (6). The paths are from Liu et al., Fig. 1. We do not derive
the absorbed power, phase response, or simultaneous-input dynamics.
-/
noncomputable section

namespace RelationalOptics

/-- Power in the through port, with cold-resonance floor e. -/
def pass (e z : ℝ) : ℝ := (e + z) / (1 + z)

/-- Power in the drop port divided by its own cold-resonance peak. -/
def peak (z : ℝ) : ℝ := 1 / (1 + z)

/-- r is the round-trip amplitude factor, c the cosine of the phase. -/
def detuning (r c : ℝ) : ℝ := 2 * r * (1 - c) / (1 - r)^2

/-- x is the entrance self-coupling amplitude and y the other amplitude
times the internal attenuation. The denominator is common to both lines. -/
theorem ringLines (x y c n : ℝ) (hr : x*y ≠ 1) :
    (x^2 + y^2 - 2*(x*y)*c) / (1 - 2*(x*y)*c + (x*y)^2) =
      pass ((x-y)^2 / (1-x*y)^2) (detuning (x*y) c) ∧
    n / (1 - 2*(x*y)*c + (x*y)^2) =
      n / (1-x*y)^2 * peak (detuning (x*y) c) := by
  have h : (1-x*y)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hr))
  have hd : 1 + detuning (x*y) c = (1 - 2*(x*y)*c + (x*y)^2) / (1-x*y)^2 := by
    unfold detuning
    field_simp
    ring
  have hn : (x-y)^2 / (1-x*y)^2 + detuning (x*y) c =
      (x^2 + y^2 - 2*(x*y)*c) / (1-x*y)^2 := by
    unfold detuning
    field_simp
    ring
  unfold pass peak
  rw [hd, hn, div_div_div_cancel_right₀ h, one_div, ← div_eq_mul_inv,
    div_div_div_cancel_right₀ h]
  exact ⟨rfl,rfl⟩

/-- More deposited energy moves a probe away from cold resonance
on a branch where the cosine decreases as the absorbed energy increases. -/
theorem exchange (r q₁ q₂ : ℝ) (hr : 0 < r) (hr' : r < 1)
    (c : ℝ → ℝ) (branch : ∀ a b, 0 ≤ a → a < b → b ≤ q₂ → c b < c a)
    (hq : 0 ≤ q₁) (hq' : q₁ < q₂) :
    detuning r (c q₁) < detuning r (c q₂) := by
  have hp := sub_pos.mpr hr'
  have hc := branch q₁ q₂ hq hq' le_rfl
  unfold detuning
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (by linarith : 1-c q₁ < 1-c q₂) (by positivity)) (by positivity)

theorem oppositeResponses {e u v : ℝ} (he : e < 1) (hu : 0 ≤ u) (hv : u < v) :
    pass e u < pass e v ∧ peak v < peak u := by
  have h := hu.trans hv.le
  unfold pass peak
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr hv)]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Ratio of through power for a hot ring to that at cold resonance. -/
def gain (e z : ℝ) : ℝ := (e + z) / (e*(1 + z))

theorem gainBounds {e z : ℝ} (he : 0 < e) (he' : e < 1) (hz : 0 < z) :
    1 < gain e z ∧ gain e z < 1/e := by
  unfold gain
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr he') hz]
  · rw [div_lt_div_iff₀ (by positivity) he]
    nlinarith [mul_pos (sub_pos.mpr he') he]

/-- With common reciprocal path factors within each pair, the ideal cold
states at zero detuning and hot states u,v give three power ratios. -/
theorem paths {e₁ e₂ u v : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hu : 0 < u) (hv : 0 < v) :
    peak 0 / peak u = 1 + u ∧
    (pass e₁ u * peak 0) / (pass e₁ 0 * peak v) = gain e₁ u * (1 + v) ∧
    pass e₂ v / pass e₂ 0 = gain e₂ v := by
  unfold pass peak gain
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> simp

theorem signs {e₁ e₂ u v : ℝ} (he₁ : 0 < e₁) (h₁ : e₁ < 1)
    (he₂ : 0 < e₂) (h₂ : e₂ < 1) (hu : 0 < u) (hv : 0 < v) :
    1 < 1 + u ∧ 1 + v < gain e₁ u * (1 + v) ∧
    1 < gain e₂ v ∧ gain e₂ v < 1/e₂ := by
  refine ⟨by linarith,?_,gainBounds he₂ h₂ hv⟩
  exact lt_mul_of_one_lt_left (by positivity) (gainBounds he₁ h₁ hu).1

def requiredFloor (z R : ℝ) : ℝ := z / (R*(1 + z)-1)

theorem floorInverse {z R : ℝ} (hz : 0 < z) (hR : 1 < R) :
    0 < requiredFloor z R ∧ requiredFloor z R < 1 ∧
    gain (requiredFloor z R) z = R := by
  have hg : z < R*(1+z)-1 := by nlinarith
  have hp := hz.trans hg
  have h : 0 < requiredFloor z R := div_pos hz hp
  refine ⟨h,?_,?_⟩
  · unfold requiredFloor
    rw [div_lt_iff₀ hp]
    linarith
  · unfold gain
    rw [div_eq_iff (by positivity)]
    unfold requiredFloor
    field_simp
    ring

/-- For *fixed* u=A-1 and v in (0,B-1), every proposed C>1 is compatible
with the same first two ratios A,B in this effective model. This does not
claim arbitrary floor and detuning values for any fabricated device. -/
theorem anyThird {A B C v : ℝ} (ha : 1 < A) (hv : 0 < v)
    (hb : 1 + v < B) (hc : 1 < C) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ e₁ < 1 ∧ 0 < e₂ ∧ e₂ < 1 ∧
      gain e₁ (A-1) * (1+v) = B ∧ gain e₂ v = C := by
  have hp : 0 < 1 + v := by positivity
  obtain ⟨h₁,h₁',h₁''⟩ := floorInverse (sub_pos.mpr ha)
    (show 1 < B / (1+v) from (lt_div_iff₀ hp).mpr (by linarith))
  obtain ⟨h₂,h₂',h₂''⟩ := floorInverse hv hc
  refine ⟨_,_,h₁,h₁',h₂,h₂',?_,h₂''⟩
  rw [h₁'',div_mul_cancel₀ _ hp.ne']


/-- The first two comparisons and independently calibrated floors suffice
in the ideal preparation model. A quantitative prediction needs these
calibrations and common hot states in the two paths that use each ring. -/
theorem calibratedThird {A B e₁ e₂ u v : ℝ} (he : 0 < e₁) (hu : 0 < u)
    (ha : A = 1 + u) (hb : B = gain e₁ u * (1+v)) :
    gain e₂ (B / gain e₁ (A-1) - 1) = gain e₂ v := by
  have hp : 0 < gain e₁ u := by unfold gain; positivity
  rw [ha,hb,show 1+u-1 = u by ring,mul_div_cancel_left₀ _ hp.ne']
  ring_nf

/-!
One **additional** candidate closure for the feedback, not fitted to data.
In a steady, initially resonant preparation let q ≥ 0 be a thermal loading,
F the unshifted effective pump drive. A linear thermal shift and a local
Lorentzian absorption reduction give q = F / (1 + α q²). The probe line
has its own positive coefficient β. This reduction does not identify a
drive with integrated energy, nor does it cover hysteretic operation.
-/
def drive (α q : ℝ) : ℝ := q * (1 + α * q^2)

theorem driveOrder {α x y : ℝ} (ha : 0 ≤ α) (hx : 0 ≤ x) (hxy : x < y) :
    drive α x < drive α y := by
  have hy : 0 < y := hx.trans_lt hxy
  unfold drive
  exact mul_lt_mul_of_pos_of_nonneg' hxy
    (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le 2) ha) 1)
    (by positivity) hy.le

theorem steadyState {α F : ℝ} (ha : 0 ≤ α) (hf : 0 ≤ F) :
    ∃! q : ℝ, 0 ≤ q ∧ drive α q = F := by
  have h : Continuous (drive α) := by
    unfold drive
    exact continuous_id.mul (continuous_const.add
      (continuous_const.mul (continuous_id.pow 2)))
  have hb : F ∈ Set.Icc (drive α 0) (drive α F) := by
    unfold drive
    constructor
    · simpa only [zero_mul] using hf
    · nlinarith [show 0 ≤ F*(α*F^2) by positivity]
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc hf h.continuousOn hb
  refine ⟨q,⟨hq.1,eq⟩,?_⟩
  intro t ht
  rcases lt_trichotomy t q with hlt | heq | hgt
  · exact False.elim ((driveOrder ha ht.1 hlt).ne (ht.2.trans eq.symm))
  · exact heq
  · exact False.elim ((driveOrder ha hq.1 hgt).ne (eq.trans ht.2.symm))

/-- The direct feed to R2 in preparation 3 beats the minor branch from
input 1 under equal launched P and equal effective coupling g. Both
preparations may heat the ring. The contrasts are not inputs. -/
theorem directBeatsSplit {α β e P g m q₁ q₃ : ℝ}
    (ha : 0 ≤ α) (hb : 0 < β) (he : e < 1)
    (hp : 0 < P) (hg : 0 < g) (hm : m < 1)
    (ht : 0 ≤ q₁) (hs : 0 ≤ q₃)
    (h₁ : drive α q₁ = m*(g*P)) (h₃ : drive α q₃ = g*P) :
    pass e (β*q₁^2) < pass e (β*q₃^2) := by
  have hd : drive α q₁ < drive α q₃ := by
    rw [h₁,h₃]
    exact mul_lt_of_lt_one_left (by positivity) hm
  have hlt : q₁ < q₃ := by
    by_contra! h
    rcases h.eq_or_lt with heq | hlt
    · exact hd.ne (congrArg (drive α) heq.symm)
    · exact hd.not_ge (driveOrder ha hs hlt).le
  exact (oppositeResponses he (by positivity : 0 ≤ β*q₁^2)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt ht (by omega : 2 ≠ 0)) hb)).1

end RelationalOptics
