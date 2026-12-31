import OpticalResponse

/-!
Single launches on the layout of Liu et al., Sci. Rep. 5, 10190 (2015),
Fig. 1. This is a feed-forward power model for one probe at a time.
It assumes a single route per port pair, no coherent return, reciprocal
branch efficiencies and frozen ring states within each preparation.
The two rings need not share a detuning or have the same coefficients.
Nothing below chooses a heating law or uses a measured transmission.
-/
noncomputable section
namespace SixPaths
open RelationalOptics

/-- Absolute drop fraction. The normalized shape alone omits the peak d. -/
def dropPower (d z : ℝ) : ℝ := d * peak z

/-- Power fractions, launch index first. -/
structure Six where
  t12 : ℝ
  t21 : ℝ
  t23 : ℝ
  t32 : ℝ
  t31 : ℝ
  t13 : ℝ

def Six.ordered (T : Six) : Prop :=
  T.t21 < T.t12 ∧ T.t32 < T.t23 ∧ T.t13 < T.t31

/-- e is the through floor on each ring's strongly coupled bus.
The reciprocal drop fraction applies to both buses. The reciprocal
power factors a,b include the Y's upper and lower arms, k is the link.
zᵢⱼ is the detuning of ring i for a launch at port j. -/
def forward (e₁ e₂ d₁ d₂ a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃ : ℝ) : Six :=
  ⟨a * dropPower d₁ z₁₁,
   a * dropPower d₁ z₁₂,
   k * pass e₁ z₁₂ * dropPower d₂ z₂₂,
   k * dropPower d₂ z₂₃ * pass e₁ z₁₃,
   b * pass e₂ z₂₃,
   b * pass e₂ z₂₁⟩

/-- No one-way contrast is possible at identical frozen states. -/
theorem frozen (e₁ e₂ d₁ d₂ a b k u v : ℝ) :
    let T := forward e₁ e₂ d₁ d₂ a b k u u u v v v
    T.t12 = T.t21 ∧ T.t23 = T.t32 ∧ T.t31 = T.t13 := by
  exact ⟨rfl, mul_right_comm _ _ _, rfl⟩

/-- Relative detunings suffice. No ring is required to remain exactly cold. -/
theorem routeOrder {e₁ e₂ d₁ d₂ a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃ : ℝ}
    (he₁ : 0 ≤ e₁) (h₁ : e₁ < 1) (h₂ : e₂ < 1)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h₁₁ : 0 ≤ z₁₁) (h₁₃ : 0 ≤ z₁₃) (h₂₁ : 0 ≤ z₂₁) (h₂₂ : 0 ≤ z₂₂)
    (h₁₂ : z₁₁ < z₁₂) (h₃₂ : z₁₃ < z₁₂) (h₂₃ : z₂₂ < z₂₃) (h₁₃' : z₂₁ < z₂₃) :
    (forward e₁ e₂ d₁ d₂ a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃).ordered := by
  have cold := (oppositeResponses h₁ h₁₁ h₁₂).2
  have upstream := (oppositeResponses h₁ h₁₃ h₃₂).1
  have downstream := (oppositeResponses h₂ h₂₂ h₂₃).2
  have hot := (oppositeResponses h₂ h₂₁ h₁₃').1
  refine ⟨mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left cold hd₁) ha, ?_,
    mul_lt_mul_of_pos_left hot hb⟩
  have h₂₃' := h₂₂.trans h₂₃.le
  have through : 0 ≤ pass e₁ z₁₃ := by unfold pass; positivity
  have dropped : 0 < k * dropPower d₂ z₂₃ := by unfold dropPower peak; positivity
  have change := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left downstream hd₂) hk
  change k * dropPower d₂ z₂₃ * pass e₁ z₁₃ < k * pass e₁ z₁₂ * dropPower d₂ z₂₂
  rw [mul_right_comm k (pass e₁ z₁₂)]
  exact (mul_le_mul_of_nonneg_right change.le through).trans_lt
    (mul_lt_mul_of_pos_left upstream (dropped.trans change))

/-- For ideal directional couplers, x and y denote self-coupling amplitudes
and r the round-trip internal amplitude retention. The two half turns have
equal attenuation. Swap x and y for the other incident bus. Only the drop
peak is unchanged under the swap. -/
def floorPower (x y r : ℝ) := (x-r*y)^2 / (1-r*x*y)^2
def dropPeak (x y r : ℝ) := r*(1-x^2)*(1-y^2) / (1-r*x*y)^2
def lostPeak (x y r : ℝ) := (1-x^2)*(1-r)*(1+r*y^2) / (1-r*x*y)^2

theorem couplerBudget {x y r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hne : r*x*y ≠ 1) :
    dropPeak x y r = dropPeak y x r ∧ 0 ≤ floorPower x y r ∧ 0 ≤ dropPeak x y r ∧
    0 ≤ lostPeak x y r ∧ floorPower x y r + dropPeak x y r + lostPeak x y r = 1 ∧
    floorPower x y r + dropPeak x y r ≤ 1 := by
  have hden : 1-r*x*y ≠ 0 := sub_ne_zero.mpr hne.symm
  have hx2 : 0 ≤ 1-x^2 := by nlinarith
  have hy2 : 0 ≤ 1-y^2 := by nlinarith
  have hr1 : 0 ≤ 1-r := sub_nonneg.mpr hr'
  have hl : 0 ≤ lostPeak x y r := by unfold lostPeak; positivity
  have ht : floorPower x y r + dropPeak x y r + lostPeak x y r = 1 := by
    unfold floorPower dropPeak lostPeak
    rw [← add_div, ← add_div, div_eq_iff (pow_ne_zero 2 hden)]
    ring
  refine ⟨?_, by unfold floorPower; positivity, by unfold dropPeak; positivity,
    hl, ht, by linarith⟩
  unfold dropPeak
  rw [mul_right_comm r x y, mul_right_comm r (1-x^2) (1-y^2)]

structure Budget (x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  total : x + y ≤ 1

/-- The unobserved fraction scales with the same denominator. -/
theorem ringBudget {e d z : ℝ} (h : Budget e d) (hz : 0 ≤ z) :
    Budget (pass e z) (dropPower d z) ∧
    1 - pass e z - dropPower d z = (1-e-d) * peak z := by
  obtain ⟨he,hd,hs⟩ := h
  unfold pass dropPower peak
  have hp : 0 < 1+z := by positivity
  refine ⟨⟨by positivity, by positivity, ?_⟩, ?_⟩
  · rw [mul_one_div, ← add_div, div_le_iff₀ hp]
    linarith
  · field_simp
    ring

/-- The two launch-1 paths and every missing term. The last two include
unobserved bus outputs as well as internal losses. -/
theorem splitLoss {a b x y : ℝ} (h : Budget a b) (hx : x ≤ 1) (hy : y ≤ 1) :
    0 ≤ 1-a-b ∧ 0 ≤ a*(1-x) ∧ 0 ≤ b*(1-y) ∧
    1-a*x-b*y = (1-a-b) + a*(1-x) + b*(1-y) := by
  obtain ⟨ha,hb,hs⟩ := h
  exact ⟨by linarith, mul_nonneg ha (sub_nonneg.mpr hx),
    mul_nonneg hb (sub_nonneg.mpr hy), by ring⟩

/-- Launch 2 has (r,x,y,w) = (a,D₁,H₁,D₂), launch 3 has (b,H₂,D₂,H₁).
The four terms are the first ring's residual, reverse Y loss, link loss,
and everything outside the selected output of the second ring. -/
theorem cascadeLoss {r x y k w : ℝ} (h : Budget x y)
    (hr : r ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 1) (hw : w ≤ 1) :
    0 ≤ 1-x-y ∧ 0 ≤ (1-r)*x ∧ 0 ≤ (1-k)*y ∧ 0 ≤ k*y*(1-w) ∧
    1-r*x-k*y*w = (1-x-y) + (1-r)*x + (1-k)*y + k*y*(1-w) := by
  obtain ⟨hx,hy,hs⟩ := h
  exact ⟨by linarith, mul_nonneg (sub_nonneg.mpr hr) hx,
    mul_nonneg (sub_nonneg.mpr hk') hy, mul_nonneg (mul_nonneg hk hy) (sub_nonneg.mpr hw),
    by ring⟩

/-- The direct arm and the cascaded arm share a first ring. -/
theorem cascadeBound {r x y k w : ℝ} (h : Budget x y)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hk' : k ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 ≤ r*x ∧ 0 ≤ k*y*w ∧ k*y*w ≤ 1 ∧ r*x ≤ r*(1-k*y*w) := by
  obtain ⟨hx,hy,hs⟩ := h
  have hky := mul_nonneg hk hy
  have hsmall : k*y*w ≤ y := (mul_le_of_le_one_right hky hw').trans
    (mul_le_of_le_one_left hy hk')
  exact ⟨mul_nonneg hr hx, mul_nonneg hky hw, by linarith,
    mul_le_mul_of_nonneg_left (by linarith) hr⟩

/-- Output-only constraints, free of any ring, branch or drive parameter. -/
def Six.constraints (T : Six) : Prop :=
  Budget T.t12 T.t13 ∧ Budget T.t21 T.t23 ∧ Budget T.t31 T.t32 ∧
  T.t21 + T.t13*(1-T.t23) ≤ 1-T.t23 ∧
  T.t31 + T.t12*(1-T.t32) ≤ 1-T.t32 ∧
  T.t21*(1-T.t32) + T.t31*(1-T.t23) ≤ (1-T.t23)*(1-T.t32)

/-- Eliminate both reciprocal Y efficiencies without dividing by any signal. -/
theorem eliminate {T : Six} {a b : ℝ} (hab : Budget a b)
    (h12 : 0 ≤ T.t12) (h12' : T.t12 ≤ a) (h13 : 0 ≤ T.t13) (h13' : T.t13 ≤ b)
    (h21 : 0 ≤ T.t21) (h23 : 0 ≤ T.t23) (h23' : T.t23 ≤ 1)
    (h21' : T.t21 ≤ a*(1-T.t23))
    (h31 : 0 ≤ T.t31) (h32 : 0 ≤ T.t32) (h32' : T.t32 ≤ 1)
    (h31' : T.t31 ≤ b*(1-T.t32)) :
    T.constraints := by
  obtain ⟨ha,hb,hs⟩ := hab
  have p := sub_nonneg.mpr h23'
  have q := sub_nonneg.mpr h32'
  have u := mul_le_mul_of_nonneg_right hs p
  have v := mul_le_mul_of_nonneg_right hs q
  refine ⟨⟨h12,h13,by linarith⟩,
    ⟨h21,h23,?_⟩, ⟨h31,h32,?_⟩, ?_, ?_, ?_⟩
  · linarith only [h21', u, mul_nonneg hb p]
  · linarith only [h31', v, mul_nonneg ha q]
  · linarith only [h21', u, mul_le_mul_of_nonneg_right h13' p]
  · linarith only [h31', v, mul_le_mul_of_nonneg_right h12' q]
  · linarith only [mul_le_mul_of_nonneg_right h21' q, mul_le_mul_of_nonneg_right h31' p,
      mul_le_mul_of_nonneg_right u q]

/-- Every single-port preparation is passive, and the three preparations
are jointly constrained even if all six detunings vary independently. -/
theorem allLaunches {e₁ e₂ d₁ d₂ a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃ : ℝ}
    (h₁ : Budget e₁ d₁) (h₂ : Budget e₂ d₂) (hab : Budget a b)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (h₁₁ : 0 ≤ z₁₁) (h₁₂ : 0 ≤ z₁₂) (h₁₃ : 0 ≤ z₁₃)
    (h₂₁ : 0 ≤ z₂₁) (h₂₂ : 0 ≤ z₂₂) (h₂₃ : 0 ≤ z₂₃) :
    (forward e₁ e₂ d₁ d₂ a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃).constraints := by
  obtain ⟨_,hd11,hs11⟩ := (ringBudget h₁ h₁₁).1
  obtain ⟨hp12,hd12,hs12⟩ := (ringBudget h₁ h₁₂).1
  obtain ⟨hp13,_,hs13⟩ := (ringBudget h₁ h₁₃).1
  obtain ⟨hp21,_,hs21⟩ := (ringBudget h₂ h₂₁).1
  obtain ⟨_,hd22,hs22⟩ := (ringBudget h₂ h₂₂).1
  have r2 := cascadeBound (Budget.mk hd12 hp12 (by linarith only [hs12]))
    hab.left hk hk' hd22 (by linarith)
  have r3 := cascadeBound (ringBudget h₂ h₂₃).1 hab.right hk hk' hp13 (by linarith)
  exact eliminate hab (mul_nonneg hab.left hd11)
    (mul_le_of_le_one_right hab.left (by linarith))
    (mul_nonneg hab.right hp21) (mul_le_of_le_one_right hab.right (by linarith))
    r2.1 r2.2.1 r2.2.2.1 r2.2.2.2 r3.1 r3.2.1 r3.2.2.1 r3.2.2.2

end SixPaths
