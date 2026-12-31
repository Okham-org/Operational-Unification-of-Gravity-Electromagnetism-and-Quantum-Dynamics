import ThermalLimit
import ClippedPower

/-! Conditional exclusion from five absolute fractions. The threshold
does not use T13. The transfer interval relaxes the full forward equations,
so the resulting bound need not be best possible for a fixed device. -/
noncomputable section
namespace FiveReadings
open SixPaths RelationalOptics FixedPower DriveMap

def left (t v : ℝ) := t/(1-v)
def right (j u v B : ℝ) := min B (1-max j (u/(1-v)))

theorem interval {a b j u v t w B : ℝ} (hab : Budget a b)
    (hj : 0 ≤ j) (hj' : j ≤ a) (hu : u ≤ a*(1-v)) (hv : v < 1)
    (ht : 0 < t) (ht' : t ≤ b*(1-w)) (hw : 0 ≤ w) (cap : b ≤ B) :
    t ≤ left t w ∧ left t w ≤ b ∧ b ≤ right j u v B ∧ right j u v B ≤ 1 := by
  have hw' : 0 < 1-w := by
    by_contra! h
    exact (not_le_of_gt ht) (ht'.trans (mul_nonpos_of_nonneg_of_nonpos hab.right h))
  have hi := (div_le_iff₀ (sub_pos.mpr hv)).mpr hu
  unfold left right
  refine ⟨(le_div_iff₀ hw').mpr ?_, (div_le_iff₀ hw').mpr ht',
    le_min cap ?_, (min_le_right _ _).trans ?_⟩
  · exact mul_le_of_le_one_right ht.le (by linarith)
  · linarith only [max_le hj' hi, hab.total]
  · linarith only [hj,le_max_left j (u/(1-v))]

/-- A passive Y junction with an independently established ordering
already caps the lower probe transfer, irrespective of the pump cap. -/
theorem ordered_cap {a b : ℝ} (h : Budget a b) (ho : b ≤ a) : b ≤ 1/2 := by
  linarith only [ho,h.total]

theorem path_interval {e f d c a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃ B : ℝ}
    (h₁ : Budget e d) (h₂ : Budget f c) (hab : Budget a b)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (h₁₁ : 0 ≤ z₁₁) (h₁₂ : 0 ≤ z₁₂) (h₁₃ : 0 ≤ z₁₃)
    (h₂₂ : 0 ≤ z₂₂) (h₂₃ : 0 ≤ z₂₃) (cap : b ≤ B) :
    let T := forward e f d c a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃
    0 < T.t31 → T.t23 < 1 →
    T.t31 ≤ left T.t31 T.t32 ∧ left T.t31 T.t32 ≤ b ∧
    b ≤ right T.t12 T.t21 T.t23 B ∧ right T.t12 T.t21 T.t23 B ≤ 1 := by
  intro T ht hv
  obtain ⟨hp11,hd11,hs11⟩ := (ringBudget h₁ h₁₁).1
  obtain ⟨hp12,hd12,hs12⟩ := (ringBudget h₁ h₁₂).1
  obtain ⟨hp13,hd13,hs13⟩ := (ringBudget h₁ h₁₃).1
  obtain ⟨hp22,hd22,hs22⟩ := (ringBudget h₂ h₂₂).1
  have q := cascadeBound (Budget.mk hd12 hp12 (by linarith only [hs12]))
    hab.left hk hk' hd22 (by linarith)
  have r := cascadeBound (ringBudget h₂ h₂₃).1 hab.right hk hk' hp13 (by linarith)
  exact interval hab (mul_nonneg hab.left hd11) (mul_le_of_le_one_right hab.left
    (by linarith)) q.2.2.2 hv ht r.2.2.2 r.2.1 cap

/-- Only the probe cap is needed if the pump ordering is certified. -/
theorem from_probe {b m B e z w : ℝ} (hb : 0 < b) (hc : b ≤ B) (hB : B ≤ 1)
    (he : 0 ≤ e) (hf : e < 1) (hz : 0 ≤ z)
    (hm : b ≤ m) (hw : m^2*z ≤ w) :
    SharpFeed.coefficient B * (b*pass e z)^3 ≤ b*pass e w :=
  SharpFeed.reverse_bound he hf hz hb hc hB
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hm 2) hz).trans hw)
    hb.le le_rfl

def threshold (j u v t w B : ℝ) :=
  response (ClippedPower.clipped (left t w) (right j u v B) t) t

theorem five {e f d c a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃ B : ℝ}
    (h₁ : Budget e d) (h₂ : Budget f c) (hab : Budget a b)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hf : f < 1)
    (h₁₁ : 0 ≤ z₁₁) (h₁₂ : 0 ≤ z₁₂) (h₁₃ : 0 ≤ z₁₃)
    (h₂₂ : 0 ≤ z₂₂) (h₂₃ : 0 ≤ z₂₃) (cap : b ≤ B)
    (hw : b^2 * z₂₃ < z₂₁) :
    let T := forward e f d c a b k z₁₁ z₁₂ z₁₃ z₂₁ z₂₂ z₂₃
    0 < T.t31 → T.t23 < 1 →
    threshold T.t12 T.t21 T.t23 T.t31 T.t32 B < T.t13 := by
  intro T ht hv
  obtain ⟨_,hA,hB,h1⟩ := path_interval (z₂₁ := z₂₁)
    h₁ h₂ hab hk hk' h₁₁ h₁₂ h₁₃ h₂₂ h₂₃ cap ht hv
  have htb := direct_lt hf h₂₃ hab.right ht rfl
  have hm := ClippedPower.minimum ht htb hA hB h1
  have h := fixed_branch h₂.left hf h₂₃ hab.right le_rfl (hB.trans h1)
    (le_refl (b^2*z₂₃)) ht rfl
  exact lt_of_le_of_lt (hm.trans h)
    (mul_lt_mul_of_pos_left (oppositeResponses hf (by positivity) hw).1 (ht.trans htb))

/-- The other five absolute fractions constrain the sixth. The cap can
be one, or one half from ordered_cap. No numerical pump cap is used. -/
theorem prepared {e f d c a b k A B U V F G L m r s h cap : ℝ}
    (h₁ : Budget e d) (h₂ : Budget f c) (hab : Budget a b)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hf : f < 1)
    (hu : 0 ≤ U) (hv : 0 < V) (hp : 0 < B) (hg : 0 < G)
    (hm : 0 < m) (hm' : m < 1) (hmB : b ≤ m) (hc : b ≤ cap) :
    let T := prepare a b k e f d c A B U V F G L m r s h
    0 < T.t31 → T.t23 < 1 →
    threshold T.t12 T.t21 T.t23 T.t31 T.t32 cap < T.t13 := by
  have nn (a b : ℝ) (hb : 0 ≤ b) (x : ℝ) : 0 ≤ det a b x :=
    mul_nonneg hb (sq_nonneg _)
  have hw := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hab.right hmB 2)
    (nn B V hv.le G)).trans_lt (ThermalLimit.strict_split hp hv hg hm hm')
  exact five h₁ h₂ hab hk hk' hf (nn A U hu _) (nn A U hu _) (nn A U hu _)
    (nn B V hv.le _) (nn B V hv.le _) hc hw

/-- Exact controls. The five retained entries also occur on the forward
paths at the displayed detunings. No assertion about a fabricated chip. -/
theorem example_paths :
    forward 0 0 1 1 (1/2) (1/2) 1 1 4 (11/3) (189/800) (1/3) (6/7) =
      ⟨1/4,1/10,3/5,11/26,3/13,189/1978⟩ := by
  norm_num [forward,dropPower,pass,peak]

theorem example_test :
    let T : Six := ⟨1/4,1/10,3/5,11/26,3/13,7/100⟩
    T.ordered ∧ T.constraints ∧ lower (1/2) T.t31 < T.t13 ∧
    threshold T.t12 T.t21 T.t23 T.t31 T.t32 (1/2) = 24/335 ∧
    T.t13 < 24/335 ∧ (24/335:ℝ) < 189/1978 := by
  have hr : Real.sqrt (1+3*(3/13:ℝ)^2) = 14/13 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have aux : ∀ a b : ℝ, Budget a b ↔ 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 :=
    fun _ _ => ⟨fun h => ⟨h.left,h.right,h.total⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  dsimp only
  unfold threshold ClippedPower.clipped lower optimal root
  rw [hr]
  norm_num [Six.ordered,Six.constraints,aux,left,right,response,min_def,max_def]

end FiveReadings
