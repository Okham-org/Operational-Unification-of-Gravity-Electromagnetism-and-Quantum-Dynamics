import DriveMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
A single, isothermal ring with a stationary linear heat leak. The incident
power P is taken at this bus. Of the missing pump power, a fixed fraction
η heats the selected thermal mode. Scattering need not heat it. There is
no claim about simultaneity, dynamics or the parameters of a given chip.
-/
noncomputable section
namespace ThermalComposition
open RelationalOptics SixPaths DriveMap

/-- Temperature rise per incident watt at cold resonance. The floor e
and drop peak d here refer to the pump at the given entrance bus. -/
def conversion (η K e d : ℝ) : ℝ := η * (1-e-d) / K

/-- Square of a spectral shift per kelvin in units of the local
Lorentzian half width at half maximum. Use one spectral unit for both. -/
def sensitivity (χ w : ℝ) : ℝ := (χ / w)^2

/-- For the earlier coupler model the missing fraction is computable.
Conversion to heat still needs the absorbed share η and conductance K. -/
theorem bus_conversion {x y ℓ : ℝ} (η K : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 1) (hne : ℓ*x*y ≠ 1) :
    conversion η K (floorPower x y ℓ) (dropPeak x y ℓ) = η * lostPeak x y ℓ / K := by
  obtain ⟨_,_,_,_,hs,_⟩ := couplerBudget hx hx' hy hy' hl hl' hne
  unfold conversion
  rw [show 1 - floorPower x y ℓ - dropPeak x y ℓ = lostPeak x y ℓ by linarith]

/-- At fixed temperature rise q, the quadratic phase approximation
overestimates or equals the exact detuning. ρ includes both couplers and
internal loss.
σ is the round-trip phase slope per kelvin at fixed optical frequency. -/
theorem phase_error {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (σ q : ℝ) :
    let err := ρ*σ^2/(1-ρ)^2 * q^2 - detuning ρ (Real.cos (σ*q))
    0 ≤ err ∧ err ≤ ρ*(σ*q)^4/(12*(1-ρ)^2) := by
  have hp := sub_pos.mpr hr
  let t := σ*q
  have low : 0 ≤ t^2 - 2*(1 - Real.cos t) := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]
  have high : t^2 - 2*(1 - Real.cos t) ≤ t^4/12 := by
    linarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four t]
  have hid : ρ*σ^2/(1-ρ)^2 * q^2 - detuning ρ (Real.cos (σ*q)) =
      ρ/(1-ρ)^2 * (t^2 - 2*(1 - Real.cos t)) := by
    unfold detuning t
    ring
  dsimp only
  rw [hid]
  refine ⟨mul_nonneg (by positivity) low, ?_⟩
  refine (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ ρ/(1-ρ)^2)).trans_eq ?_
  unfold t
  field_simp

/-- D is the derivative of phase in the chosen spectral coordinate.
A local phase mismatch D*(δ - χ*q) at a cold-resonance input δ = 0
has slope -D*χ. The width here is that of the quadratic line. -/
theorem spectral_phase {ρ D χ w : ℝ} (hw : 0 < w)
    (width : 1/w^2 = ρ*D^2/(1-ρ)^2) :
    sensitivity χ w = ρ*(-D*χ)^2/(1-ρ)^2 := by
  calc
    sensitivity χ w = χ^2 * (1/w^2) := by unfold sensitivity; field_simp [hw.ne']
    _ = _ := by rw [width]; ring

/-- Compare any nonnegative stationary solution of the cosine pump
balance with the unique cubic solution at the same drive. We do not
assume uniqueness or stability for the periodic pump law. -/
theorem temperature_error {ρ F σ q : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hf : 0 ≤ F) (hq : 0 ≤ q)
    (eq : q * (1 + detuning ρ (Real.cos (σ*q))) = F) :
    let Q := heat (ρ*σ^2/(1-ρ)^2) F
    0 ≤ q - Q ∧ q - Q ≤ q * (ρ*(σ*q)^4/(12*(1-ρ)^2)) := by
  let A := ρ*σ^2/(1-ρ)^2
  let Q := heat A F
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨hQ, h⟩ := heat_spec ha hf
  obtain ⟨hlo, hhi⟩ := phase_error hρ hr σ q
  have diff : drive A q - drive A Q =
      q * (A*q^2 - detuning ρ (Real.cos (σ*q))) := by
    unfold Q
    rw [h, ← eq]
    unfold drive
    ring
  have hle : Q ≤ q := by
    by_contra! hlt
    have hpos : 0 ≤ drive A q - drive A Q := diff.symm ▸ mul_nonneg hq hlo
    exact (driveOrder ha hq hlt).not_ge (sub_nonneg.mp hpos)
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have hinc := mul_nonneg ha (sub_nonneg.mpr (pow_le_pow_left₀ hQ hle 3))
  change q - Q ≤ _
  calc
    q - Q ≤ drive A q - drive A Q := by unfold drive Q; linarith only [hinc]
    _ ≤ _ := by rw [diff]; exact mul_le_mul_of_nonneg_left hhi hq

/-- The fourth order error bound evaluated at a temperature scale T. -/
def remainder (ρ σ T : ℝ) : ℝ := ρ*(σ*T)^4/(12*(1-ρ)^2)

theorem remainder_mono {ρ x y : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (hxy : x ≤ y) (σ : ℝ) :
    remainder ρ σ x ≤ remainder ρ σ y := by
  unfold remainder
  rw [mul_pow, mul_pow σ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 4) (by positivity)) hρ) (by positivity)

/-- The probe error can have either contribution. A smaller cubic
temperature reduces its prediction, while its quadratic line increases
it. This enclosure uses the common incident drive alone as a temperature
bound, without knowing the cosine-model temperature. It applies at a
single ring with the same feed in both calculations. -/
theorem probe_error {ρ r F σ τ q : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hs : 0 ≤ r) (ht : r < 1) (hf : 0 ≤ F) (hq : 0 ≤ q)
    (eq : q * (1 + detuning ρ (Real.cos (σ*q))) = F) :
    let α := ρ*σ^2/(1-ρ)^2
    let β := r*τ^2/(1-r)^2
    let err := detuning r (Real.cos (τ*q)) - det α β F
    (-remainder r τ F) ≤ err ∧ err ≤ 2*β*F^2*remainder ρ σ F := by
  let α := ρ*σ^2/(1-ρ)^2
  let β := r*τ^2/(1-r)^2
  let Q := heat α F
  have ha : 0 ≤ α := by unfold α; positivity
  have hb : 0 ≤ β := by unfold β; positivity
  have hQ : 0 ≤ Q := (heat_spec ha hf).1
  have hcos := sub_nonneg.mpr (Real.cos_le_one (σ*q))
  have hz : 0 ≤ detuning ρ (Real.cos (σ*q)) := by unfold detuning; positivity
  have hqf : q ≤ F := by rw [← eq]; linarith only [mul_nonneg hq hz]
  obtain ⟨hl,hu⟩ := temperature_error hρ hr hf hq eq
  have hqq : Q ≤ q := sub_nonneg.mp hl
  have hgap : q - Q ≤ F * remainder ρ σ F :=
    hu.trans (mul_le_mul hqf (remainder_mono hρ hq hqf σ)
      (by positivity) hf)
  have hsquare : q^2 - Q^2 ≤ 2*F^2*remainder ρ σ F := by
    calc
      q^2 - Q^2 = (q-Q)*(q+Q) := by ring
      _ ≤ (F*remainder ρ σ F)*(2*F) := by
        exact mul_le_mul hgap (by linarith only [hqq,hqf]) (by positivity)
          (by unfold remainder; positivity)
      _ = _ := by ring
  obtain ⟨hp,he⟩ := phase_error hs ht τ q
  change -remainder r τ F ≤ detuning r (Real.cos (τ*q)) - β*Q^2 ∧
    detuning r (Real.cos (τ*q)) - β*Q^2 ≤ 2*β*F^2*remainder ρ σ F
  change 0 ≤ β*q^2 - _ at hp
  have hmax : β*q^2 - detuning r (Real.cos (τ*q)) ≤ remainder r τ F :=
    he.trans (remainder_mono hs hq hqf τ)
  constructor
  · linarith only [hmax, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ hqq 2) hb]
  · linarith only [hp, mul_le_mul_of_nonneg_left hsquare hb]

/-- Balance between conducted power and the thermalized share of the
power missing from the two outgoing pump buses. q is a temperature rise. -/
def balance (η K e d χ w P q : ℝ) : Prop :=
  let z := (χ*q/w)^2
  K*q = η*P*(1 - pass e z - dropPower d z)

/-- The balance is equivalent to the original cubic in temperature
units. The Lorentzian and linear shift are constitutive inputs. -/
theorem balance_iff {e d K w : ℝ} (b : Budget e d) (hk : 0 < K) (hw : 0 < w)
    (η χ P q : ℝ) :
    balance η K e d χ w P q ↔ drive (sensitivity χ w) q = conversion η K e d * P := by
  have hz : (χ*q/w)^2 = sensitivity χ w * q^2 := by
    unfold sensitivity
    field_simp [hw.ne']
  have ht : 0 < 1 + sensitivity χ w * q^2 := by unfold sensitivity; positivity
  unfold balance
  dsimp only
  rw [(ringBudget b (sq_nonneg _)).2, hz]
  unfold peak drive conversion
  rw [mul_one_div, ← mul_div_assoc, eq_div_iff ht.ne', div_mul_eq_mul_div, eq_div_iff hk.ne']
  constructor <;> intro H <;> linarith only [H]

/-- The nonnegative steady temperature and the weak probe coordinate
are fixed by the same component inputs, with independent spectral slopes
and widths for pump (χ,w) and probe (ξ,v). -/
theorem stationary {e d K w η P v : ℝ} (b : Budget e d) (hk : 0 < K)
    (hw : 0 < w) (hη : 0 ≤ η) (hp : 0 ≤ P) (hv : 0 < v) (χ ξ q : ℝ) :
    let α := sensitivity χ w
    let β := sensitivity ξ v
    let F := conversion η K e d * P
    (0 ≤ q ∧ balance η K e d χ w P q) ↔
      q = heat α F ∧ (ξ*q/v)^2 = det α β F := by
  have he : 0 ≤ 1-e-d := by linarith only [b.total]
  have hf : 0 ≤ conversion η K e d * P := by unfold conversion; positivity
  have ha : 0 ≤ sensitivity χ w := sq_nonneg _
  have hs := heat_spec ha hf
  dsimp only
  rw [balance_iff b hk hw]
  constructor
  · intro h
    have eq := (steadyState ha hf).unique h hs
    refine ⟨eq, ?_⟩
    rw [eq]
    unfold det sensitivity
    field_simp [hv.ne']
  · rintro ⟨rfl,_⟩
    exact hs


/-- A common rescaling of the thermalized share and conductance
preserves the conversion wherever both pairs are physically admissible. -/
theorem share_scale {t : ℝ} (ht : 0 < t) (η K e d : ℝ) :
    conversion (t*η) (t*K) e d = conversion η K e d := by
  unfold conversion
  rw [mul_assoc, mul_div_mul_left _ _ ht.ne']

/-- A different conductance and different spectral slopes can change
temperatures in a fixed unit while preserving all optical detunings. -/
theorem component_scale {t K : ℝ} (ht : 0 < t) (hk : 0 < K) (η e d χ w : ℝ) :
    0 < K/t ∧
    conversion η (K/t) e d = t * conversion η K e d ∧
    sensitivity (χ/t) w = sensitivity χ w / t^2 := by
  refine ⟨div_pos hk ht, ?_⟩
  unfold conversion sensitivity
  rw [div_div_eq_mul_div, div_right_comm χ t w, div_pow]
  constructor <;> ring

theorem heat_scale {t α F : ℝ} (ht : 0 < t) (ha : 0 ≤ α) (hf : 0 ≤ F) :
    heat (α/t^2) (t*F) = t * heat α F := by
  have ha' : 0 ≤ α/t^2 := by positivity
  have hf' : 0 ≤ t*F := by positivity
  obtain ⟨hq,h⟩ := heat_spec ha hf
  refine (steadyState ha' hf').unique (heat_spec ha' hf') ⟨mul_nonneg ht.le hq, ?_⟩
  calc
    drive (α/t^2) (t*heat α F) = t * drive α (heat α F) := by
      unfold drive
      field_simp
    _ = t*F := by rw [h]

theorem det_scale {t α F : ℝ} (ht : 0 < t) (ha : 0 ≤ α) (hf : 0 ≤ F) (β : ℝ) :
    det (α/t^2) (β/t^2) (t*F) = det α β F := by
  unfold det
  rw [heat_scale ht ha hf]
  field_simp

/-- Two independent positive scales leave the *entire* prediction
unchanged at every input power, including both cascaded preparations.
The dimensionless relative feeds are held fixed. -/
theorem six_scale {t u A B F G L m r s h : ℝ} (a b k e f d c U V : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    prepare a b k e f d c (A/t^2) (B/u^2) (U/t^2) (V/u^2)
      (t*F) (u*G) L m r s h = prepare a b k e f d c A B U V F G L m r s h := by
  have hx : 0 ≤ s * peak (det B B G) := by unfold peak det; positivity
  have hy : 0 ≤ r * pass h (det A A F) := by unfold pass det; positivity
  unfold prepare
  dsimp only
  rw [det_scale hu hB hG B, det_scale ht hA hF A,
    mul_left_comm L t F, mul_left_comm m u G,
    mul_left_comm (s * peak (det B B G)) t F, mul_left_comm (r * pass h (det A A F)) u G,
    det_scale ht hA (mul_nonneg hL hF), det_scale ht hA hF,
    det_scale ht hA (mul_nonneg hx hF), det_scale hu hB (mul_nonneg hm hG),
    det_scale hu hB (mul_nonneg hy hG), det_scale hu hB hG]

end ThermalComposition
