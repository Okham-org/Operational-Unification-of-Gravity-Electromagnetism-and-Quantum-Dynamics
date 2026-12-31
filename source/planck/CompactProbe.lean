import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A conditional energy window, in SI variables with h denoting hbar.
Energy E carries information. Only f E is assigned to the spherical region
of areal radius b ℓ at a given moment. The effective mass identification
and the exterior condition are postulates of this protocol. The equivalences
below concern the simultaneous inequalities, not existence of an instrument. -/
noncomputable section
namespace CompactProbe

variable {A h G c f b ℓ E U : ℝ}

def feasible (A h G c f b ℓ E : ℝ) : Prop :=
  0 < E ∧ A*h*c ≤ E*ℓ ∧ 2*G*f*E < c^4*b*ℓ

/-- Write m=G(fE+U)/c^4 and R=bℓ. This translates the usual
exterior factor. It does not derive a dynamical collapse criterion. -/
theorem exterior (hc : 0 < c) (hb : 0 < b) (hl : 0 < ℓ) :
    0 < 1 - 2*(G*(f*E+U)/c^4)/(b*ℓ) ↔ 2*G*(f*E+U) < c^4*b*ℓ := by
  rw [sub_pos, div_lt_iff₀ (mul_pos hb hl), one_mul, ← mul_div_assoc,
      div_lt_iff₀ (by positivity : 0 < c^4)]
  ring_nf

theorem interval (hG : 0 < G) (hf : 0 < f) (hl : 0 < ℓ) :
    feasible A h G c f b ℓ E ↔
      0 < E ∧ A*h*c/ℓ ≤ E ∧ E < c^4*b*ℓ/(2*G*f) := by
  rw [feasible, div_le_iff₀ hl, lt_div_iff₀ (by positivity : 0 < 2*G*f), mul_comm E (2*G*f)]

/-- The least energy satisfying the cost works whenever any energy works. -/
theorem witness (hA : 0 < A) (hh : 0 < h) (hG : 0 < G) (hc : 0 < c)
    (hf : 0 < f) (hl : 0 < ℓ) :
    (∃ E, feasible A h G c f b ℓ E) ↔ feasible A h G c f b ℓ (A*h*c/ℓ) := by
  constructor
  · rintro ⟨e,he⟩
    rw [interval hG hf hl] at he ⊢
    exact ⟨by positivity,le_rfl,lt_of_le_of_lt he.2.1 he.2.2⟩
  · exact fun he => ⟨_,he⟩

theorem exists_iff (hA : 0 < A) (hh : 0 < h) (hG : 0 < G) (hc : 0 < c)
    (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    (∃ E : ℝ, feasible A h G c f b ℓ E) ↔ (2*A*f/b)*(h*G/c^3) < ℓ^2 := by
  rw [witness hA hh hG hc hf hl, interval hG hf hl, and_iff_right (by positivity),
    and_iff_right le_rfl]
  field_simp

/-- Exactly the open upper ray. In particular there is no smallest
compatible length for the stipulated strict exterior margin. -/
theorem lengths (hA : 0 < A) (hh : 0 < h) (hG : 0 < G) (hc : 0 < c)
    (hf : 0 < f) (hb : 0 < b) :
    {ℓ : ℝ | 0 < ℓ ∧ ∃ E, feasible A h G c f b ℓ E} =
    Set.Ioi (Real.sqrt (2*A*f/b) * Real.sqrt (h*G/c^3)) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*A*f/b)]
  ext l
  change (0 < l ∧ ∃ E, feasible A h G c f b l E) ↔ Real.sqrt _ < l
  by_cases hl : 0 < l
  · rw [and_iff_right hl, exists_iff hA hh hG hc hf hb hl, Real.sqrt_lt' hl]
  · simp [hl,not_lt.mpr ((not_lt.mp hl).trans (Real.sqrt_nonneg _))]

theorem infimum (hA : 0 < A) (hh : 0 < h) (hG : 0 < G) (hc : 0 < c)
    (hf : 0 < f) (hb : 0 < b) :
    let S := {ℓ : ℝ | 0 < ℓ ∧ ∃ E, feasible A h G c f b ℓ E}
    let d := Real.sqrt (2*A*f/b) * Real.sqrt (h*G/c^3)
    IsGLB S d ∧ d ∉ S := by
  dsimp only
  rw [lengths hA hh hG hc hf hb]
  exact ⟨isGLB_Ioi, by simp⟩

/-- Even with h,G,c fixed, the coefficient is selected by the protocol. -/
theorem unit_factor (hA : 0 < A) (hf : 0 < f) (hb : 0 < b) :
    Real.sqrt (2*A*f/b) = 1 ↔ b = 2*A*f := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num),one_pow,
    div_eq_iff hb.ne',one_mul,eq_comm]

/-- For fixed background energy U, a second length 2 G U/(c^4 b)
contributes linearly to the quadratic inequality. -/
theorem background_iff (hA : 0 < A) (hh : 0 < h) (hG : 0 < G) (hc : 0 < c)
    (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    (∃ E : ℝ, 0 < E ∧ A*h*c ≤ E*ℓ ∧ 2*G*(f*E+U) < c^4*b*ℓ) ↔
      (2*G*U/(c^4*b))*ℓ + (2*A*f/b)*(h*G/c^3) < ℓ^2 := by
  have min_iff : 2*G*(f*(A*h*c/ℓ)+U) < c^4*b*ℓ ↔
      (2*G*U/(c^4*b))*ℓ + (2*A*f/b)*(h*G/c^3) < ℓ^2 := by
    field_simp
    ring_nf
  rw [← min_iff]
  constructor
  · rintro ⟨e,_,he,hcap⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mpr he) hf.le) U) (by positivity)) hcap
  · exact fun he => ⟨_,by positivity,(div_le_iff₀ hl).mp le_rfl,he⟩

theorem positive_root {k r : ℝ} (hk : 0 < k) (hl : 0 < ℓ) :
    r*ℓ+k < ℓ^2 ↔ (r + Real.sqrt (r^2+4*k))/2 < ℓ := by
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  conv_rhs => rw [← lt_sub_iff_add_lt']
  constructor
  · intro h
    have hr : r < ℓ := lt_of_mul_lt_mul_right (by nlinarith : r*ℓ < ℓ*ℓ) hl.le
    apply (Real.sqrt_lt' (by linarith : 0 < ℓ*2-r)).mpr
    nlinarith
  · intro h
    have hp := lt_trans (Real.sqrt_pos.mpr (by positivity : 0 < r^2+4*k)) h
    have := (Real.sqrt_lt' hp).mp h
    nlinarith

theorem background_tightens (hG : 0 < G) (hc : 0 < c) (hb : 0 < b) (hl : 0 < ℓ)
    (hu : 0 < U) :
    (2*A*f/b)*(h*G/c^3) < (2*G*U/(c^4*b))*ℓ + (2*A*f/b)*(h*G/c^3) :=
  lt_add_of_pos_left _ (by positivity)

/-- N identical probes used separately. Only the cost accumulates.
The independent peak cap is imposed anew at each use. -/
theorem sequential {N : ℕ} (hN : 0 < N) (hA : 0 < A) (hh : 0 < h)
    (hG : 0 < G) (hc : 0 < c) (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    (∃ E : ℝ, 0 < E ∧ A*h*c ≤ N*(E*ℓ) ∧ 2*G*f*E < c^4*b*ℓ) ↔
      (2*A*f/b)*(h*G/c^3) < N*ℓ^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have cost (e : ℝ) : A*h*c ≤ N*(e*ℓ) ↔ (A/N)*h*c ≤ e*ℓ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm (e*ℓ)]
  simp_rw [cost]
  change (∃ E, feasible (A/N) h G c f b ℓ E) ↔ _
  rw [exists_iff (by positivity) hh hG hc hf hb hl]
  field_simp

theorem unbounded_count (hA : 0 < A) (hh : 0 < h) (hG : 0 < G) (hc : 0 < c)
    (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    ∃ (N : ℕ) (E : ℝ), 0 < N ∧ 0 < E ∧ A*h*c ≤ N*(E*ℓ) ∧ 2*G*f*E < c^4*b*ℓ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*A*f/b)*(h*G/c^3)/ℓ^2)
  have hn : 0 < N := by exact_mod_cast (lt_trans (by positivity) hN : (0 : ℝ) < N)
  obtain ⟨E,he⟩ := (sequential hn hA hh hG hc hf hb hl).mpr
    ((div_lt_iff₀ (by positivity : 0 < ℓ^2)).mp hN)
  exact ⟨N,E,hn,he⟩

/-- If all probe contributions enter the compactness budget together,
a split cannot change the criterion. E is the energy of a single pulse. -/
theorem simultaneous {N : ℕ} (hN : 0 < N) (hA : 0 < A) (hh : 0 < h)
    (hG : 0 < G) (hc : 0 < c) (hf : 0 < f) (hb : 0 < b) (hl : 0 < ℓ) :
    (∃ E : ℝ, 0 < E ∧ A*h*c ≤ N*(E*ℓ) ∧ 2*G*f*(N*E) < c^4*b*ℓ) ↔
      (2*A*f/b)*(h*G/c^3) < ℓ^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [← exists_iff hA hh hG hc hf hb hl]
  constructor
  · rintro ⟨e,he,hcost,hpeak⟩
    exact ⟨N*e, mul_pos hn he, by rwa [mul_assoc (N:ℝ) e ℓ], hpeak⟩
  · rintro ⟨e,he,hcost,hpeak⟩
    refine ⟨e/N,div_pos he hn,?_⟩
    rw [← mul_assoc, mul_div_cancel₀ _ hn.ne']
    exact ⟨hcost,hpeak⟩

end CompactProbe
