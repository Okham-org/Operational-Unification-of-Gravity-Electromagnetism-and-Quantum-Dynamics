import Projection

/-! Known fixed sampling step. The preserved real quadratic form is forced
up to a scalar on the two-reading plane. Choice of quadratic geometry
and global invariance on the plane are explicit assumptions. -/
noncomputable section
namespace ArmSampling
open Real ArmProjection

def u (σ θ : ℝ) := readX σ θ - 1
theorem form (σ θ : ℝ) : u σ θ = -radius σ * cos θ := by
  rw [u, projection]; ring

theorem recurrence (σ θ δ : ℝ) :
    u σ (θ+δ+δ) = 2*cos δ*u σ (θ+δ) - u σ θ := by
  simp only [form, cos_add, sin_add]
  linear_combination radius σ * cos θ * Real.sin_sq_add_cos_sq δ

/-- All phases at the same fixed radius are admissible here. -/
theorem one_iff (σ δ : ℝ) :
    (∃ L : ℝ → ℝ, ∀ θ, L (u σ θ) = u σ (θ+δ)) ↔ sin δ = 0 := by
  constructor
  · rintro ⟨L, h⟩
    have a := h (π/2)
    have b := h (-(π/2))
    simp only [form, cos_add, cos_neg, sin_neg, sin_pi_div_two, cos_pi_div_two,
      mul_zero, zero_mul] at a b
    have hr : radius σ ≠ 0 := by unfold radius; positivity
    apply (mul_eq_zero.mp (show radius σ * sin δ = 0 by linarith)).resolve_left hr
  · intro h
    refine ⟨fun x => x * cos δ, fun θ => ?_⟩
    simp only [form, cos_add, h]
    ring

def quad (a b d x y : ℝ) := a*x^2 + 2*b*x*y + d*y^2
def q (c x y : ℝ) := x^2 + y^2 - 2*c*x*y
def invariant (c a b d : ℝ) : Prop :=
  ∀ x y, quad a b d y (2*c*y-x) = quad a b d x y

theorem classify (c a b d : ℝ) :
    invariant c a b d ↔ d = a ∧ b = -a*c := by
  constructor
  · intro h
    have h₁ := h 1 0
    have h₂ := h 1 1
    have h₃ := h 0 1
    unfold quad at h₁ h₂ h₃
    have hda : d = a := by linarith
    subst d
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl,rfl⟩ x y
    unfold quad
    ring

theorem only_form (c a b d : ℝ) (h : invariant c a b d) (x y : ℝ) :
    quad a b d x y = a * q c x y := by
  obtain ⟨rfl,rfl⟩ := (classify c a b d).mp h
  unfold quad q
  ring

theorem preserved (c x y : ℝ) : q c y (2*c*y-x) = q c x y := by
  unfold q
  ring

theorem pos_iff (δ : ℝ) :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < q (cos δ) x y) ↔ sin δ ≠ 0 := by
  have sq (x y : ℝ) : q (cos δ) x y = (x-cos δ*y)^2 + (sin δ*y)^2 := by
    unfold q
    linear_combination -y^2 * Real.sin_sq_add_cos_sq δ
  constructor
  · intro h he
    have z := h (cos δ) 1 (.inr one_ne_zero)
    rw [sq, he] at z
    norm_num at z
  · intro h x y ne
    rw [sq]
    by_cases hy : y = 0
    · have hx := ne.resolve_right (not_not.mpr hy)
      simpa [hy] using sq_pos_of_ne_zero hx
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero h hy))

theorem amplitude (σ θ δ : ℝ) :
    q (cos δ) (u σ θ) (u σ (θ+δ)) = (radius σ)^2 * (sin δ)^2 := by
  rw [q, form, form, cos_add]
  linear_combination (radius σ)^2 * (sin δ)^2 * Real.sin_sq_add_cos_sq θ -
    (radius σ)^2 * (cos θ)^2 * Real.sin_sq_add_cos_sq δ

/-- A positive definite invariant real quadratic form on the full delay
plane exists exactly when a single reading fails to close the dynamics. -/
theorem dichotomy (σ δ : ℝ) :
    (∃ a b d, invariant (cos δ) a b d ∧
      ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < quad a b d x y) ↔
      ¬ ∃ L : ℝ → ℝ, ∀ θ, L (u σ θ) = u σ (θ+δ) := by
  rw [one_iff]
  constructor
  · rintro ⟨a,b,d,h,hp⟩ hs
    have test := hp (cos δ) 1 (.inr one_ne_zero)
    have eq : q (cos δ) (cos δ) 1 = 0 := by
      unfold q
      nlinarith [Real.sin_sq_add_cos_sq δ]
    rw [only_form _ _ _ _ h, eq, mul_zero] at test
    exact (lt_irrefl _ test)
  · intro hs
    have hi := (classify (cos δ) 1 (-(1:ℝ)*cos δ) 1).mpr ⟨rfl,rfl⟩
    refine ⟨_,_,_,hi,fun x y ne => ?_⟩
    rw [only_form _ _ _ _ hi, one_mul]
    exact (pos_iff δ).mpr hs x y ne

/-- Least-squares formula on two exact consecutive recurrence equations.
The denominator uses both middle readings. No estimate for noisy data. -/
def estimate (x y z w : ℝ) :=
  (y*(x+z)+z*(y+w))/(2*(y^2+z^2))

theorem identify {x y z w c : ℝ} (hz : z = 2*c*y-x) (hw : w = 2*c*z-y)
    (hyz : 0 < y^2+z^2) : estimate x y z w = c := by
  apply (div_eq_iff (show 2*(y^2+z^2) ≠ 0 by positivity)).mpr
  linear_combination y * hz + z * hw

theorem middle_nonzero (σ θ δ : ℝ) (hs : sin δ ≠ 0) :
    0 < (u σ θ)^2 + (u σ (θ+δ))^2 := by
  have hp : 0 < radius σ := by unfold radius; positivity
  have e := amplitude σ θ δ
  by_cases h : u σ θ = 0
  · simp only [q, h, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero] at e
    rw [e]
    positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem four (σ θ δ : ℝ) (hs : sin δ ≠ 0) :
    estimate (u σ θ) (u σ (θ+δ)) (u σ (θ+δ+δ)) (u σ (θ+δ+δ+δ)) = cos δ :=
  identify (recurrence σ θ δ) (recurrence σ (θ+δ) δ) (middle_nonzero σ (θ+δ) δ hs)

theorem geometric_readout (σ θ δ : ℝ) (hs : sin δ ≠ 0) :
    let x := u σ θ
    let y := u σ (θ+δ)
    let c := estimate x y (u σ (θ+δ+δ)) (u σ (θ+δ+δ+δ))
    q c x y / (1 - c^2) = (radius σ)^2 := by
  dsimp only
  rw [four σ θ δ hs, amplitude, show 1 - cos δ^2 = sin δ^2 by
    linarith [Real.sin_sq_add_cos_sq δ], mul_div_cancel_right₀ _ (pow_ne_zero _ hs)]

/-- Nonuniqueness of the recurrence parameter with only three samples
when their middle entry vanishes. -/
theorem blind_triple (x c : ℝ) : -x = 2*c*0-x := by ring

#print axioms identify
#print axioms middle_nonzero
#print axioms four
#print axioms geometric_readout
#print axioms blind_triple

#print axioms form
#print axioms recurrence
#print axioms one_iff
#print axioms classify
#print axioms only_form
#print axioms preserved
#print axioms pos_iff
#print axioms amplitude
#print axioms dichotomy
end ArmSampling
