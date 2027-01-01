import Composition

/-! A calibrated sensor frame and an uncalibrated actuator are different
interfaces. This section assumes independent access to the oriented pair
of the projection paper. All commands are unit rotations, not estimates
of a hidden physical time. -/
noncomputable section
namespace ArmCalibrate
open Complex ArmProjection ArmFeedback

def observed (p : Pair) : ℂ :=
  let v := direction (Real.sqrt (energy p)) p
  ⟨v.1, v.2⟩

theorem sensor (σ θ : ℝ) :
    observed (record σ θ) = ⟨Real.cos θ, Real.sin θ⟩ ∧
    ‖observed (record σ θ)‖ = 1 := by
  simp only [observed, internal_radius, read_direction, unit, true_and]
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- true means the response reverses the input angle. -/
def orient (rev : Bool) (u : ℂ) := if rev then u⁻¹ else u
def move (b : ℂ) (rev : Bool) (z u : ℂ) := z * b * orient rev u

theorem nz {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := by
  intro e
  simp [e] at h

theorem unit_move {z b u : ℂ} (rev : Bool) (hz : ‖z‖ = 1)
    (hb : ‖b‖ = 1) (hu : ‖u‖ = 1) : ‖move b rev z u‖ = 1 := by
  cases rev <;> simp [move, orient, norm_inv, hz, hb, hu]

/-- Two probe commands, 1 and i, and three readings including the initial one. -/
def offset (x y : ℂ) := y / x
def reversed (x y w : ℂ) : Bool := by
  classical
  exact decide (w ≠ y * offset x y * I)

def pilot (x y w z target : ℂ) :=
  orient (reversed x y w) (target / (z * offset x y))

theorem identify {x b : ℂ} (rev : Bool) (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) :
    let y := move b rev x 1
    let w := move b rev y I
    offset x y = b ∧ reversed x y w = rev := by
  have xn := nz hx
  have bn := nz hb
  have h : move b rev x 1 = x*b := by cases rev <;> simp [move, orient]
  have e : offset x (x*b) = b := by rw [offset, mul_comm, mul_div_cancel_right₀ _ xn]
  dsimp only
  rw [h, e]
  refine ⟨rfl, ?_⟩
  have hi : -I ≠ I := by
    intro he
    have := congrArg Complex.im he
    norm_num at this
  have hy : x*b*b ≠ 0 := mul_ne_zero (mul_ne_zero xn bn) bn
  cases rev <;> simp [reversed, e, move, orient, Complex.inv_I]
  intro eq
  apply hi
  apply mul_left_cancel₀ hy
  rw [mul_neg]
  exact eq

theorem learned_policy {x b z target : ℂ} (rev : Bool) (hx : ‖x‖ = 1)
    (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) (ht : ‖target‖ = 1) :
    let y := move b rev x 1
    let w := move b rev y I
    let u := pilot x y w z target
    ‖u‖ = 1 ∧ move b rev z u = target := by
  obtain ⟨e, d⟩ := identify rev hx hb
  dsimp only [pilot]
  rw [d, e]
  constructor
  · cases rev <;> simp [orient, ht, hz, hb]
  · have hn := mul_ne_zero (nz hz) (nz hb)
    cases rev <;> simp [move, orient, mul_div_cancel₀ _ hn]

/-- A single probe cannot give a universally correct policy. For any
chosen probe u, two admissible actuators give exactly the same reading.
From that reading their commands for the same target are incompatible. -/
theorem one_probe {x u : ℂ} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    let y := x*u
    let target := y*(u*I)
    ‖u^2‖ = 1 ∧ ‖target‖ = 1 ∧
    move 1 false x u = y ∧ move (u^2) true x u = y ∧
    ¬ ∃ v, move 1 false y v = target ∧ move (u^2) true y v = target := by
  have xn := nz hx
  have un := nz hu
  dsimp only
  refine ⟨by simp [norm_pow, hu], by simp [hx, hu],
    by simp [move, orient], ?_, ?_⟩
  · simp only [move, orient, ite_true]
    field_simp
  · rintro ⟨v, h₁, h₂⟩
    simp only [move, orient, Bool.false_eq_true, ↓reduceIte, mul_one] at h₁ h₂
    have e : v = u * I := mul_left_cancel₀ (mul_ne_zero xn un) h₁
    rw [e, mul_inv, Complex.inv_I] at h₂
    have hi := Complex.I_ne_zero
    field_simp at h₂
    norm_num at h₂

/-- A fixed rule for responding to a missed target. The plant is accessible
through "apply" only. The first attempt uses a policy retained from earlier
interactions. Equality means terminate, not a further zero-angle command. -/
def retry (apply : ℂ → ℂ → ℂ) (z old target : ℂ) : ℕ × ℂ := by
  classical
  exact
    let x := apply z old
    if x = target then (1,x) else
    let y := apply x 1
    let w := apply y I
    (4,apply w (pilot x y w w target))

theorem retry_hits {b z old target : ℂ} (rev : Bool)
    (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) (ho : ‖old‖ = 1) (ht : ‖target‖ = 1) :
    let result := retry (move b rev) z old target
    (result.1 = 1 ∨ result.1 = 4) ∧ result.2 = target := by
  have hx := unit_move rev hz hb ho
  have hy := unit_move rev hx hb (norm_one : ‖(1:ℂ)‖ = 1)
  have hw := unit_move rev hy hb Complex.norm_I
  dsimp only [retry]
  split
  · next eq => exact ⟨Or.inl rfl,eq⟩
  · exact ⟨Or.inr rfl, (learned_policy rev hx hb hw ht).2⟩

#print axioms retry_hits

#print axioms sensor
#print axioms nz
#print axioms unit_move
#print axioms identify
#print axioms learned_policy
#print axioms one_probe
end ArmCalibrate
