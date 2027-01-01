import AnalogWide

/-! A scalar sensor and an actuator with unknown sign. At every step the
same deterministic policy receives the entire history, newest first. -/
noncomputable section
namespace ArmIdentity
open ArmProjection Real Filter
open scoped Topology

abbrev Policy := List ℝ → ℝ

def run (σ β s θ : ℝ) (policy : Policy) : ℕ → ℝ × List ℝ
  | 0 => (θ, [readX σ θ])
  | n+1 =>
    let p := run σ β s θ policy n
    let x := p.1 + β + s * policy p.2
    (x, readX σ x :: p.2)

/-- Even adaptive experiments cannot distinguish simultaneous reflection
of the initial phase, fixed offset and actuator orientation. -/
theorem mirror (σ β s θ : ℝ) (policy : Policy) (n : ℕ) :
    run σ (-β) (-s) (-θ) policy n =
      (-(run σ β s θ policy n).1, (run σ β s θ policy n).2) := by
  induction n with
  | zero => simp [run, projection]
  | succ n ih =>
    simp only [run, ih, neg_mul, ← neg_add, projection, cos_neg]

theorem no_sign (σ : ℝ) (policy : Policy) (n : ℕ) :
    ¬ ∃ decode : List ℝ → ℝ, ∀ θ β s : ℝ, (s = 1 ∨ s = -1) →
      decode (run σ β s θ policy n).2 = s := by
  rintro ⟨d,h⟩
  have a := h 0 0 1 (Or.inl rfl)
  have b := h (-0) (-0) (-1) (Or.inr rfl)
  rw [mirror] at b
  linarith

/-- An externally designated open upper half-circle is unreachable
uniformly at any prescribed horizon, even with zero initial phase and offset. -/
theorem no_upper (σ : ℝ) (policy : Policy) (n : ℕ) :
    ¬ ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < sin (run σ 0 s 0 policy n).1 := by
  intro h
  have a := h 1 (Or.inl rfl)
  have b := h (-1) (Or.inr rfl)
  have e := mirror σ 0 1 0 policy n
  simp only [neg_zero] at e
  rw [e, sin_neg] at b
  linarith

/-- Zero offset from here on. The quarter-turn reading recovers the
quadrature relative to the actuator, including the radius factor. -/
theorem relative_pair (σ θ s : ℝ) (hs : s = 1 ∨ s = -1) :
    (1 - readX σ θ, readX σ (θ + s * (π/2)) - 1) =
      (radius σ * cos θ, s * radius σ * sin θ) := by
  rcases hs with rfl | rfl
  · simp [projection, cos_add_pi_div_two]
  · simp [projection, ← sub_eq_add_neg, cos_sub_pi_div_two]

/-- Command π/2, then compensate the probe and apply the correction. -/
def adjust (σ s κ θ : ℝ) : ℝ :=
  let x := θ + s * (π/2)
  x + s * (-(π/2) + κ * (1 - readX σ x))

theorem cancellation (σ s κ : ℝ) (hs : s = 1 ∨ s = -1) :
    adjust σ s κ = Analog.step σ κ := by
  funext θ
  have h := congrArg Prod.snd (relative_pair σ θ s hs)
  dsimp only at h
  rw [Analog.law]
  unfold adjust
  dsimp only
  rw [show 1 - readX σ (θ + s * (π/2)) = -(s * radius σ * sin θ) by linarith]
  rcases hs with rfl | rfl <;> ring

theorem internal_target (σ s κ : ℝ) (hs : s = 1 ∨ s = -1) (h : 0 < κ * radius σ) :
    (∀ θ : ℝ, |θ| < π → Tendsto (fun n : ℕ => (adjust σ s κ)^[n] θ) atTop (𝓝 0)) ↔
      κ * radius σ ≤ 2 := by
  rw [cancellation σ s κ hs]
  exact Analog.sharp_threshold h

#print axioms mirror
#print axioms no_sign
#print axioms no_upper
#print axioms relative_pair
#print axioms cancellation
#print axioms internal_target
end ArmIdentity
