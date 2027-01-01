import Controller
import Analog

/-! A normalized orientation is both a state and a rotation. Composing two
variable rotations is distinct from a network of fixed affine wires. -/
noncomputable section
namespace ArmFeedback
open Real ArmProjection

def direction (r : ℝ) (p : Pair) : Pair := ((1-p.1)/r,(p.2-1)/r)
def unit (θ : ℝ) : Pair := (cos θ, sin θ)
def compose (a b : Pair) : Pair :=
  (a.1*b.1 - a.2*b.2, a.2*b.1 + a.1*b.2)
def encode (r : ℝ) (z : Pair) : Pair := (1-r*z.1, 1+r*z.2)

theorem read_direction (σ θ : ℝ) :
    direction (radius σ) (record σ θ) = unit θ := by
  have hr : radius σ ≠ 0 := by unfold radius; positivity
  rw [quadrature]
  simp only [direction, unit, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem read_pair (σ θ : ℝ) :
    encode (radius σ) (unit θ) = record σ θ := (quadrature σ θ).symm

theorem composition (α β : ℝ) :
    compose (unit α) (unit β) = unit (α + β) := by
  simp only [compose, unit, cos_add, sin_add]

/-- Rotate a record by a unit direction. The radius is not an actuator input. -/
def applyDirection (u p : Pair) : Pair :=
  (1 + (p.1-1)*u.1 + (p.2-1)*u.2, 1 + (p.2-1)*u.1 - (p.1-1)*u.2)

theorem apply_rotate (σ θ δ : ℝ) :
    applyDirection (unit δ) (record σ θ) = record σ (θ+δ) := by
  rw [quadrature, quadrature]
  simp only [applyDirection, unit, sin_add, cos_add, Prod.mk.injEq]
  constructor <;> ring

theorem internal_radius (σ θ : ℝ) :
    Real.sqrt (energy (record σ θ)) = radius σ := by
  unfold energy
  rw [recover, Real.sqrt_sq (by unfold radius; positivity)]

/-- Predict the orientation after a hypothetical quarter turn.
Use that predicted orientation as the actual command. -/
def command (r : ℝ) (p : Pair) : Pair := direction r (turn p)
def selfStep (r : ℝ) (p : Pair) := applyDirection (command r p) p

theorem forecast (σ θ : ℝ) :
    command (radius σ) (record σ θ) = unit (θ + π/2) := by
  rw [command, ← closed, read_direction]

theorem self_law (σ θ : ℝ) :
    selfStep (radius σ) (record σ θ) = record σ (2*θ + π/2) := by
  rw [selfStep, forecast, apply_rotate]
  ring_nf

theorem self_from_pair (σ θ : ℝ) :
    selfStep (Real.sqrt (energy (record σ θ))) (record σ θ) = record σ (2*θ + π/2) := by
  rw [internal_radius, self_law]

theorem self_causal (σ θ : ℝ) (n : ℕ) :
    (selfStep (radius σ))^[n] (seed (readX σ θ) (readX σ (θ+π/2))) =
    record σ ((fun t : ℝ => 2*t+π/2)^[n] (θ+π/2)) := by
  rw [causal]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, self_law, Function.iterate_succ_apply']

theorem opposite_commands (σ : ℝ) :
    (record σ (π/2)).1 = (record σ (-(π/2))).1 ∧
    command (radius σ) (record σ (π/2)) = (-1,0) ∧
    command (radius σ) (record σ (-(π/2))) = (1,0) := by
  rw [forecast, forecast, quadrature, quadrature]
  simp [unit, show π/2 + π/2 = π by ring]

/-- If the orientation is already a transformation, the loop uses only
composition with a quarter turn and composition with the current state. -/
def echo (u : Pair) := compose u (compose u (unit (π/2)))
theorem echo_step (σ θ : ℝ) :
    encode (radius σ) (echo (unit θ)) = selfStep (radius σ) (record σ θ) := by
  rw [echo, composition, composition, read_pair, self_law]
  ring_nf

/-- An alternative, continuous angle actuator. Only the record is fed
back. The target phase and gain have been chosen by the designer. -/
def adjust (κ : ℝ) (p : Pair) := applyDirection (unit (κ * (1-p.2))) p

theorem adjust_law (σ κ θ : ℝ) :
    adjust κ (record σ θ) = record σ (Analog.step σ κ θ) := by
  rw [adjust, apply_rotate, Analog.step]

theorem adjust_causal (σ κ θ : ℝ) (n : ℕ) :
    (adjust κ)^[n] (seed (readX σ θ) (readX σ (θ+π/2))) =
      record σ ((Analog.step σ κ)^[n] (θ+π/2)) := by
  rw [causal]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, adjust_law, Function.iterate_succ_apply']

#print axioms read_direction
#print axioms read_pair
#print axioms composition
#print axioms apply_rotate
#print axioms internal_radius
#print axioms self_from_pair
#print axioms forecast
#print axioms self_law
#print axioms self_causal
#print axioms opposite_commands
#print axioms echo_step
#print axioms adjust_law
#print axioms adjust_causal
end ArmFeedback
